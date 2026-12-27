import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863905425) (lf 102266795671606) (lf 123705863905425) (lf 123705863905425)) (lf 139100906021037) (lf 6510338135)) (node (node (lf 86321394720901) (lf 3260743) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727649128487) (lf 14362001487) (lf 57727649128487) (lf 57727649128487)) (lf 97926681079912863791333380) (lf 62129454227497)) (node (node (lf 99516339626117) (lf 3449251) (lf 99516339626117) (lf 99516339626117)) (lf 7449485359) (lf 14027432077) (lf 9298240007367613317292)) (node (node (lf 15944730714125) (lf 131951596797976) (lf 15944730714125) (lf 15944730714125)) (lf 34638307581975) (lf 48934106603593) (lf 1007707))) (node (node (node (lf 2483200005) (lf 3359007) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338083) (lf 116560715481146) (lf 29140078338083) (lf 29140078338083)) (lf 4362592287) (lf 123710025212065)) (node (node (lf 1187857) (lf 3342675) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 126458065109076) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 128108474212521)) (node (node (lf 47832447049751) (lf 10200743943) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 1712209) (lf 132507192107241)) (node (node (lf 8117414157133615939724) (lf 16644276252) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12282306713) (lf 136904298930389) (lf 1007727))) (node (node (node (lf 581639) (lf 3244331) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 125357211287616) (lf 125905692598437) (lf 125905692598437)) (lf 860289795624386718) (lf 1876069)) (node (node (lf 14027202705) (lf 3277151) (lf 14027202705) (lf 14027202705)) (node (lf 129205167055019) (lf 131956697071716) (lf 129205167055019) (lf 129205167055019)) (lf 114912455614601) (lf 62129722712165)) (node (node (lf 10330573011789929414664) (lf 14227767303) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 132503030849705) (lf 5704933395) (lf 1007715)) (node (node (lf 12819095707) (lf 131952670539816) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665754) (lf 14832853147) (lf 8389402689))) (node (node (node (lf 110510650499205) (lf 3424567) (lf 110510650499205) (lf 110510650499205)) (node (lf 88859811120685952352403462) (lf 2031683) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 565315) (lf 108203214782563847118569510)) (node (node (lf 46732801122323) (lf 3506535) (lf 46732801122323) (lf 46732801122323)) (lf 130304007577771) (lf 1925315) (lf 132507057873069)) (node (node (lf 50031738724379) (lf 92369177608216) (lf 50031738724379) (lf 50031738724379)) (lf 3557187619) (lf 1761367) (lf 1745077)) (node (node (lf 53330676293657) (lf 100067638165556) (lf 53330676293657) (lf 53330676293657)) (lf 33539064438813) (lf 105180088500219139439820828) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 12214460470) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 123710025195735)) (node (node (lf 95118293049477) (lf 3457353) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920940892388331929636) (lf 15301640271) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 117111478853765) (lf 132506789404901)) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228243495) (lf 15906611405) (lf 7449927727)) (node (node (lf 85837127663781805736280084) (lf 98966515908636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11437512784544503578646) (lf 53332287332425) (lf 2072701))) (node (node (node (lf 13221568645) (lf 3359011) (lf 13221568645) (lf 13221568645)) (node (lf 55528357437477) (lf 126456320278586) (lf 55528357437477) (lf 55528357437477)) (lf 4228341807) (lf 1013431976714764496)) (node (node (lf 3288473609) (lf 3473749) (lf 3288473609) (lf 3288473609)) (node (lf 32438613270563) (lf 123159664394326) (lf 32438613270563) (lf 32438613270563)) (lf 1646665) (lf 9150634525732254580904)) (node (node (lf 118207768879251) (lf 11275395112) (lf 118207768879251) (lf 118207768879251)) (lf 35737416605737) (lf 132505178579145) (lf 132507191877809)) (node (node (lf 2214846487) (lf 100066832859176) (lf 2214846487) (lf 2214846487)) (lf 12953493657) (lf 123709622395033) (lf 778303))) (node (node (node (lf 1630343) (lf 3457325) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855906) (lf 138551351017536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 4362592305) (lf 13134568226422340206660)) (node (node (lf 5570224147) (lf 3228003) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 16644882534) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7969930299079227113608) (lf 68727060930661)) (node (node (lf 10805780631) (lf 15033171975) (lf 10805780631) (lf 10805780631)) (lf 132503030833321) (lf 1744981) (lf 811059)) (node (node (lf 14966841503) (lf 100067101294636) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 53332555817045) (lf 3195139))) (node (node (node (lf 110512261177481) (lf 3359035) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005338443943) (lf 13422420040) (lf 127005338443943) (lf 127005338443943)) (lf 1614019) (lf 130857454854342)) (node (node (lf 46730922074117) (lf 3244397) (lf 46730922074117) (lf 46730922074117)) (lf 130304007577765) (lf 5436448837) (lf 139104396091621)) (node (node (lf 102815008792731) (lf 102264782405656) (lf 102815008792731) (lf 102815008792731)) (lf 3691405331) (lf 103367511405016791359471638) (lf 974903)) (node (node (lf 106113677910173) (lf 13087703092) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977629) (lf 123709890977949) (lf 3227913)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (lf 139100905906333) (lf 1008928926708908190)) (node (node (lf 9961593105864873607174) (lf 3195211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11342766245) (lf 16107823216) (lf 11342766245) (lf 11342766245)) (lf 8412634141899923931268) (lf 132506789404873)) (node (node (lf 17044108140563) (lf 3539325) (lf 17044108140563) (lf 17044108140563)) (lf 12819243183) (lf 663631) (lf 132507192058031)) (node (node (lf 121506840682651) (lf 13087506460) (lf 121506840682651) (lf 121506840682651)) (lf 12819292311) (lf 123709622509781) (lf 8389500989))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338053) (lf 12885450816) (lf 29140078338053) (lf 29140078338053)) (lf 106115691405495) (lf 1013431976446263456)) (node (node (lf 10805715085) (lf 3408215) (lf 10805715085) (lf 10805715085)) (node (lf 10994736881380318601250) (lf 16644751446) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 57729259970569) (lf 7315742763)) (node (node (lf 118209782145171) (lf 12080701492) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 132506252353737) (lf 1085498367919587504)) (node (node (lf 4228112407) (lf 109962437656616) (lf 4228112407) (lf 4228112407)) (lf 16711688345) (lf 9150562459341049888920) (lf 1024113))) (node (node (node (lf 40133852209157) (lf 3375413) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239321546787) (lf 14362894422) (lf 30239321546787) (lf 30239321546787)) (lf 11806208975238779502624) (lf 13134568226422339960868)) (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (node (lf 59927477755949) (lf 16913465468) (lf 59927477755949) (lf 59927477755949)) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 14563877013) (lf 15436144742) (lf 14563877013) (lf 14563877013)) (lf 106114751733905) (lf 51133264076869) (lf 2040037)) (node (node (lf 35736342749209) (lf 116559775957036) (lf 35736342749209) (lf 35736342749209)) (lf 103366643761306) (lf 53332555767885) (lf 3285391))) (node (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 123158724870216) (lf 127005875364007) (lf 127005875364007)) (lf 55530505183301) (lf 1908841)) (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (lf 8707655931444491223180) (lf 7315497029) (lf 139104396091565)) (node (node (lf 120409073885339) (lf 109961363914776) (lf 120409073885339) (lf 120409073885339)) (lf 1387141674136125476) (lf 122060287959238) (lf 2040041)) (node (node (lf 123708011454623) (lf 116560312827956) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810909) (lf 139103322218701) (lf 3211535)))) (node (node (node (node (lf 1409359877) (lf 3326235) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 16644489270) (lf 1351717) (lf 1351717)) (lf 35738356244535) (lf 53332690051105)) (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (node (lf 11342749833) (lf 16913129596) (lf 11342749833) (lf 11342749833)) (lf 56630687899719) (lf 128108608430249)) (node (node (lf 47830836387863) (lf 3441023) (lf 47830836387863) (lf 47830836387863)) (lf 16040452267) (lf 1712335) (lf 1076488969238724782)) (node (node (lf 121506572181645) (lf 123155772080156) (lf 121506572181645) (lf 121506572181645)) (lf 12282405017) (lf 123709622509721) (lf 16980484317))) (node (node (node (lf 1105927) (lf 3457321) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 13893107776) (lf 125905424130211) (lf 125905424130211)) (lf 106115691372703) (lf 6778806307)) (node (node (lf 11879456905) (lf 3539287) (lf 11879456905) (lf 11879456905)) (node (lf 102815948431523) (lf 131956428636256) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527523827993837576) (lf 15906726059)) (node (node (lf 7896026205551489900678) (lf 12885426183) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 97318524526761) (lf 8265082710607389065360) (lf 1007735)) (node (node (lf 10805829783) (lf 117659019165736) (lf 10805829783) (lf 10805829783)) (lf 1116992775226982552) (lf 6241869851) (lf 925761))) (node (node (node (lf 40134926016521) (lf 3506485) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628540153895) (lf 15302418532) (lf 56628540153895) (lf 56628540153895)) (lf 12953559217) (lf 56631493189671)) (node (node (lf 29138736029715) (lf 3359079) (lf 29138736029715) (lf 29138736029715)) (lf 90673421238059478307602444) (lf 1925325) (lf 110016382146554406048989228)) (node (node (lf 1269787) (lf 2031751) (lf 1269787) (lf 1269787)) (lf 7084346957107568115856) (lf 12544182333624451366932) (lf 2072789)) (node (node (lf 53328528777241) (lf 126455380754476) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311931) (lf 68725718556749) (lf 3449251))) (node (node (node (lf 42333143932933) (lf 3227973) (lf 42333143932933) (lf 42333143932933)) (node (lf 1384489) (lf 16644636744) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 62129454243913)) (node (node (lf 117108525670547) (lf 3391859) (lf 117108525670547) (lf 117108525670547)) (lf 1433647) (lf 100344827939109294114897932) (lf 9298240007368016167116)) (node (node (lf 120409073868947) (lf 117657945423896) (lf 120409073868947) (lf 120409073868947)) (lf 1387141674136010772) (lf 999917878962077846) (lf 8389615723)) (node (node (lf 106113677893777) (lf 126455917625396) (lf 106113677893777) (lf 106113677893777)) (lf 106115557187741) (lf 9298167940976811344076) (lf 3326223))))) (node (node (node (node (node (lf 1106053) (lf 3277079) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 105565330604086) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 6376087639)) (node (node (lf 95117487743109) (lf 3342663) (lf 95117487743109) (lf 95117487743109)) (node (lf 57727112241161) (lf 14362992726) (lf 57727112241161) (lf 57727112241161)) (lf 117111747322053) (lf 57731139051561)) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (lf 3154468903) (lf 14832738501) (lf 1957999)) (node (node (lf 51129237069837) (lf 16644243480) (lf 51129237069837) (lf 51129237069837)) (lf 65424633159703) (lf 48934106603545) (lf 1007675))) (node (node (node (lf 78582687194285503361908741) (lf 3440927) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 55528894275619) (lf 117660227125306) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148527) (lf 123709890961617)) (node (node (lf 2214731789) (lf 3375445) (lf 2214731789) (lf 2214731789)) (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (lf 7896134315035445444742) (lf 136905372803273)) (node (node (lf 84022336846697872777953286) (lf 10201653272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1450033) (lf 62127843385361) (lf 132507192107217)) (node (node (lf 8117414155484147122316) (lf 138548935098396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16711606441) (lf 123709622493337) (lf 1007679))) (node (node (node (lf 1122439) (lf 3309867) (lf 1122439) (lf 1122439)) (node (lf 125905424130181) (lf 126456722931776) (lf 125905424130181) (lf 125905424130181)) (lf 1581121) (lf 57731139264581)) (node (node (lf 7674638256168252833928) (lf 3318163) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129205167022243) (lf 16644866148) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147913) (lf 68726792478821)) (node (node (lf 10330573015638421454856) (lf 14228185172) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 132504104607919) (lf 6107619411) (lf 1007699)) (node (node (lf 14966579355) (lf 16644374568) (lf 14966579355) (lf 14966579355)) (lf 94905178115550791936065562) (lf 14967070875) (lf 7584096321))) (node (node (node (lf 110511187370117) (lf 3473719) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218610196643) (lf 2031811) (lf 96218610196643) (lf 96218610196643)) (lf 581699) (lf 108203214782563297027211302)) (node (node (lf 29139004497941) (lf 3539303) (lf 29139004497941) (lf 29139004497941)) (lf 103915460059301) (lf 1925339) (lf 139104127639781)) (node (node (lf 50029859659795) (lf 94568200896536) (lf 50029859659795) (lf 50029859659795)) (lf 3557187603) (lf 52232641470487) (lf 1135043460841767092)) (node (node (lf 87046200935750735069642768) (lf 102266661453876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 105181121531399715726917660) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 13893025846) (lf 2886000675) (lf 2886000675)) (lf 106115557073053) (lf 123710025195679)) (node (node (lf 112711552966797) (lf 3490121) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920940888539839889416) (lf 15302516836) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125907571875973) (lf 128108608659657)) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449600047) (lf 14832738445) (lf 110620845065368920025317422)) (node (node (lf 85837127663781805736230924) (lf 100066027552796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11437512780695877238806) (lf 53332287332377) (lf 8389615709))) (node (node (node (lf 10000375941) (lf 3457315) (lf 10000375941) (lf 10000375941)) (node (lf 29139809902597) (lf 131953878499386) (lf 29139809902597) (lf 29139809902597)) (lf 4228341791) (lf 8302034753247350751392)) (node (node (lf 5435957257) (lf 3490133) (lf 5435957257) (lf 5435957257)) (node (lf 58827831877675) (lf 125358687682646) (lf 58827831877675) (lf 58827831877675)) (lf 40136939708425) (lf 9150666052578913616040)) (node (node (lf 118208171548823) (lf 11543085063) (lf 118208171548823) (lf 118208171548823)) (lf 26941055115281) (lf 114912724066449) (lf 132507057856721)) (node (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (lf 16711688373) (lf 136904298930329) (lf 8255299679))) (node (node (node (lf 1122313) (lf 3522861) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 13423370312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592289) (lf 13134568226422340206628)) (node (node (lf 82814444134824463330082835) (lf 3260771) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (lf 8560226109437932765320) (lf 62129722662989)) (node (node (lf 88520954912905) (lf 15033491552) (lf 88520954912905) (lf 88520954912905)) (lf 106114751766673) (lf 51133264076883) (lf 679987)) (node (node (lf 1318945) (lf 105564659515436) (lf 1318945) (lf 1318945)) (lf 104466222637226) (lf 68725718605909) (lf 3227907))) (node (node (node (lf 110512261243017) (lf 3391803) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 13893173320) (lf 127005875314855) (lf 127005875314855)) (lf 1630403) (lf 130857454854310)) (node (node (lf 46732801155093) (lf 3309933) (lf 46732801155093) (lf 46732801155093)) (lf 130303739076749) (lf 6241787981) (lf 132507057823949)) (node (node (lf 120407194837147) (lf 105563317338136) (lf 120407194837147) (lf 120407194837147)) (lf 3959840803) (lf 103367511432038939215052822) (lf 7986798679)) (node (node (lf 123705863954589) (lf 109963242962996) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311925) (lf 139103053766813) (lf 3178765)))) (node (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 125356540198966) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 1008928926440472734)) (node (node (lf 1187975) (lf 3244363) (lf 1187975) (lf 1187975)) (node (lf 11879653543) (lf 2031695) (lf 11879653543) (lf 11879653543)) (lf 8412670170696942895236) (lf 132506789404841)) (node (node (lf 30238247673875) (lf 3359103) (lf 30238247673875) (lf 30238247673875)) (lf 16040468655) (lf 647239) (lf 1080995317913796814)) (node (node (lf 86322065875085) (lf 109961632350236) (lf 86322065875085) (lf 86322065875085)) (lf 12282290327) (lf 119311441764553) (lf 8389369917))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 13087801408) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 1013430876934635680)) (node (node (lf 11879456909) (lf 3424599) (lf 11879456909) (lf 11879456909)) (node (lf 96218878664867) (lf 138552827412566) (lf 96218878664867) (lf 96218878664867)) (lf 99135754527527676485877828) (lf 7449960491)) (node (node (lf 118209782210711) (lf 12214255623) (lf 118209782210711) (lf 118209782210711)) (lf 62126769446953) (lf 123709085524113) (lf 1085498367919390896)) (node (node (lf 6375596055) (lf 11274936360) (lf 6375596055) (lf 6375596055)) (lf 16711491737) (lf 9150593986187708924056) (lf 1024097))) (node (node (node (lf 40134925950981) (lf 3391797) (lf 40134925950981) (lf 40134925950981)) (node (lf 56627600613411) (lf 15033172035) (lf 56627600613411) (lf 56627600613411)) (lf 12953575613) (lf 1062977070777794724)) (node (node (lf 84672462880915) (lf 3457381) (lf 84672462880915) (lf 84672462880915)) (lf 90671650296583557193433100) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 10805780617) (lf 16107044871) (lf 10805780617) (lf 10805780617)) (lf 132504104607913) (lf 48933972254741) (lf 2040021)) (node (node (lf 53328528793625) (lf 117659287601196) (lf 53328528793625) (lf 53328528793625)) (lf 104466155389082) (lf 68725987057749) (lf 3293443))) (node (node (node (lf 24740152582149) (lf 3440961) (lf 24740152582149) (lf 24740152582149)) (node (lf 6715398561535624495238) (lf 125357748158536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042054213) (lf 62129454243941)) (node (node (lf 46732801122309) (lf 3441009) (lf 46732801122309) (lf 46732801122309)) (lf 8707709976289488486540) (lf 7315628109) (lf 132507057627309)) (node (node (lf 102815008776339) (lf 10201194520) (lf 102815008776339) (lf 102815008776339)) (lf 1387141674136125460) (lf 999917878962077846) (lf 2040025)) (node (node (lf 88521223381137) (lf 117659824472116) (lf 88521223381137) (lf 88521223381137)) (lf 68723570745373) (lf 123709890863261) (lf 3244303)))) (node (node (node (node (lf 2483101701) (lf 3375389) (lf 2483101701) (lf 2483101701)) (node (lf 24741763391523) (lf 138550679928886) (lf 24741763391523) (lf 24741763391523)) (lf 4362592315) (lf 53332555735073)) (node (node (lf 1433735) (lf 3539277) (lf 1433735) (lf 1433735)) (node (lf 15637749925) (lf 117661971955796) (lf 15637749925) (lf 15637749925)) (lf 98530627489893313900199942) (lf 136905372803301)) (node (node (lf 47832447000599) (lf 3539327) (lf 47832447000599) (lf 47832447000599)) (lf 12819226791) (lf 1695943) (lf 1974385)) (node (node (lf 6936696433977169445004) (lf 125354795368476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953510057) (lf 136903762043081) (lf 16980484285))) (node (node (node (lf 73735) (lf 3506473) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 116561118134336) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309487) (lf 7181492323)) (node (node (lf 14026940553) (lf 3359067) (lf 14026940553) (lf 14026940553)) (node (lf 129204227498147) (lf 16644833376) (lf 129204227498147) (lf 129204227498147)) (lf 99135754527527676485877768) (lf 16040943787)) (node (node (lf 1253401) (lf 12886007872) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 8855378520966094717072) (lf 974947)) (node (node (lf 12819112095) (lf 123156577386536) (lf 12819112095) (lf 12819112095)) (lf 1116998272785121432) (lf 6376087579) (lf 794689))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540137507) (lf 15436636262) (lf 56628540137507) (lf 56628540137507)) (lf 12953559201) (lf 108203214782563847118798918)) (node (node (lf 46730922074131) (lf 3408231) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292645) (lf 1794255) (lf 110016824881924623630434348)) (node (node (lf 17044376608787) (lf 16912449543) (lf 17044376608787) (lf 17044376608787)) (lf 8855301943827497287824) (lf 12544200348022960848916) (lf 2072757)) (node (node (lf 35736342732817) (lf 131952938975276) (lf 35736342732817) (lf 35736342732817)) (lf 33539064504365) (lf 51132995575837) (lf 3457285))) (node (node (node (lf 42334217805837) (lf 3162439) (lf 42334217805837) (lf 42334217805837)) (node (lf 22542605918217) (lf 138551887888456) (lf 22542605918217) (lf 22542605918217)) (lf 55530505150469) (lf 62129454243881)) (node (node (lf 86321931657349) (lf 3506547) (lf 86321931657349) (lf 86321931657349)) (lf 3288719403) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 981871590655615122) (lf 123155503644696) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548469) (lf 122060220711062) (lf 8389615707)) (node (node (lf 123705863938193) (lf 131953475846196) (lf 123705863938193) (lf 123705863938193)) (lf 139101174472891) (lf 8265136760400524181660) (lf 3358995))))) (node (node (node (node (node (lf 1204357) (lf 3326231) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 13087719478) (lf 123708011454609) (lf 123708011454609)) (lf 106115557138605) (lf 6376054815)) (node (node (lf 95118293082253) (lf 3375433) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727649128457) (lf 15033172047) (lf 57727649128457) (lf 57727649128457)) (lf 125907840344261) (lf 62129453998121)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243499) (lf 15906480325) (lf 7584211047)) (node (node (lf 51129505521677) (lf 138548666662936) (lf 51129505521677) (lf 51129505521677)) (lf 11437260579116744491030) (lf 53332287348761) (lf 8255266875))) (node (node (node (lf 10000343173) (lf 3178785) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 123157785346106) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148511) (lf 123709890961569)) (node (node (lf 3288473613) (lf 3391829) (lf 3288473613) (lf 3288473613)) (node (lf 32438747504683) (lf 16644735060) (lf 32438747504683) (lf 32438747504683)) (lf 8486430125394151096454) (lf 136905372803241)) (node (node (lf 84023517438318590189256710) (lf 10470088732) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 26941189365801) (lf 101553901350691461298487312) (lf 132507192107185)) (node (node (lf 8117414157133615890572) (lf 94569274638376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16711606425) (lf 136903762026697) (lf 974911))) (node (node (node (lf 1237127) (lf 3326251) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (lf 35738356260913) (lf 59930162520101)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 138553766936676) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906121) (lf 59930565189677)) (node (node (lf 10330573015638421438472) (lf 14362001415) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106114751766697) (lf 5839151123) (lf 1007667)) (node (node (lf 12819095703) (lf 138549740404776) (lf 12819095703) (lf 12819095703)) (lf 94905178124557991190806554) (lf 122060556427418) (lf 1729450434148171840))) (node (node (node (lf 110512261111941) (lf 3506487) (lf 110512261111941) (lf 110512261111941)) (node (lf 127004935774371) (lf 16912449603) (lf 127004935774371) (lf 127004935774371)) (lf 680003) (lf 131407277777095)) (node (node (lf 46731190542357) (lf 3211625) (lf 46731190542357) (lf 46731190542357)) (lf 130303739125925) (lf 1053962173398220994) (lf 130307900350637)) (node (node (lf 10404368998033204142098) (lf 98966247473176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959873587) (lf 103367511432038939215151174) (lf 974951)) (node (node (lf 87046201075363972919820304) (lf 105565196386356) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860061) (lf 123709890978005) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 116560447045686) (lf 6644097059) (lf 6644097059)) (lf 139101174472877) (lf 123710025162911)) (node (node (lf 918820095555379332) (lf 3539273) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10920940892388331929608) (lf 15436734566) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 125908377182341) (lf 128108608659625)) (node (node (lf 7822230220957885309060) (lf 3441021) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702699) (lf 15906480269) (lf 132507192090855)) (node (node (lf 88521223397525) (lf 102265050841116) (lf 88521223397525) (lf 88521223397525)) (lf 11437512784544503480342) (lf 48933972287513) (lf 68727732019261))) (node (node (node (lf 11074117765) (lf 3211559) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 16644522042) (lf 55528894308389) (lf 55528894308389)) (lf 4228309039) (lf 1013431976714764448)) (node (node (lf 3288604689) (lf 3539285) (lf 3288604689) (lf 3288604689)) (node (lf 32438747488291) (lf 126458199326806) (lf 32438747488291) (lf 32438747488291)) (lf 44535120453641) (lf 1925227)) (node (node (lf 118209782161559) (lf 11543830572) (lf 118209782161559) (lf 118209782161559)) (lf 62125695672361) (lf 132506252353741) (lf 132507057660081)) (node (node (lf 6375612447) (lf 105564391079976) (lf 6375612447) (lf 6375612447)) (lf 12953395353) (lf 136903761928345) (lf 8255299647))) (node (node (node (lf 22541129293829) (lf 3178801) (lf 22541129293829) (lf 22541129293829)) (node (lf 8412526040113757855876) (lf 14227767363) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362575921) (lf 13134550210374361710628)) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (node (lf 59926672416811) (lf 16644964464) (lf 59926672416811) (lf 59926672416811)) (lf 8560262138234951729288) (lf 62129722662957)) (node (node (lf 10805780629) (lf 15301640199) (lf 10805780629) (lf 10805780629)) (lf 132504104607917) (lf 48933972369477) (lf 13651140118577370775602)) (node (node (lf 18144022470681) (lf 109962706092076) (lf 18144022470681) (lf 18144022470681)) (lf 104466222637210) (lf 51133398294557) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 3440955) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 116561655005256) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 127558852591782)) (node (node (lf 29139004465157) (lf 3211631) (lf 29139004465157) (lf 29139004465157)) (lf 6936768500368374268044) (lf 7315529805) (lf 132507057823917)) (node (node (lf 102814874558611) (lf 10201096216) (lf 102814874558611) (lf 102814874558611)) (lf 1482805) (lf 122610110881991) (lf 7986798647)) (node (node (lf 106113677910169) (lf 12080242740) (lf 106113677910169) (lf 106113677910169)) (lf 33538661785629) (lf 123709890928845) (lf 3195149)))) (node (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 126456051843126) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 1004422578034032798)) (node (node (lf 1302673) (lf 3260747) (lf 1302673) (lf 1302673)) (node (lf 11342766217) (lf 2031823) (lf 11342766217) (lf 11342766217)) (lf 8412670172895966150788) (lf 136904835915977)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 11745452199) (lf 778319) (lf 1080995317913600174)) (node (node (lf 121506572230797) (lf 13892812828) (lf 121506572230797) (lf 121506572230797)) (lf 104465886920854) (lf 123709622509769) (lf 68726792364093))) (node (node (node (lf 13221798021) (lf 3375401) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 109964048269376) (lf 55528894275589) (lf 55528894275589)) (lf 106115691405471) (lf 6913040483)) (node (node (lf 14026940557) (lf 3473751) (lf 14026940557) (lf 14026940557)) (node (lf 102816082665643) (lf 125359358771296) (lf 102816082665643) (lf 102816082665643)) (lf 99135164195684672269221896) (lf 7181459499)) (node (node (lf 6715326495144419672198) (lf 12214919222) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 91882494582086001678942224) (lf 132505178546321) (lf 1085498367650955440)) (node (node (lf 6375858207) (lf 13892911144) (lf 6375858207) (lf 6375858207)) (lf 864791196094234776) (lf 1794139) (lf 1024065))) (node (node (node (lf 22541666230281) (lf 3424565) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 15033983072) (lf 30239724216359) (lf 30239724216359)) (lf 12953575601) (lf 1892455)) (node (node (lf 1220629) (lf 3506533) (lf 1220629) (lf 1220629)) (lf 90673421238059478307651620) (lf 1695949) (lf 59930162339885)) (node (node (lf 14563877001) (lf 16107233392) (lf 14563877001) (lf 14563877001)) (lf 132503030800529) (lf 12544200349672429731908) (lf 2039989)) (node (node (lf 18143888220177) (lf 123156845821996) (lf 18143888220177) (lf 18143888220177)) (lf 1548349) (lf 53332555767837) (lf 3326211))) (node (node (node (lf 24740957921293) (lf 3547567) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486285992611741450374) (lf 126457259802696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734143692805) (lf 57731273498697)) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (lf 8707709974640019669132) (lf 6241755149) (lf 130307497500845)) (node (node (lf 120407194820755) (lf 13892780056) (lf 120407194820755) (lf 120407194820755)) (lf 1387137825643986964) (lf 122060287959190) (lf 16712016089)) (node (node (lf 106113677893785) (lf 123157382692916) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 139103322218653) (lf 3260687)))) (node (node (node (node (lf 4630585349) (lf 3490077) (lf 4630585349) (lf 4630585349)) (node (lf 29139809902627) (lf 105565599039546) (lf 29139809902627) (lf 29139809902627)) (lf 4362592311) (lf 123710025212121)) (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (node (lf 11879653513) (lf 123159530176596) (lf 11879653513) (lf 11879653513)) (lf 98531217785703672605851654) (lf 132506789388489)) (node (node (lf 30238650327059) (lf 3211649) (lf 30238650327059) (lf 30238650327059)) (lf 16040452263) (lf 1827023) (lf 62129856946225)) (node (node (lf 8117288054694580748428) (lf 126454307012636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953510041) (lf 119311441666201) (lf 16980353213))) (node (node (node (lf 188423) (lf 3522857) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 117660629778496) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309471) (lf 6913024035)) (node (node (lf 11879587985) (lf 3277149) (lf 11879587985) (lf 11879587985)) (node (lf 129205167038635) (lf 138553498501216) (lf 129205167038635) (lf 129205167038635)) (lf 99135754527527676485861384) (lf 130857723322538)) (node (node (lf 10330320810210796666888) (lf 13422878792) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 132503030849709) (lf 5839167571) (lf 974931)) (node (node (lf 14966595743) (lf 125355600674856) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 104576584825608357357961242) (lf 8389533793))) (node (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 16107044931) (lf 56628540203047) (lf 56628540203047)) (lf 12953460897) (lf 108203214782563847118798886)) (node (node (lf 29139004465171) (lf 3424615) (lf 29139004465171) (lf 29139004465171)) (lf 103915728511147) (lf 1925327) (lf 132507057873125)) (node (node (lf 32437673631771) (lf 16912539772) (lf 32437673631771) (lf 32437673631771)) (lf 3691421747) (lf 12544200349672429617172) (lf 1876181)) (node (node (lf 35736342700049) (lf 16644407340) (lf 35736342700049) (lf 35736342700049)) (lf 33539064504349) (lf 68725718556701) (lf 3482023))) (node (node (node (lf 9887797112474236461060) (lf 3211591) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 57727112241189) (lf 14227767375) (lf 57727112241189) (lf 57727112241189)) (lf 55531042021381) (lf 57731273269289)) (node (node (lf 99516339658901) (lf 3539315) (lf 99516339658901) (lf 99516339658901)) (lf 3288719399) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 981886983952621714) (lf 125354526933016) (lf 981886983952621714) (lf 981886983952621714)) (lf 12148056213) (lf 1777753) (lf 8389615675)) (node (node (lf 123708011454621) (lf 16644472884) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665325) (lf 9298154428528259072156) (lf 3490067))))) (node (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (node (lf 7084274890716363292816) (lf 109963377180726) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 105784551419033653416149022)) (node (node (lf 112710479126669) (lf 3408201) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920688686960707141640) (lf 15034081376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 112713432342661) (lf 13282160193960349040712)) (node (node (lf 7822230220957885309074) (lf 3375485) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7449468971) (lf 13758931085) (lf 7449960551)) (node (node (lf 85835946946058649289785356) (lf 92369446043676) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11437512784544503578662) (lf 48934106505241) (lf 8255135803))) (node (node (node (lf 11074084997) (lf 3277089) (lf 11074084997) (lf 11074084997)) (node (lf 24741763391493) (lf 125356808634426) (lf 24741763391493) (lf 24741763391493)) (lf 4228341815) (lf 123709890896033)) (node (node (lf 2214731785) (lf 3424597) (lf 2214731785) (lf 2214731785)) (node (lf 58827026571307) (lf 138552693194836) (lf 58827026571307) (lf 58827026571307)) (lf 8486466157489704943750) (lf 132506789159081)) (node (node (lf 84023517546408279781031942) (lf 11274616839) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416622125) (lf 123709085556937) (lf 132507192074449)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (lf 12953493673) (lf 136904298930377) (lf 909375))) (node (node (node (lf 1368199) (lf 3440941) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 16644571200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592317) (lf 59930430971973)) (node (node (lf 1812127763) (lf 3195235) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 131956831289446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769540) (lf 68726792478765)) (node (node (lf 10268893333) (lf 14362402902) (lf 10268893333) (lf 10268893333)) (lf 97318390276241) (lf 102157552558725185994768402) (lf 811091)) (node (node (lf 14966579351) (lf 98967589650476) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 1810525) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 3522871) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617059377319) (lf 16913031292) (lf 100617059377319) (lf 100617059377319)) (lf 811075) (lf 131407143297191)) (node (node (lf 29138736029701) (lf 3195245) (lf 29138736029701) (lf 29138736029701)) (lf 130303739125901) (lf 1679437) (lf 139104127639725)) (node (node (lf 87421711769747) (lf 100065759117336) (lf 87421711769747) (lf 87421711769747)) (lf 3691405347) (lf 103367511432038939215151126) (lf 974935)) (node (node (lf 87046201075363972919787536) (lf 12080144436) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 35738221977645) (lf 139103322218715) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 87650737709102135901454371) (lf 117659958689846) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472861) (lf 122610245099679)) (node (node (lf 918828891648401540) (lf 3162443) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10920940892388331913224) (lf 16107044943) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 7822338331541218279556) (lf 136905372803303)) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 8707854109071898083468) (lf 132507192090799)) (node (node (lf 88521223397517) (lf 105563585773596) (lf 88521223397517) (lf 88521223397517)) (lf 12819292327) (lf 53332287234073) (lf 8389501021))) (node (node (node (lf 13221601413) (lf 3227943) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969221) (lf 138550948364346) (lf 55528088969221) (lf 55528088969221)) (lf 4228309023) (lf 1013431976714698912)) (node (node (lf 5436088337) (lf 3359063) (lf 5436088337) (lf 5436088337)) (node (lf 10994736874783114616866) (lf 131955757547606) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 57730333745221) (lf 7449976939)) (node (node (lf 118208171532435) (lf 12080021511) (lf 118208171532435) (lf 118208171532435)) (lf 35737416605713) (lf 132505178579089) (lf 1085498367919587536)) (node (node (lf 2080595991) (lf 13087604776) (lf 2080595991) (lf 2080595991)) (lf 16711688361) (lf 9150593986187843240088) (lf 14093861976347205419070))) (node (node (node (lf 22541666164741) (lf 3309873) (lf 22541666164741) (lf 22541666164741)) (node (lf 1368103) (lf 14228676692) (lf 1368103) (lf 1368103)) (lf 4362477601) (lf 13134568224772871192612)) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (node (lf 59926403964941) (lf 138554572243056) (lf 59926403964941) (lf 59926403964941)) (lf 8560262142083443769480) (lf 62129722466349)) (node (node (lf 10268876937) (lf 15301927012) (lf 10268876937) (lf 10268876937)) (lf 132503030833297) (lf 46734814781461) (lf 2072825)) (node (node (lf 35736342749213) (lf 13892943916) (lf 35736342749213) (lf 35736342749213)) (lf 855787295844155546) (lf 68725718605853) (lf 3260675))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 117661166649416) (lf 127005875298467) (lf 127005875298467)) (lf 46734412161093) (lf 130857387475110)) (node (node (lf 46731190509573) (lf 3285391) (lf 46731190509573) (lf 46731190509573)) (lf 8707709976289488486564) (lf 6241755205) (lf 139104396091597)) (node (node (lf 120407060603027) (lf 13087473688) (lf 120407060603027) (lf 120407060603027)) (lf 11363464594523139899412) (lf 122609976533143) (lf 7986667575)) (node (node (lf 123705863954585) (lf 13893009460) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810925) (lf 123709890928797) (lf 3162383)))) (node (node (node (node (lf 1089541) (lf 3293467) (lf 1089541) (lf 1089541)) (node (lf 93469629776035) (lf 131953610063926) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 1843297)) (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (node (lf 15637749927) (lf 16912449615) (lf 15637749927) (lf 15637749927)) (lf 1630279) (lf 136904835915945)) (node (node (lf 30238650343447) (lf 3408255) (lf 30238650343447) (lf 30238650343447)) (lf 12819226795) (lf 909391) (lf 1080995317645164718)) (node (node (lf 121506840682637) (lf 116558702215196) (lf 121506840682637) (lf 121506840682637)) (lf 12953510069) (lf 136904298930391) (lf 14020088513050138345532))) (node (node (node (lf 7231862348606289805445) (lf 3408169) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552483) (lf 12885549120) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372719) (lf 7181475939)) (node (node (lf 10805715081) (lf 3490135) (lf 10805715081) (lf 10805715081)) (node (lf 129204361732267) (lf 126458870415456) (lf 129204361732267) (lf 129204361732267)) (lf 99135754491495030974873608) (lf 16040960235)) (node (node (lf 7895918115861830975622) (lf 12483354682) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 91882494649641645491191824) (lf 132506252353681) (lf 1085497268139327664)) (node (node (lf 86441664369572614550798358) (lf 116559507521576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1116998272919437464) (lf 6376104027) (lf 925793))) (node (node (node (lf 40133852274697) (lf 3473717) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628003282983) (lf 15301640259) (lf 56628003282983) (lf 56628003282983)) (lf 12953575585) (lf 57731273482311)) (node (node (lf 15944596496403) (lf 3539301) (lf 15944596496403) (lf 15944596496403)) (lf 90673421238057828838834188) (lf 1794253) (lf 68726792233005)) (node (node (lf 7969714099905612644488) (lf 2031623) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607889) (lf 12544200349672429731860) (lf 2072805)) (node (node (lf 35736342732825) (lf 125355869110316) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 68725987057693) (lf 3350935))) (node (node (node (lf 24740957888517) (lf 3178821) (lf 24740957888517) (lf 24740957888517)) (node (lf 8486322024707295297670) (lf 131954818023496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530236715013) (lf 57731273498665)) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (lf 8707709976289488437388) (lf 7315496973) (lf 139104127393965)) (node (node (lf 120409073901723) (lf 116558433779736) (lf 120409073901723) (lf 120409073901723)) (lf 11363464594523139899412) (lf 118761685827734) (lf 1024123)) (node (node (lf 123705863938201) (lf 125356405981236) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 139103053652125) (lf 3293455)))) (node (node (node (node (lf 1409392645) (lf 3522845) (lf 1409392645) (lf 1409392645)) (node (lf 55528088969251) (lf 109963645616186) (lf 55528088969251) (lf 55528088969251)) (lf 4362592303) (lf 123710025212113)) (node (node (lf 927837191354318982) (lf 3227987) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15637815465) (lf 125358553464916) (lf 15637815465) (lf 15637815465)) (lf 98531217821735768159698950) (lf 132506789388457)) (node (node (lf 47832446984211) (lf 3277185) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 1958095) (lf 111225344864161882050265136)) (node (node (lf 8117414157133615939732) (lf 131951865233436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711688375) (lf 123709622493385) (lf 139104060407996))) (node (node (node (lf 319495) (lf 3195179) (lf 319495) (lf 319495)) (node (lf 95119098552453) (lf 123158187999296) (lf 95119098552453) (lf 95119098552453)) (lf 864796144030826654) (lf 106993846205060452603936802)) (node (node (lf 14027071633) (lf 3244383) (lf 14027071633) (lf 14027071633)) (node (lf 102816082649251) (lf 126459138850916) (lf 102816082649251) (lf 102816082649251)) (lf 128107132035271) (lf 1941613)) (node (node (lf 10330573015638421454868) (lf 1105999) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751783081) (lf 6107603027) (lf 974899)) (node (node (lf 10671579287) (lf 126455112319016) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665770) (lf 14967087323) (lf 8389533761))) (node (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 16107724912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 869299194305052832) (lf 108203214755541699262988326)) (node (node (lf 46731190509587) (lf 3457383) (lf 46731190509587) (lf 46731190509587)) (lf 97318390292621) (lf 1794243) (lf 139104396091627)) (node (node (lf 32437539397651) (lf 85772107743256) (lf 32437539397651) (lf 32437539397651)) (lf 3959857203) (lf 990910679573102740) (lf 1876149)) (node (node (lf 53328528744465) (lf 138550008840236) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860085) (lf 68725718491165) (lf 3514795))) (node (node (node (lf 9887797121271134814221) (lf 3227975) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 26940786663433) (lf 14228774996) (lf 26940786663433) (lf 26940786663433)) (lf 97926090784102505085681668) (lf 62129454227529)) (node (node (lf 117108525703317) (lf 3252619) (lf 117108525703317) (lf 117108525703317)) (lf 4228259887) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 1286173) (lf 126454038577176) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 53332287348821) (lf 1007723)) (node (node (lf 106113677861009) (lf 138550545711156) (lf 106113677861009) (lf 106113677861009)) (lf 103916399599773) (lf 1826911) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12842bc4c6b89aa136c2fe47f591de1fd2584c34d03f22c22634c22d13ad319e1ae8bba98a717041e64b098a6a2c22620cc4118a51256234849498cb072c22f4c6382fe17f2630c37518bf20e41444c5d838a034a2a7c7470a9e193262dc2410ca5316629e855698af1c0c39a4c55921a2c02629c7350e6e142435b84e497d70fe45f54c518b7e15c2627c50309fa131a626c439086e027a625c46d098d31261fc898a988f300c3ec8370988b08cc11289bc98870d745854c4188d211ac263433f86a20cfa56fc4d915bd30ce619864e987f147c28c8734987b0fe41e64c3b892e30e629e8568986f138c2fc4c358e7e1cf460c4c3388da1342618c6bb058d30be11b82b905d930b611b82650572085a615c16d033d30a613487110cd5309e1af83df06ed07ce04281f3034921e647f8878984b046c0a04c238d1619a2610c11302811fa647f87e8983f1d4c5234c1d86ba038c60a414b816e00940a5806c9837165c2ba4c1986e62c4c2ab4c178a16023244cc89909a530561b988530279304e2c580eb181130461168681051d303e143824f072930363aa83b4981718d433b8bb717c6192a604c14510a60dca603c35f07ae0dca602c35d0715300e3a287490f2e234c3254c0196a219225ffc63b0c7a2b825fec5d30aad2fee3a1855697f30d745d84bf7822e044c5764bf5845a2fce1ae837495f30f7c57c4be188e62f825f8c375169b1d2c2ab4839969a20e2480c7971202155a5f7c24f05192fb608d876f07112fae21a83c982d20f225e5c4990cbd243e1a5833b013d2136426809091a7243c469480d8b1e2f2a3f0c7e110191fc63f8809097d3214c0a24be78c6a196a56cc1c302f91f8e3f1876f02362b623eec7dd10712c5612784970cd9224e44984d2914b2c544524be58ca22f8e467883697c318d43244bdf825a15da30cc619027d2f76239867f0ca12f6e025828e97b3162c0f0813e97af03c45eac5d5179d2f4e32687470ab12f3e2c48bce97a311cc5a44bcf88e615725e5c1d917952f362c68bcb80b605125e4c0eb0ab12f1e20781f50f3e14340d24bc586a61cda5e1c6a70e6d225645e87d189a61f4444a4bc181160bda42ac25508460e1a405c8c510151f6642a88570fb21f7448688d30f2e1d043254bbf87b60d7c5854b1183de2c425dec4a10d1619b25ddc76d04b20e1a5dcc03d007e0e2a5dbc67704b20a225dac2590cfa0a2a5d9c0eb06f122be48a88ae849b10c41e642498492001c1264bb187de0dc25d7c12b0ae92eb633382a0960718a431981bd16052eae36f872e97531c343344ba78c1215c2489c913122a21425d2caef120d2e8e1a0809e911f0d5c1a1809e8f8f1f1c44784d297430d7c1eb8370973f18d43254b9d920a1f225cdc4a70d32128a5ccc6b70e2a0c7c18c83ca972f070c2e18610972b14f42b340ab897202ac2594b9381d616341b9874b0ab12e463c183be971f02145c24b8d8e821d143268b8b95d20dc25c4c9fd045a2b0a480c90d114f24044534b878ed2109c1c44b85903a027c5c1c169087a0f3240ec2b510392e0629f85cb0ab52dfe250857a96fb05b40694b7b9122134a1fec3fd0799207621d83ca8fbf1f7c40e4b7994020f6c4e44b7785720f425b0c43f07992d4e2198b5283770f341e881bb16c12dd619c809e96e71d6c56842d385a60b6435882b096e3149c3194b6f8bea07dc5b6c5310b5218ca5b5cb130ab12da61f5898496cf1ed45684b6587ce0fac4ef4b6396260dda5b0c317013d2d7e382865c96bb0d243788736910323bc4404b5b894215da487c8f5121d2d663a78a4896af11a423584cc96ab2ba43264b53886a027a5a8c8d311ea22a25a7c3110376027a5a6c7dd10ad207e3f0881e9697243c424c8f510910cfe19f809e919f242c46744fb899e133427d8494969314f42ac4b478a621cda5a2c3f10bba1e5a5a1c4a10cd92d063ff8811920a204259fc8551202211a59ec3af13052cee59d83450692291259dc9cb06a6276a59cc3b113850dbe1f48b3906de21c656b887096730fa4228483f920a20fa527ca4f00292cde29884ce966b16b42d48aba96670ecc1d68a469663250c53f809e91a324044684b2f86a61cc2596c5ad0b3a2ac2595c3530e692ca61c58b2795de20d242ec85d122a201a592c09109a61fc4482889091bb240446e48678fc2219a591c91512252c8608d8a6e963f1a3433540d1837e034409a4b1d923221864808860963709ac33648b3923224044594b198382171242dc7e110b52c5e0a0885390a62c564858808962722ac42c4b118402027a47bc8f70e991f96048805f0fde240c3f24b0f82d20f32586c08505ed1fe644187d781221f5c3fc4b0b844a0dc2584c08501852c1e1f7823306e12c1610a82769607081404f4b018d7e1e5a57fc22d06e12bf61af879706e62bee56e890c91571f7c4554af986be0dca57bc2f705e6084c16449099216242257ac5370c5d2bce3b6863504520964325865d15e3233446cc91511b12bbe48a885c95db000404887c9120a1fc23e6c0010f971f343e54aeb8c962ba642b8ae791ea234a572c35d06e52b8e48588a495c3000426987cb11fe224a56fc4e30bf92b763ec885495b714dc1aa873495b321741c44ad79216214a426c7ef1206213256ac3ff078e0bca0f5c1fb03d6027a569c40b03fa117a270c4e10029) (ReplayFast.packedGroup 6 0x1cda684c03d00760502679ccf30aed341e3b2887f90fe281424d83750cb6341644488569a07107c21087d29a0318d433b864a99ff11cc25c864d19fb233c4434cfb95ce193267cc2290c9533de5058013001200444644cf5915e201a679c1330c2215c2678c58b01ca17542ab4cef8cda0e4c2bb4ced863a1c52675c0e101e62b82674c4730c99339e3e9887f093933963b682590cee339230cc11b0a7a162c4288859115e202c455861899cb18d432f4ce38b361a5425084cd009619b4127828a99c31a54250859b0cda15dc127810f0709186647d86190aad337e381866a99bb1a0c2398bd299b71a6c3984cd9845a335e3a88ac499ab1a543354cd38eae2b0a668c1c103921712667c40d199b1bc43cf4ca38012328a665ca5106e933261ba8cc78eae2e220efc05503be0512662c05b0d0a0a3a661c6710d0a19a42508a7899830aa431e820e997f013c1454cbd8a82044c0654cbb865601d416c4cb988e61a0c3284cb78026004400488c6996b1d6c4fe4cb3820203dc4654cb181d60dca657c6cd17b9325e3418c96995b1acc655c0011953210c1574ca7884e1da41b28b8718820e1a652c013002222da620c2551881328e0098011119532661528aec988309444484c3d8e9e1d544ff4bff88ea15725cdc141100e2bbc5c34b8584a2086c14547f98a261fe424f4b7b8e9e29ea586c2a917212c16114828e94cf1da41c34a6387fe02141764a5f87fe2c3252dc34b14b314cc0614a5586ba24941b98a5195ae217a527c6090b89292e0338535018528ce0b88c3c940b0d841b187cc93d305dc12649af92160f3221ec169087a0f3a4c8c3f706760d2c1e4496f8c6e23da4a5c63911ed250e4de86c913810f265a983c9013d24961ae8388922b0d741c3490b82f2137a482c2f305da1b8437680130012092a481ca39057a002451c82b9057a004446348ff87fe314a47ec3ff170923ee3b78c98802b255400a48ef929623ba473c95d11cd237e49188de9197256446548c9926a2322463c93b118d231649888c491f3250c52748c3928e230a45dc951117522de49288b69143253c450489f9252227a437c93d10dd23d628d8b9a88d7012423544e5808e2c12253c51b094d128e28d84a2894b146c252449f8a26127a24ec5130939126e289849a893f118c24f449d88c6127224dc4630935004e00984e48013002427240118022139200aca5f002923be52a801491cf299c00a48df92de0052465ca63002923265028014918f28cc00a48c593d20052461ca51002922ee52d8014916f264400a48a194b2005244fc9af002921be525801489bf137c00a446b88d60052234c46900291f5643787d4908b21bc422483390de20ca40cc86f10312016437880489a7230c269409191860242000c8c30001205e4618816904323bc41047cf91de1f3a31fc8ff0c7d151e47f8546905f23fc417480191fe200243fc8ff10fd1ff648287fc913724145bd47c9920a1f2243dc90511cd1fb648287ec8fb7240c3ed480f9206203a43ac90310f520f643a883c909721d442548239216208a435c90b10d51fbe46287ee912f231445b488b918a222a3fbc8f50fed008e47a8022911323d446f482b91ea22222dec9150b79083e48a820e8fe724543f940cb922a032a3a6c8fb0e9920a647e874c904723e43a6463f919218fa410c8cb0c7d1ff6463863e8b7b22ec2de4547913e151a3fdc8a10a8d13e644d84f889a7225c269420f9052083a3fbc82b041d06de41181b68fe720840db40cb8ff6032a3f7c7fd019502463fb80908fb71fbc04847d38fe60242011c7db004500063e980008f9f1f3c00047d58faa00025fbcc3f1881224601e8bf68a2f145c4484b9988ce2ffa5c7c3ff171d2d5e28f8b9889f72d5c27d4af38cee2bca3f2c03b0fc932662c18c98978f17dc5e34c3d886230f262dc68d18b532862cd8b5a973711ac5cd4b8786ca2e1a130c03f04c1048e01e812284bf00fc12f454788ca151a31fc4670c7d120623084808e17145c38546078a2a181a23fc46108fd017e01d805e80bb00ec02e449f8082127a24ec0410939126e020849a8a4b14442924127807a049a092c03d024930a63498c28891f11a4247406d808601b2037c04300dd14ee28c853a8a73146429c4137808a04da09ac045026904e60228138960b0c545824275808e09d2139c04704e509de02382768c231474308449188d21242249c46909251c4e28f87128e2b147c38a47178a3e1c5a30ac51d0c29184e28e8612894f11ac25344a388d6128a38cc51f0e31129623584a498630c64618414b8086052a5cbc51d172d034602280d0993f1c1464ec6350cb9326e2508668993314f408d8566973b200c3fac7f501211ffe0008b9d0ffd1f263e48000992f11cc25c4c9584b20a2a649c2bb05dd32460a780c2969f0f045a78370991f0f045a7c85110d3245443440bd817a2d3a646c90d0f2d322e3a4864a91ef245447b433d869e0cf404f4c8985720f2a476c2bb042d1f2e0b280010f96204a448c4d30e16224448288ec990f0f1c1764b4d969a0dca642c5090a160bca641c3ff19030af41e54c7f92c208b44be4c7d89fa14243994c7b845a2b0263cc6ed0ca531de1ab85370e6526361f883df131931d62a7855498e702443f78903104931c63768c5a98df025c04a844098db147428c86308af3)) (q (ReplayFast.packedGroup 6 0x72c0a24937926e26ac3a78a2f075e37aa50fc3490e6125a62c1811b06ba03ac58b8cb0926f25a4338893714521a547048a1e944f09541288aec944709ec0a049699bf228044b48a2302361dbc515893714521d4c3aa87511442278c513858301d62fd44288aef115e0e2c58a8c38944724dc51489691bf2280413c813b14461d4c3aa87511442278c51380eb17ea216442b88ab15ce349450f86950b3612845ad8d9d0ae2003c6d3c1c7026928ae6fc8a0106ba369a49bc9691bf228043a78a2f0eda09646d989370afa169c2d2859b144a28845118da702360d746c58dd7071524de49b86771be124de6d38ded126e28ac6fc8a0112d21d3c51780eb1be22fd45748dfc899b11b402584cc926f37e4500835d1b6609643b6865512d209e409d874f145e24dc3518e171446129c08d8e130716289442f858515c6362c6f64e179bf228041ae82590eda25a43a88753144e288431a80eb17ea214457788d90716197c0878e0b892e15da6d9ce0b143d22d63b6811b0b0e126445a85690e961d1c1c58db30cbd22d63b688b9116a219c444838b0e92197a6d5cdab0fe13856127866c9c27169c29884c7099e00a403680b7017238466c986311c1f16fc5fb4e0d8e9615a2705c67d1c11087e361821f15c138264b487530eaa1d4451089e3144e16346fd4e078282381606d80e90f9138066d5838a99fb192467e84b292d325a41d88e009c071db412c8bb50956197a700ca1d0e9e1ed45174dff81c6075c5f4cbe906f1322e64583709bfb1b241168b9e8d2f1a5c58d4dfb88e634526fcc74f145e0e7c6f54df78b8e155a6fac681045a0a226f9cb6b06f1108620f84211649362e29e80eb17f9048e6c584bc818b03140914be78ce61d943828be6993f19cc64f4df18ea2289a6f7c26f072937b63a98a209bd71ed450e4de98aee15c40e380cd02691fae253859b094901f63f5807c9bcb1dfc6f24de78a7a15926f2c7811649378e3a3864e9a1f03ac6874de18e6e1cbc18987189a0308b46804ceb8b9217446754ddf8cea18d46ef4aff86ba2bfa6efc8b1116a233c41588890c9a12e413d865e821b2c4c5e74107820e0014086485d871621740a04ddd8a7a155c2b28ae31161376e075861917e9376644b8858998b0cb46624dd7915621926eac0eb14a92d465a885549a2b03ac68a4dd38e862f226e8c8f710a1373e2ad87470c9937360ec813e91c312644704dcb866633121ecc3eb07b2278a6e4cb1306e5304e0f08c129b870c546e14dc7846a0dd26e2c16d0799363e5f68d8f11f537063b480f11b81370e10a82c697470d545d14dc187d2107452a4dbf8b2e15c26dec35d083a0e225c9cad715c62e4a68ac22d1a2a1d243a38b6b06e936ee0e5862c9b730e7c50d4d15845a34526dbc53109a136d612c8bbb0cc236ce44488629b6317b429686329afb1b146be4daf8a8615145704dad84520cb43668c0a9b570d9c1b487c89b5308a460548e18eda19f447087490e8e2eec6c7856491c31db412c865f11c62384433889717761d2c2b24da78eaa278a6d2cb0b044a215c3ee8bb49b470d34205845e9b43016c33e876d04b22ed45c2838b051a089c19588909b3f1b4c67c4d9d8cda19a46cdc31d04e536662ac8d97914a05026cac6490e8e15526c9c5310b4e18ca6c8c3c1018e0efc1e086b102ca206444c4d8f912e21926c6c9d508162662080c98b02022322098c13116b52d262c18b489b1720ac4544d898b0631626c3c15d039a06226c2c58b17f9109621284230fa5360e48688a70ab9360653884a1155135fe2a085589afb18dc67c4a5b810a296a6bdc70f0e65359e17e8d669af306a40a04d778602145a6bac6370c9121561b288549aa30d9408b8d509ae7224c31c87cc9ae3043c24b857a9adf20fc3f84d6d84de19aa6b5c8cf15c611f41178bd2860b0f0418282ae9ad30f641ef89e4878b109c1e24d678122359642783368db31b646b1c4d311d535864088164912b14fc2aa41d383a6045c0a145e1912a17826afc1af078135764cc80f7020223ba69fc6391a7d356e6848d3b1649356602b814498830e1c62083889aaf126c32f4d55809e08bc1474d538116143a6a8c425071134b668e8d2d0d96226a6a7c0db0ab1239e54c8013001200444734d4d86560a3a6a5c05503aa05126a4c6f10dee2a440098009002200526a3c5310c5d3516191845e9a870d7c6584d41885e10b43f84d3f843e192a4a5cd370aae21de45e85e2890322643e387d510ee0dac4a58480917b155c27785588bc71f4445e85e29a7b1f2441645bd8a7e05842e68d370b7934ee23284610ab134e60e881b3027d34de29f85b70aad34d60758c069a6714f42a087ff8ffe049a698cc7303c934be232846711ed34b668e865108f2226a695c9c50e9e270a694c9b50012004c008889e9a4f1e0c47b4d2581d608b46884d23821e15da690c82f04c1347e06781089a3b1b0431b864a9a3714fc2e485569a331d9c5584d178512093c335435b813a02541ad4d158c9a235c46a885b11560dd43a58bc88fdf08945d988571092216465d82d905aa01ec03b87ee9a270b6416a807d05561f1c3f547ef81d60d7c15482a50556224c44c87cd0fae15040af81110fdd32de51c8cb69a23163466e4d0f9766214c5e64d0d8b1a11cc4558ae717a532960048ca498d308946344d0b8a5a) (ReplayFast.packedGroup 6 0xd743b4841d124a217c56b837117420f5451682b507a20f2c2e1831f1cfe1cc2197c9c5154e2b1409d8dfb14f614c455e87bb14920e7c09a800500da13ea18bc10f07660ebc1d1898501a2292450d80eb083a1da420c8dd5145a0f541e6831707a1078656d8751158a2d6c56581e10cee27141d78a49065e14c41ac432f95b62d6c5658751158a078433b89c50aea257454c832f1746183473d8abc865f2b6c3a98aa70ea22b143518c3d0aee125c5ad8acb088a261407581e10cee27141d18a1b06ba15d426089df04660dd456e887310ae2b9c42c880b10a223641d78a4907ce1db431a8a9714ca1cdc39a86bf0d6e1bfc381864f0a121414331847d09a2096c12e804b18262af46c981cb083a04f4228832f112113061d78a4906921cdc73f860906b31eec55e41e195b61a8c61e8753154e1d445628577092e2d6c5658445130a03ac31a857503c20864119822d13be27141a483af0746292450d876d06b2238c42d886715ca34d41ea8ca5145a268c26087370e6a39fc2e18b61063e0f32260c4c10542093c223891486b3125c32f865b049e1c0c15084c10e69078656d86a3187a1d4c5538751158a15dc24b8b5b159611144c280eb0c6a0d641d783a31492286c3b6835d06ea214442c885715ba23644058ae710e6197c32d864b0e061afc39787310a620c8c1a48abd13be2f640f083e7070211421accadb0d4630f43a98aa70ea22b142bb849716b62b2c222898501d615d44ae8a99138a337c50d839f1a0a1d941ac4d05949203ac4ae8a9906f234d41ea8ca507ce28b44d189df11fa20741a785350e6a1cdc370871886b318d4428885711b22b9c32f865b1a02093c38186bf072a1cbc3988311039214d419e835899bf18d43b6825917ea341432f44458c6a0ec41d983a51492271450d822d0cee1db41ae82590cbe238c42d8867107a11141b84adb95b615da222cbbb088a2eda56dca7b12ba2a6425287510d1e2b1461e87530aea2a9c2ff8e810c1a182456d8cdf138a37ec4c283b114920f5c1f38a2d13be396c19e8e7f1a16239a66fcc3d0d1e257454c83af18522e8c524809f07ce14dc4ef8e7f0e6d2b6e3a98aa708e630f4347895d1532337c4e283b3075e0e8c61489851492286c04f858d01d62e4c3b4841d15b6384c48b870310b21ebc4558dd299bf11cc11686831bf62e344c283b1074a292450d835d15fe1da420e885115de2c8c1c387af049e337a740c753154e30f43a88ac514f62af473d89c51bf626141d88e789cff1bcc37088e69cfb271473dc3af1cf31eec5244e5b857a1b8438686bc96c305c43078b60901b03c45ea88ad10b61f847098ca507620ebc4c2880d1389384e5728379143608b41d189c49a771754078853d0afe3062699c1710b89252e69d894a962b0d2458a4cbd88ca34ca380c0db197905e600581788df71bec26c87008903118424047ef87da1fba4a5c5151295380e33e8e029b4b0d746d2404f8076013a6dac4611cb5289e01f8a268f0f1db46da45bd8f0e16f26fec67b1bf937fe1f48dfe9b5f11946d74d33807a34ca1e4c3f907912f063798bc0962f1a2c58b4d8b8b16362a6d9c6a31c25296e1028a5a99830dac6604cbd86d232f25f0c67517c11fe602087f89b571a446d94d498dce3522651ca9519451fae02487ea91eb012447a44a78092129a252c049094929660428a58809f01540278daa99970d740758ccb071539de5f6882990ce20a2625c641027613ec025806d1b3202ec6254317862e10fa73ac2b5079539ce41c83709ce320f41444e6f857a0f4220cc3d708322952736c8d30f2d26be12c89ae95db01640298aec9c8711dc11a864c935f19f445a450f8c6a19d432542e58ca219c433542e38106001401a802705c60b6c17283cd0186143c0c8817a82f305e4007800509c626bc72183d09cd71d5c5684e6988e61562733c75915a1399613586991685398e3a78aca89470124251412382461552730c40f0bee1e7a72fc74f138938fe11986cd1c7d39763a88a1299d319d431a8ce8979719d431a8bca9cb711c423b8ae099fb11cc24c86750c6a33f272cc7371c621cd2578caf10cb51d362b488970e99395e29e85dd01ca24026cac797121a229c4688d949cab0fbc11983769ca71d3c55e4e518e9e2a9a727c74f143539363d98c3c9c97392c4ff83db13bd392e1ef83e3138d392624a85050e6d391e28284949c8b1d4454f4e43862e0b1a720c7b3150d38fe31a86730c9538f63a78984993f1d9464f4e3b8ea625da71cc74f1c6f1ecc4c24e358f662842719c751151538c635b87189c5f38bc7188a9d0b0a2a6a718c58b0b062aa2717c97712f615fc4bc4e2d8ea61d544f84e2b81ce01440a24e298e1a19ba713c029092938962ee8d889bf716343418dfa9c472af455cc7b115713886002800f049532961f883e9149126564ca8ca4991f0d7c3be8c8f1761387e54a86ef0dbe328a70ec3170636085a70dc3e1078138664e482251351324e3708c929447288c1c54e17845a0d8c06c83749c1315643a386489ae718dc6b94df9905e1f4a180c30105fa19726f8c0dd06e537b611187cc9bd708b43284c5b83f2316a6d9c70d19353496386866a945b24dc5164bc186922f0243ac8751139316e0f4809e962f2ef46cd8c9a962b1bb41208c5b05ee00bc3ae8507091d28ae3a087969357))) (q (q (ReplayFast.packedGroup 6 0x40429b8e34820327841ab80c30202053c0128a130212232412386e98ea60ee2123c239052a085a040c0f7101a286c20c8081016a0d5c22f8c6f012a1ecc5088a1915ea18cc1d885a10b2e04240bc861482031ecc5088a190c660ebc1d88d930b4226a44b38a071bf6283207bc9c908322d3c06a8e81140203dc20b87830202286c3cf86e90dde284c3ad89e116f20d7c119837510a221a41e08159034200ac0474101960a3a0450089c907c603dc3c18455082e2d3c06a841906be2be44288869078205640d0802b011e136428685010e661cdc5b087190d1e286207bc9c9169e3a04500845f01ee10645058935111e001c0808a1b15b627841238a13001e1d7408483b11431091e22f83531352282c49a888f0646035420c824700e206840e18e5d10ae1f7471a862d1a8e0544503896700b60782123c6d308be0d4c4d4822907c60c8c06a82d9108e2b7457c8b0482031e7c70186ef19ee023c0b581a081ef0d4c4d48a0b126a223c19189c9169e3a0450080d5083203dc1d583b113c2259c70c810116f20de4509885910ae22ac4248ae7048e2324081802b141a0684688816b140e364c5088e8514361e7c70186ef19ed3a162e98c12848f2d3c4e48419000a033c0d08071011e0b6428686d31cc2286a080c69b0202232412380cf0342023c283850d0ca5040601880330056194c0d086dd0dd605ac67b40f782fe03dc464810101f60ee207bc0f501ee0ee2740c93514162d4c740845e9d0705c40d04e8196a62c3c4474e5d86be39525a7c419033e24d45058b4f16a605a4447845e969f2d3c20c81a50a1a398450d89c914020f8c5008419034a2d3c280850d00e2067c4e48e810382117c19183531cba26a2740c9351416223c04f845f16c30c7c3994b4f8832067c0ac89c9126a282c740888f08be105c5a98a0116c21e0c5a78a1b14320eac1d789e11c32323a5a7c7570eb6284c4f0823306be2d3a740c419034a067c038816902d607045b08cf71402272422f832306a626a47018a1b1cbb28641d589e11c320d7c585885710920b643698e5c9c071b7c3cf4419883228626dec319079d309e04482f6883310643aa89e0858310cc16083ca8833380c20c8dbd14221ecc68244199ba634145068a19075e26a420c8c270d461a6c5038a131bf60ec44b34c2789b21e2427185f9141a28641d789a90b8e0ec44b380eb1d02169c3a8853114262fdc116834d1766309c4e44e818762259c1d789a91cfb28345038e7b9bf6397273cc3b11b65384e36984731b29106649a8a0b07be0fbc50089c9069a368c37082bd08322d4a701c7531431374e68281fd1c69309e42c885711562b9c6c48c27141d36f62f485f319ed2fc65718bf09a17216c1bc4d05901a286a609c3ef0da608cc6094cdf8da631ce3bb8796984f39743698dfb1a02281c6d58a1498271df46138afb0f2d2f6e15a82ec97b305c41e64b978d720f2a5b0c80d143628041ef8b0593c22b6e1d58a18901b1d3c50c46118fea200c0934419810a0bca1acc22b043a1f320f1cc7303c507863418b04817f30f405f869b158a1a3c56586a5138a1a8c53d867103c2043c0a48a1b025a26146fd832f8ea62a9a0a4c22d0c6a0d743b682590716217c43188cf0fba2224701864c817f078461e87510ea62b1455380bf02920e8c1d2839f072627144c28dfb14f62d0c6fd8a7b045a2b2c18b88571a090c5e33b8635045a1f745738d010c9a1afc236873709a20c8c5ed4149817e1d4c5538751158a30f40f08a1b02920ec41d78985138a03ac6fd8bf514f6215c5738317038e10642b84317938a257454c8135111e003c39b86bf1a022b2c2508d9c8293286c05f8753154e1d445628c3d03c2043c5248317138a30340958149028e2034524895d15320f5465283d707ce268c51689df067a1cdc73f817103360b9c1e843179492286c08783b3130a034419783d507ae28b41e681c5062d0cbe075832e817f1d4c5538751158a30f40f0810f017e277c1ac83b3075e0e8c4c28a49143603ac1f3832f865e384a1acc0bf13be1d4c5538751158a30f40f0810f138a0d641d2839f130a29240758dfb07ce29ec709853110b22af44058bd886b327143a88ac5187a02fc4ef875303c2043c50d83590c220ec452483e7101b2bfc197c32f10a1184650d89c5154e2b144c2813501d637ec0028a7b0a6a01b427d8419892e12842228aca86b31d4c5538751158a30f40f081c7025615c44c280eb1bf6184453d40bf83c2257454c80bf06920d3419e81330256303205fc753154e1d445628c3d03c2043c05f857106b206fc0e281330256286c4c2876901d6184453d8dfb138a0ebc5248dc10832268c51683ff0799184624b853109422af45658e7d088b19dc66f4359892e0d64087895d15320c5c04f89c50c2214c42508abd1596111433b898501d6337c50d839f1cf1184653d84a508e61a0c6fd8711130a1cc41d883a50d7e292450d8deb0ed2107449284c190ce235a1acc521021e025429a8537062e29ec55e89c508e61a0c6fd8589130a12cc1d883a5110a292450d832f95de06763b48dbc817f1d4c3a88c3d03c215bc0e38aa7158a257454c8317138a0cbc04f80b50a6a14dc05f8a7b157a2e5c3088dfb101a16fc4c289a3028e0672197cac5154e071c18b89c5045a043c04b832f130a0ec41d28a491436) (ReplayFast.packedGroup 6 0x6940a78108817b2ddc3e183ff001a0ae4711823d06b6282c05e8b79046e2dd417a81691d5d2de63e1823d0f6a26b2505c2b9185e0bcc3798cf686b708f45bb87c30f120ffc00682b91c460f3c0b48b7506b60bcc3798d1086b70cf467b423d87fe0d6c11e8c8886b73a745bb87c307fe0ae471182f30de63a0211ece9d04f22ddc1ff800d14160ae4711823d064602f41ad8b7905ea1afc28486f3034a2b045638a1701fa31ec6054b798646105c74e83ff14160ae4711823d043208ec70c8bea96c30964630435b801a02f419184171d3a2ddc74883ff000e282c15c8e23047a003c1ad82f5043208ec0848beb033605a419e435b84f21bcc1ad8b6096ef0ffc0068a0b0572388c0098c8907a205a45bb82f30d7a0cf41888b790e2d2fae5638a1715822c9c4fd4b7996ee0ae41ff83d102d20ba46504b779d3a2ddc0068a0b00261b8435f83ff1c460ae41e8816916ea322420b823d158229144e0899105ca10c41768673158e285c10c823b0c6a27ec5bc864a96ef1ed43e14b4f957e08b44fc438d8d0208bc23e8b4e870b0e3439f838496af0d6c5bb8c888f7f1f0c3da87be94b3388c15c83ff17d60bd23dfc2e50f7e3a7452247bf86da3862261c7b3157510ee74e89fa85d30ae421d826f042e0ba45f544bf8f622b0221dc2b904de085c11d83ff05ca30b43e18e911416388c11e82f3120a10ec0e584c3097e1aac5ab8d6c897f0e9425f8a3b0f7e2a8a25fcc2d057209bc10b82191ba612fc52c87b11d452966520897d14e60fac68744c387fe282c15c826f042e08ec6168e23120a0bcc3e187891d2208f474d876288770ae471183ff05e609bc3e187891d220034505843b190a3aa400986b711fa35b43378c370986296261bc3ff14160ae47118c2d04de085c11d89050f8630dc6e9c2b904de085c11d87b113f530de61683ff14160ae4711823d05e610ec64280130d6e35b41378217047624143558e910f860b9425f8e9d1582374c55144bf935a1efc4e0443b87fe00340038a0b057209bc10b823b185a388c48282f3087a3a4411e800f034a042461b843b013e2d5c6b6866f074a053c35584bf018530de0a38dee85cb0ffc172843119110b9674e82e4960b37ec50342e59d6630dc1ff800d14160ae44c88c2d1c460bb411d89051d2208f410c8b0505e62b044fd89c1142e2fd4428885715de2b9c5668ad316a6028420b89fb06ba1da45518a5d151e1afc1d88981188211f45ab82e49d670ae471183ff001a282c74887c3185a2644176823b120a1ec455189fb01d62604758c3b1159930de00682b907fe388c4c882ed0476282c3e18789185a241461b4c9188be32445a94ea9990a17e274fc853027d3a763d887c29d371a545ab866a97d70ffc00682b91c461f0c179899117d63a126e9cd6d0d2a29dc1d28dfb1301328615c8e2307fe0bcc0068b6119111f0e71182b914160ffc3e18e9f1d392fae11d8e188f873a441ff8a0b0572388c11e800f0f86374c5538ac515a23a6c61782ed138a084411d89ff1d522fac1cf8a1b0ed21afc1d88a1b130a04d40758dfb17ea29ec4288857115e2b9c6808acb0d2a32843368ab3092e15a62c185689d53282c3e18dd31d513a6e1ff8a0b0572388c11e87c31ba62b4435f82e91d3627145ba816907a13abe28481a09d370c8c5628acf07fe3a6c61e45698a7a046c2b44ead8e921cec1c34e9b8d020ae41168ead1d3608b441a883715de233c680864b15961cec10b824f04de245450d4ead882e322243fc7650c6a0a3c6aa805510fe340a755c41d164d1f0e3e183ff1c460ae400682f313223aa65248ea78f722b3a189c3130e293a963a78acc9d4726046fd8a768f870ffc15c800d1c460bcc4c887c29d4303ac4c14b27976e2c9c63347c38f3e1d3c2fa8acd148e1f0c55d4e9f9ba639fa74ece1904760bd274dc289049e085a690cd211a053a663d88acc9d2f1d643a98ad09d2b0d7450c4e2387fe388c6444b75801a30bc1a38b749d270bcc17686bf0432192a63dc9c118f627ea748c7611c323a3e3a98e8a9d1b2b0c56686c915a13a2e3ac8e89959a3a1e3d88ad09d0b1ec4740c7b5148935ae25f866b094d08f611e8d6b05e9386615c83ff07960f440e08e23001a282c19e8e19120939ee38d86850cfe26f26b5c6e51ad539761ae8bec9c470ae40068a0b07fe022c042801316a60f440e088fd087e387418f82eb0d79386615c800d07fe08dc53183d11c3a070404f4dd38dee1b9c009490585e61bcc4824d6b8dea004a688c9c519ef1ec44e04b6186222d82339c67318de2afc33d8ac098df19dc3408ac68ce726f44e08673137d30de3d98e2296f30d742608bba96ef0ae41ff800d1c3a0bb45b0c991087d1a165b086810d0a29ca5b0cac10d0629da5a7c6c90ca12c16108821504da298c1e44a67884e299a57ac4d9186d2b6e0768a0494170ffc0b88b76919303ac2ab480d81d235aa20cc7c9105a0982123c433079d02066e9808082031cd427f873081ef1ecc50d40819432020420c8ccf14362b6c4f083af076226a44b387b31422364c50387531cf62832043c3e30466323a040c0f7083202040d28087033e0d5c0808a1b1c06117c67b817118dd040607b84190102069405a819f012a38d457a86330b8618542cb8a1881032b6c4068a1b01ee0d5c20c845f18de02040d080cf078e)) (q (ReplayFast.packedGroup 6 0x284c08780070b16312a1e4cdfb14e90c4e5608a9114ed02ce19787670ed21d9439e873f148e2b245588a19154a03ac1898ad101660f2455d873913ba08941ba885910ae22ac5738cf11342103c3ab8ac31bf629e42e48acd08761a442508c9b0cda1c440238c5b071f0e3c22f45c98e76172239ccaa506262b441b68cc7065e291c552831315a2103405983c91576162c075873d0e7e0dd442c885711562b9c46485c7199e2b3439d879f0eae1afc56186218d02192a1e4c31315a203ac3b48a190ece2ac43b28ac9065e291c13c813b06da1cec39f83c913ba10343ab8b8915860dd46fd885714f22b9c250859515b62d6c2b88acd0d02192c35f879f0c420e4422f43c981d61cfc39c40b3954a0c4c56880eb0ed228643b38ab10eca2b241978a470e7e02cc55d83c913ba1ce6112837506262b443b38ab10eca2b2442b8ae719a609e409d873b1bf629e456d8acd0b931b343408cf8879310ec3ab8ac31bf629e42ca8b5b008a04cc48740b3954a0cbc52380b3145a0f244ee834d0f6e2b321e4c58b06460c4c56880eb065e291c39e822507b62efc61a885910ae171c2e885d50b92202c455884903be2f2466989a1081e2984549847d1a261afc3cf40b3954a162c1898ad101d61da450c832f148e1cf439f83fb086202cc6408b9713ba08941ba8859115623242e3879e81671da450c832f148e2a941898ad101d60db439e873f0166268467888ad10b63322059c43b08620fec1e5830d049a28cc6e28169194617dc1e48dc3058e0e540068a0b08ba027c05981a4879310ec05e8b40862703ac3b48a190ece2ac43b28ac9065e291c1b6873d0e7e0f241ea83df07e20fbc51689a113ba10c45198c8319461ce4191834d06262b345b88abb1b0a1e94456805b10b629e41ba84a118462e225b8c43b011602f40fe85f3034a068406781691683232c001890e8f4b03ac39e858b1b0a22b43f0883d0282043c1ca8cc317dd1ce63b48a19098610ec2188c831466328c04580bd03fa17cc0d281a1019e232c0018031004a0bdc27f80c311f90f2621d80eb0ed228643b38ab10eca2b241978a4704f204ec39e87390e7e32c4428885910ae21a440588ab0fba361455d87b10f4a2b3456d8a7900b637ec2c68bcd02822b0c61a8bc9039606a408785cb0bba11b44d08b7116820f04516843107f2368c22f83951b860c3c1ab804707912d0606381651682049a5b8c6890dba1c3469286530e62093c10c8323050d2b6e25085950d2236ac2988ba715b6328c26784870a062dc405b806c865f1ed41974b439bf629663a88abe899b165c52c839316b50cce2508db2865f1eec3b387650e761cfc5a18ad115662b2c54c80bf159e0ccc61f832f06ea30dc42b8a7b0fba2b9c25087510d2a2b143408c11099a1932197c0eb065d30fe66c8ad096871d3c5a14c378e7e0dd441c8dca984f1afc5ab8a2c97d72f8c3264b43827609e4221836d07752b6e3488531098d2a665688abd0b2e2aca54ac58d14f12a466fd8aa2951b1cfc739828e9517394c55d4a878ea62a8a541c753154129fe66b8ad0902b20540b24a6b9596277c72d8ace94b31a545a14a3995922ac453c8bbd158527be3a7832e939f1d6455249b588e62f224bac7d51105214e08d8dd48f8312642b2443b88762a52275c4eb1649147e56d83788a3b37e4130451b8fd2017228cc14110a62fd226ac21504e510ee21d87b1153110ee54a87c1147227bc543843b12ea16ac26a443b95222a5428f851908761f0451c872f0d4629ac3478a8d13de2a1c28d8a8309321a944da8beb15161ccc1a689cf045218d4338805b0b0e1d4c67f8a7e8a37146c28e8dbe93df2a543d98a988f832a5421d8a910a32147c3e086a50e5d1f0654a8a990f1226d452c89ef184e1f045434c2795222a5428f851908761cbc3518a6b17d62a2c28e875314fe37ec4ba85ab0c6218a40fb8c6a805300a40364b77844a0de25abc5f508061e7a533c05d0fd21f4a4cac2590709137611f8c2689b70d94533443b88762a5226ac20318d910ee71984dd09aa190421d874f0dfd10ee61b8a910a36136c28f8d491cfe10ec5bb8a8c88771afc21d4775845a0a2a21dc43b09b6137428c84d50a3e1ed451c834d0e6a1a8c5358b5707e2265472085190a3a07f43ba863096af39043bb85190a3a340411688d1121a1e5c3da85c7147218bc3a981cb16ae29fc6878974986f2a444da8c3706922a543528c3e95331d3c54c4c379912137426a8c3699131d3c54a4c378dfe2fae3a88a9496ef1a3c3344b5789b6137426a820303ea2a1c2eb899494b31d5454a47bf8b8e18a2389c86b10bd10f61168b8b1a0110ee3aa89ee85cb0d741b8423d8b4e165c25140bd817a1efc5bb8a590de610ec3aa80bd05d20b946168e2305720ffc11e871b087a08ec5ab82ec887b02f43df89fc847b02f43df83ff0572388c5bb89fd04760bd43798acc817b0ffc00682b91c462ddc05e843d0e2608f25bcc1b1027d2dd654f80eb12f9282e003800f028e0422389c33d0de60bca11ec0bd16ee13643e18713047a3a121adc7551d3108f6218823c817b2ddc26c8e9107fe003400382b91c46003c05e899105e60bb464286f309fe08ec389823d16a607e40d28c91021108f615c83ff1c4600344c882ed047608445bb82f309fe32147488007001e0c841e48c5b0186) (ReplayFast.packedGroup 6 0x31a637586dd1945313661b89a096d3090c11c88ca8deb1bd43728ca294bf004446f4a0b8012004400988a092f303ec47ec0f51195030606087308f8709bc336473f8b8e18ca190c067013d0ba617483210ed22862190c73f0ed20c8239fc76914051cee3b4896685d302cc17483a30742260a266c3a512d50ba62668a4713861f0c5b380b313061d9c5588599025a1d94564836d0e7e0ba43ab8ac317120dc442b8ae70e750ba64ac83d507d20f9c1eb89a113ba28b450581f70bea0ba40d081a502da03ec46547c3899a130a39dc73b16b629e4341864d08e6273a0f9c78912b20db41ea83e907ce0f5c4d089dd145a1f0c37888fd069e021452f82f3057a30dc3ab81f301f6092a266c74f18d202cc39d873f074a25846268b690ece25e426689710ea225f463f868306e21d4c4bb885708e633ea634c0b3074a25ec3dd896a98b71d444be4b6996d225aa626c76512fd23d633788f50cd5312e3738ca2945f0db45178d6907d62872517ca2f149130fe55383df144128be1eb8a2e986f17ac2fb8ca2986b2ba43274c0782e2301a616c4030799308e1ee89a2980f0044004801311dd11a6008801308d130060088013001222ea5f7c3570a6a2fda5d3c52d19452e8e2f88b8f8bce328a5b8c6ef0a521cba5a9c045009215da588cb110b3602fa5a0c4a116b619b42b881c7026a0a5400284fa9623271453d8b03958a37ec5534aeb96262b4a56dc1b102852b4e2c689b4958328fc1cf8a108fef094c3fb4aad988a31a44d2443b9b4e15c205ec43b01790ba621d82e8867f10ec19f4905887624123e1c43b0f852a4621d8c5a951b10ec5d1400988760022008c43b0021243e21d890e932310ec4c840138876004a52cc43b18990cf621d833c911f10ec4474a0b88762e3a4a1c43b162106ee21d81ba91fb10ec47e473d88762d4a04fc43b013d07ae21d81ea8e4f2bac1b8469795960fac52145c9856a10fa2c7c08b05da321401881a4853f2d9452483ef139509ae65289a307d6263a082c7b315a102ce08280b313861da450c839b148e2d9c21d858f020a02cc4e1876914320e6c523876515921d9c5588e6514f204ec1b6873d0e761cfc3ac8757154a2b0c075858d136a11cc45688a910b62b9c6588375180e0f541f383e9043228b44ee89a1185a17d41358671053e192435f8a5f05ee23f4044800b119509ae21d881d04d62c6c0248b8f11fa07ac1a381a1034a0a8406780250211163e08280b313861da450c839b0987291c11ec7bb157504163b4823d1c9e1da411e81050ece283c2cb8e34847b04143b38765047a2ab42cb8ab7065f1ecc731423d820a02cc3b3832f0b2e08f434b89b8820b02cc3b4810513520ebc50183218e9e1ed450d410581661d9408283a3137d04161d1832f06421d9c05981050ea61cf439f89c1136e13343a789b1017e1d442c689bd073e26d44d688ad07d6216c658432f87460cba199c58b0b1a29c2197c0b30e9e26ec3d989c486431d9c05981050ea60c84266874f0ea20e8c38d873d0e7626dc4d889c5137a163473d8943136a11cc6004321874602cc3db89ba820b0e8c4dc40b38ece02cc2e48ab1020a16443938aba820b10ec08285c71416172452c8acd06662b0c1b68b890ece02cc3b48a1915621d94564832f148e1cfc2c784c314f2016c3938abb0bda17bc2f28ca313421c341f88371151a1f6442b83230d7e1b4c3ee873318ee2774145861f049e15c42ba80490266313404f82b706411c9e3d98a0a898736ac34884c28b1f19c43418a791b56130e2508571189e16fc6514105941617243b380b3156204142c884c2820b0ccc2e48ac301660cbc523876515921d9c5588769143229645668a9114f21a0c02d8a0b06da2e2439d873f0b1e041406a80e30abe268423681fd0c9a36c446b849110b600bc1b883d50349041609d836d0e761cfc1ba885910ae202c3ee8ae7051e0a2c326864b1b3e0c8c127846d0d7e27742af8ac115a61c9c005800302091c9e21d8adb0cde1c443938b0295b710ec3328c77189a0e54087856f1b7604f2569c43b0cd61cdc33687110a6e0124626809f02660e52560c43b03fa2b4c08180f90c66232c29b800d1899163e19985c9158602cc1978a470eca2b243b38ab10ed2286452c8acd152229e4341805b14160db45c4895715261cec39f8abb0b1e2b0406a80e30abe2684236864d11ae235442d888b06e212e41ef8497145a28cc6794ac18d06016c39d873f06ea216442b880b0fba2b9c0ef8141028a0a3c1458d9f0352359a548c5930d2212846774a598f62282e0598e670b931d4c05943338eba02ce3b280b3066617245508a5901d62b0473145c9866602cc2e4874f0f622a9a2e4c0b30ea203ac19980b30ece1da42e48a0b0e9e2a445608aab1426133455a4ac18e761cfc11686810d922bac1ba4a91957a2acc2668a1a941703ac199871b01661cec39f8685141608b46fd837510ae2b9c3a7864b0d9229ea505c33301661d3c3d88ac48b931edc199c0b3065e1d9c3b285c9148628f451d8a450e9e292419987a58ea22902199c0eb04f204ec39e873f045a37ec1ba8a3510b20ccc4558d85147d172605987690eca17241cf8a148b931da43b380b30e7a17241cf80b28e7329bc54d8dfb1555172613c813b141e285c506868f01d639f42cd84a106661d445ad8d9d1422)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc677446788ce16da288c5111ac535ce2338d729ad708b47554c8f87c6323a52ac0b314a934e61ff8eb886c70d8c6e44c9d8cee3272663c767198d34de3b78d9090a71dbc4294cd7845a302a0a4c67d0291332e0598cca998735ac2514cb1816637525f8c3ff1d692136201884c8f8310045f8476b8ed61f025e8c04119852f2e3b58bca97070ffc6d84b65875e39e2492c0b31249245605989148923141c24844d5862a1352502c7470ab501160228133013d083641787e9140a017447b820d050d2d060eb80e5027d21de69c8d371ab51e0634c8b408eff1dfc3c0874310ed2a660d28089119513ce3af89fc817f1d443a780be82a716045728b1317a102fe05f87b5158902fe67981531d4e0ecc30b87b5130a02fc29e8583187a03ac1d18a1b083a0d74279811b17da363c73b8dc110be18dc54c4825853a019472444f386ba10742798d8e901f0594407882495332b8c4a544f386ba03ac2c1811b17da370442f8ae309e52a5e0e88e8294d70d7465849a38b022f420a9c74f02a523862f886f70f3d078e239832903c21b5422880590352078c59280f111c1239e2fa84110f3d23862e6855a82a733cc2218ea70f6a27144ae8153130a02fc2b083d906da238435185a70a6236cc1da8751092e129c5628cd5045a239c69a8bb3126e0f545b2826b170607ac19e8e1091cf160c29e885110b222bc455856511921efe2ff87be91c30f643da8153130a27142a48a7b0f571d4458143d98f6a30f205fc617153202fc55941538f6a27146798ea70a9230f43d587510a620db42d580bf0e36110c5628153094e195447083e704d60f6453581f71b2618c42df85f311cd23861d28a1b083a14c435185ab017e2acc4ae8a9714ca256c57f885115ba2bbc5918873122a249412782550242349433587030e22250c6c986310b7e17fc4738bf70f5e139c2f983230efe1e0459289a303b611423d5c7b519ae1ed46798ea7138a30f453d83a5143610742d580bf09460db455984430d0611cc70a8b6504d60f6405e87ab15961a3c6ce47ab883a16043d588e09c2b08b457f8df910a218d45778acb122a1a3c70a41538a62169c35184c7099e054c7138c4f1b253b162f48bf69d8726bc5094ec19012050275fc3bf0416097a75ec1eb03413aee3a88a889d7305b475a819e851b016c1464eb78e8e197275ac5e90be636c2759c7350e6e1b7c38c4ea78f6a3a9a757cac911fb19d4669424591fa268211dc2450476232a754c75515912cde3538b369d4719f44e147c18a7a16043e04e9d930a3a6e3a789829d23033c1e94cf98c6a19dc67c4e85804a00cc6db4e8383ba1fc2740c9f50eaa2aea73fc75516e539f6017848e996732cc4d04e6593ba39944d04611807a184273dcb83067939ce37687369ccb02f46594e5385460b5263ecc850a1631f418c8af69c9f30e467a814090ef21dc5fd4e4188ce11843278a569c6b0c6438c4e338bd634ca05dc4fb092a01b405d84c69c47150447b423d8e9e08f2438c329044a114443883789c3314fc2a0816497e31b9c15e82ee909b17ac7414335909a0cd24dac4790ab90d8656b8bf080bf1d2c1b08363136a1f243f3805e9b4f0d8c6d344f38e861dfc4a5446588ca11845268bc912d913be27784f30ca137260708dc91afd37e65aa82e49be337c461c4df380b2289a6f8c87d09391fee3ea87fa9bdf0af41794ddf817a231a6e5c755138d0826104825e96d703cc23e8b6b1b95374e079847d1b962c4c2ae4da781c2369a6e5c0f31b8d35fe0708d7e99b3100c66c4bdb86722f6a6dfc3cb1b7e0f426b1c4ed1ac51e863d08822999b10446664dbf838205ea6ddc74f134531d62c48c748f5708b41ae825918ce19dc31a885f10c62b5c467888917ea1eac2a788229b6305b473780109b4f150460c4c9d84b232726cdc25909b535a61178d688aa719dc633863510be2b5c4678bf50aa619326b1cd630db5364612c8bca9b0b03c45724491805e12422dbc4f30b6e35ca6b7c75513c925d64ba849c9adb19f453c4cd982e23362108c66d0cd208446cd4d6988fa19326b3c2550a2d357e44384b899ab09c43888cd49a9308cc1bc4d138afe2a9255ec67514f1130e51f84c3157933be1af8cee8e4f1d143a0872689871d3c261435986b20d8c6f84d118c6a19dc6cf4275880209d267fc635158503d607d80f511dd1eae3a087ab0cb92d4631a847316a2193267dc755138533de3af8ac299e71eec55e874f157533be6e88ba099d711cc6ef4ce78e9e273a5a6cad715c62d3213acce704e915ae01e80410ad50c86021832099cf0e5410a83ca99b317ac0cf4275872a0f2c18a827498b317540788c588a3f35bc15741cf839e076c3e9435986b2147a664c6ed1569331e3008de69987144c6734945807a010461c89448a3f147c1b84c7588e6233c571822d0c9a31d466e86370c7233aa63ac473119e2b8c63a8bce87b30f6451789fe99431d8455248d391a61942644cc890985324611684731be5083610682609913322451f874f157b1ed455e4c898f761d3c3d98a489907357c6c84a5f8012004c52f451d807e147239dc10119451b3e07889a085d31b3c03d82d8816702cc39d898305d21da463fc39d143131de1ab873698db0fc44d041ed83fe07b404f473b85d202cc1d8839f0e75287e3498a1e98d7277437986e11945) (ReplayFast.packedGroup 6 0x1492062c11b15de22bc062439981c62952106c1030349078e3798736839f03e408188ee817f1d4c05f419d8922157a062ce0d17d902fe72480b3017e3a0a055c52d0de6354a033c0670eb20e645b3406b8e0a19e432d40678732019c3da8e6a80cf0e643dc8acd0886260c644895900ce2b2403589c30d2602ac0ce85a90a62031439787351c3e2a342f381ef16d906761cc8e7913fa110c4c18c89154a1ee456680ab03e6019c564806b13861a4c561895914f20e8450c819d046627743788b5d143e14dc296870d0e22027c65189430bce182c3cf862d082216644d08ab101e2054a0cec399130639e44fe80b30886322455287b9159a019c03589c30742286420e80ab03e62b24349895909d621445778b23122a093c0f1819d0e82349433587030e2203143d789430a5a17fc65185e70c5906760f18e79073227f44c1844319122a943dc8acd015607cc275885115de019c03589c3074228640ce810f083a24541278ac90d26073c5588d250cd615d40628609174d073e1cc89831cf227f42218c89154a1ee4566806b13860e8450c8ac314f211cc05581f30a7a054c0e786ce83c739e41cc89fd154a260c2218c890f722b34033806b13860e8450c841d015607cc275885115de24541278ac90d261664251866c839f0e6473c89fd1306110c6448aa50f722b3405581f309d6215c5738ac30c9e16dc61340ab873239e43b1406b8732019c5648ac3154a1ee45668e7913fa02cc221898319122564549895714c208b43da8ad103e613ac428885715ba1f74424887300d629e42d485310d2202ac062872f0d7e387c37885e713ba2db431482d9039607dc4a1860908a2268417c8ab10f4632ec03b853d1a06107410640c592b21c343888943174618ca055c32306521cdc37889dc80d70e6473c89fd1306110c6448aa50f722b34561822d0f6a2b440f984eb15ba21cc42b8ae70fba2164455885110d22bbc0338ac90c2e2a4c4ab8a610d0611cc5c6865101561afc3a487470c6e18e40358a19083a24540ce825503c627741728a2d07820efc06381af0a3d01ae1cc8ac31cf227f44c180b30886322455287b9159a1a0c3da8ad1045a07cc23980ab0c7218dc3a3874909d6215c57386510d7e2e3456e88730fba2164455888b10a22c8c457886900ce2b244ac8a9312ae29841bf806b018a04b40e789dd05ca28b420d83c117be125c22686370e8e11cc11686830ca203c40b0815f0ab6144427784b700a635ca172ce5b080223840edcb8f0f3d073e23986830f720ca40f08289009601640e784510396055c06a855b0b8e18cc31685370bfe183404f87af05f21c2c4788260839f107c69040c58c7218dc3a3874908e619440598a9312ae260c5308ab10b02268c1b1855516d603c43e687cf0b8e13bc23389a11126200c5ca81f70b6a031431681a70c2901ae4c18acd0d062b4411681f308e602ac31c86370e8e1d24275885715ce194456e887310b222ac42888af0166255c530857d0b320d8c2ac855516d62ac43e687cf09de119c4748803172a1b6c0628329036206a4228406787322b0c3dc8acd1cf227f422189831912256432a863500ce1ed456881cf143207cc1eb81db00d61a9c2988db716ba11b44ee823305ca214442b8aef15ce0674327810f0d7e1cbc6f084d90e1e12544a18e8502ad076e1cc8e7913fa260c55287b9159a195431a83d7088632240f98a79094a3abc23981db1bf22ac411989dd0de20fa44288ae501e2113647389a087d30e6473c89fd15de348c0ce43e788021e7a1ebc443191207cc55285a90b3229e45588eaf03b507ce1eb83e707d228b44ee89a10de22d5a0edc4731bf2054c11980f113ba268437888e6839f0e644c18ac30742019a055c64d15d213aa033ce79073227f44e1806714321074753844d1ad5019e1cc89831cf227f4059844319122a944e1822d015619dc31a86550f722b343da8ad103e613ac428885715ba23643ee8ae710e635a4680864d0d7e11b42398a790a620c5c0338b6f0732260c73c89fd0166110c64487b9159a29e429886bf1526255c4d08bdf092e33fc38187a70e121ccc191828f08a2076c28d81ce80cf39e41cc89fd0886260c6448aa50f722b342988ab1094e14f4264804b00c6019c1478323065227742db8a2d16ae10043cf88e10bce305c6f78ca28b6f1e0c2db44eb97420de451680d501e226840fb8b5719b2387a055c6770c6a2a4c4ab8a610afa16a42cc8a7915621264239853d19d619345a8876b119a2354301860511b2222c5e5865b096602ac12b870709d50e663a983988a3f37cc14783290662147a6f9c0531be53a9e57f8a5118cd0e661cc80b3017e1d3c741c7b5154d0e6673c839913e120a631a8829177539e61b683991cef38b46504e158eaa2b321ecc75515490e6670a876907b227f44c18399143139263aa87b513fd385605f8e1513f923c641988f09c671b443244e158eb62d9a67fc6710d3a33fc32d4a6382da0f1c084803114c538465288bf49bab06bc06386109b93171c6c44dc18c1238ca6d8c74f19692a664bc8a989b230d943c18ebf09b50b8e26b82e288cf14542334b518cea2d4264ec76d193931662bf8c58998f15fc6634d6389fa13fc3cf487f8cee21fa02fc03b00bd0b8e04a82e28eff1ddc3bf4c758d0631d2677c76f1ced21c61f388708b6f)) (q (ReplayFast.packedGroup 6 0x2b923b1c0e315c91d0e36982330a1d100e2018ae48e8308d46f640b1834602c40cf4739961e027a385c21917e51bd645788ab1bce1efc6c446cf8eaa33da301c603187a2dca33cca7f0c3b1d3c6694603987a27f22fec5750fd615ea2f1c78b0a9623da2e8c0e51c4916de29a8bc28b53062c27b87968a5f1434651451f956a29c46fd89ba8a3708cc5ee45118ba226d2275c35d06be280225bc5ff1b1d03163b780c488a301a4265427f8efa09fa227c839050d112e2e388c8889318d467744478c9e11f43e5442186be30621a7c53f0aad086e10d82531981078e297834f03c5106e2c18561128a33d4684441383562de2208c0eb14d6160c201c11b1d3d0fa654686a50e6d0f9e39c89b8876f214445788fa86df19dc68882291ce2235a19ac6f513b90cc635d8dc28653378c2ad43278bfe23ea17dc36b1619098e1318216843f08f46b9864d043e1922172c5071cf909fe1af8dd115f1099e24283e8847b172c44a41f38d4e1cd20eec5090bf9076e005800311bd075e1c3838904ba096c44840bf82b20622033c7490c9d017e05f8759017e1d5c02f84b700ce04ec2218511076d017e25b8aa50f722b3405f8a9314c2017c03382fb03ba14444fe80b3047a03ac0f986170a620b945d9885110b22b7459188ab10e6075c4d085f5199a18cc31489dd039617fc438845113860c8c13386a71c3e1cd4304870315621ebc2c1877e83af019c25b8aa50a2227f405980bf047a1ee456681f300be14c41728bb315ba21cc42b8ae710b21f7c405885111b203ac0ee82fb06fe2b0c54981d708a20c8c1938ab103b62b2431a827f1bfe04f4087832913ba1bc439b86710d4e0c0432689c30aa20cc46ea8188865314c41338e1f0c1215d213fc635064602cc025832913ba1bc439b87330ce21a9c381865d04fe270a194c87104ce270c35f86a718650c9e03385830669099e19183290e6e1a9c4e141dd896e2a943dc8acd017e017c033851113fa08f429882e503ba07cc5d941dd80ce017c25b80bf154a1ee456682fb082e106c516851113fa110c11e80eb0a620b940ee89a10f521e9c22481d715862564549895714c212a409d885910ae202c3ee8ae7064e160c55881db04ce2b2408781330c6a21fc09e89c300961a9c54684d10e6e11b435f864e864f2164455880b10a222bc1728aa513fa03ac059813b088637fc5a0804b021e099c5588b491bce11b414bc4970991099e0ed839507760a5c13382931d650bee25b8aa515861ee456680bf1526255c530805f0952019c2be87bb157614c42ca8ab11a3214f417d851113fa0b9407581f31766214442c885715ba21a4457880b1156212443988c9179222f42e3847d066a26843bf8ccd13ba0c9c0e5844f1a8e17fc2b3811506de28b41af85b7078216e46b9436f96ae1afc70f82d900e22132193cbe9027e114408c8326866b14f40338bb310b222ac5e4847d1192171c07588bd15ba21cc40584b70f722b3405f8a9312ae017c25481d71bfe2d042e68451022a04646b985b7145a0c9c4ee86f107cd0c9e0548871064e1f9217dc4b7154a017c3dd8abb0b2a2ac429e8d190f722b34298857d017e019c09d8443088e112c3d4851113fa0b940758bb317d2214442c804b115e22ac6f38bc9092e11b426586a707750b964fe8ac3171208cc4e189dd0d4e2d720eec40316ae2f6470f41db894204c434887c3098e133c46584871c4d0296052818a83a3276405e8b831175017e05f875903a212dc28889fd03b629e405f806708862a9464487b90b1a03ac56681f30eae2b0c239805f145a106c3c1835f1a6a214442c886911560f042ae81590b8e1e7c5278e1e80bf12dc28889fd0886322405f8aa50f722b340f9806714f207443ab8ac308e62e4c4048dfb0b1a076c549895714c207744d08b4100be043c4ee86f10f3e0b9425285770c3a15ea0eecb571b82387a0e8c0bf0eb20f5403384b70a2227f453c8a9312ae02fc2218aa519121ee42c680eb03a20774516841b0f060d7c69a885110b2215c56e886911562b9c43983c1077e0dbc4ee84111342075c0ae8c0908a2015c17d833486df28b430b89fd154a29e45498a610f120b2c155841302fe334c075858d046611cc569855d0e8e14fc32786d50bc5077625b81d1017e14444fe8aa507aa29e4549895714c2019c200840313ba2684669805f83ae03ac2c687b9016608cc2398dff06f22e4c028805710b2215c404891711562b9c569855d00be2f4c3a187470a7e176c33a864f0d8a10841b783271aee21dc3d741d1896e14444fe8067154a03ac53c858d07aa02cc0ed85611526255c53080bf00b637ec2758a2d08361e0c1af8d351812214442c885703ae07440ee8aef10d2202c3ee89a1077e0f040a08411018e277415582a505522a5c3088da110221ff470c88f689d7100420189dd134208946ff41db817e1d5c67984b7158614444fe8067156229e405f81db145a273c29e8aeb1a69076e25b8ac30a2227f42758ab1017e273c03384b714f202fc3dc853d159a2b4c0f988ad10b62ecc10c823313ba0d24378840111c21f040ed45118eb602fa275c0bf0eb212dc4e18ac314f202fc0338aa51bf632d225bc74f017d119e35c83d0889b2ad454e8dfb13e9107e0718be8883b15ec06885c487d31bac32943d78dae1b1c44c40bf817e2d9a1d0c7db113a) (ReplayFast.packedGroup 6 0x137404486f3034a17a465b4103899a280c239858d01d624ec5358859115615742e385dd131e040c0f5856f0c5903362668a0306ba02cc239896b0b1a03ac5248617127228dc0668153172629ac51e885f101221642bb88ab021e1574658876b071605042ee84130612029c69840cd899a280c30b896b07aa28bc6528025019a28f42bb857101a2071c1e685c907a103361ae80b308e616340758939146e14f44d1811b1b32228c456805715de1f8472e838b027e104c1848d30806b1d4c5228c890eaa2794059853112d628ec075803507461d444d68db30e9e290424b822d019a051c2508a3d0b0605341bc88510dea21620a6ca4512760f54517826b1cf600920a3c22d148a14c449d8a43094e0c5c0a38857067a00941bc40cd874626b43a88a41045a1d3c524849701d602cc522853112761cd439b87030d7e02e452184a119aa28f43bb85830a7a03342ff8ddd1bce22e43c98d0a819b18c431481eb0b8e09ac48040b9816618d433b8af11a0100d65228c890eaa279451d80b30a6225ac49d8a03076a0d7401a8583147a1d3c3a88a4914821e045218635028e2a341f487350d7e1adc05c85fd0c1232dc3bb86f3139600941198bb110a22b742f18c8c817314c40a387510eaa0ed409a80051c8e1a9426380690ade18c43148ec5040d00d65228c890eaa0ed450189e5147625ac07580b30a6224ec3a880cd147a1e0405c8825006a2a340a3c60d183606e431840358e6a1cdc7238007006a0a8418e82768173291407587511482290c31a80b3019a28f43a78a490a621a94263804b00ca0a6414e849701721cd4471891b0e06198c0a3810f070217f42ff87770f5d051e0758a450282201c4048aef15ae2494572841707aa28bc135802507962f645e08902819b14c408d80cd08da1a94263804b092e393a066c53d0ab23664451804b115e30ec59b40b99492005c42d87e115f22b940a08a1d04d600940878b7d1bbd005e00b8d6e815702e404b85351cb1005e522829f146a1a8c21f80ab12d60e9450183b3135a053c0a3801701aa1d4c3a88a3b09f61d3c520849714922fd42228859148622ac5ad8a3d0a7a03342988a3f0afe2ff2066ca45053e28d4351843f029e053400b84d1092a140c3198c8881570db421f8a45053e28d43518017127604ec0d5874f0ea6042408380cd019e2d6c2fe80ab07aa28bc01287eb1b8a0f440e482b5067a027c29a87190e6902ae14f8a3503561d44520843f148a005c09d836d0ea604240668b5b148618d42fe810714761d3c52480b30d46035449d8c890a62182430681fb013e0c4439a873717ee1c3c18c831f063a391c3198cb71d220e5435281cb01562874275804b139609fc604854b18250c461a0830f06220e541da41fb8a621a8c0fd8d930be62fdc24a80b90d4906ae644813b06da10fc14f8a35002e291449d853109561d4c0848107019e06ac1ea802517e218cc0fd81ba835728f43a98a3b0a7a160c09d836d020e0a7c51a8a4501aa24ec51b8751148206ac50183a3135a36cc11684a706f2335442c81eb1156112c6c941ab8a7a160c09d837f06ba25a42088853181a2dac05381ab085a09e43f244ab947a291414f8a35087e035450e873f0956232239fc74f145d12ae1af85310b0614f46a1842110b2171c45586331792072c2368c0900961a9221fc29f146a169c644429f991203543a88a41053e1d541d989e5135a08b4341843f14062fd442c885711562b9c3a78753149228ec2398deb0c9a1d1c3c7855a89272fd442b8ae70fba1a0c1168635088a2ed4255864c887f1d544f28753099a28ea14fc7550952005c3a88753092628ec4b58a41148a279408481071bf6033c4d6829f07aa1d3c517802517e202ac5c18bd91a660f440e482b5074610fa14fc753147625ac3a88a4113ca37ec4d6801702120334083858d01aa040c51e81530746280a081ca4508e612a449d85970aea13342bb860d140612945728c2910b207ac04f88ab0a6e1cfc2ae40258e9e0a7a00bc7a51ade2914012803311d228fc3528a350e9e00ac018893b002e0f5414f8a2f04d603ec081896b147637ec4d688e117822f6c370800902e220e200bca45004a00cc4748a3f0d4a28d400b88c88d4b169c4da4017802e280c266c3a3135a37ec266401788e61524059836d0e9e29244748a3f00660094018801701aa291449c8a3714620d744788a010466088c11689cb135a0d2435283b3054225ac0838ae502a62e4c127858d10b228f442f838b06c622ac08787cd170215742ba85c70bb2182405588930d5a0022500c0d511d228fc478835d06fe11cc3a78a4906ee216445589a3147a28043a38ad30ab625ac2ee80fb131d28063a78a4901aa0ddc42b8ae7004a00c452289450c9e19c434186750d7e1b4c4d68a4313960ecc59d8a1f175a37a24dac6a31b6d25165aa837691e3169c2cb8a3502a628f2474c6171911239e34d8c7891c30b2c59d84dc91931d4c51d489d8a6a1cd244ac22506ba096462f8bb090ff10cc73a487786be08cc1ed837090e71cf45cb4871857a2644179484d87fe2a4415a8246907317a475e42c385860f2a3f5c0cf1cdd1f6e1bb88d10e9218823e7c4d709c61bf23dfc4d709c61bfa3ddc6831b3d1ee634f8e728f6b06cc49247a7845a0a3a3d1c1ab15b51e2e37587368eff1bdc625476b9d3e))) (q (q (ReplayFast.packedGroup 6 0x1bd20a3c7b712a9011e023832f1251011e0a3895509b2026c02480470e2a19cc33789508deb1d3c4ae469787622562339c5a5129e16b61e48259193e236c46789590e9e25746fe8755126116963a88958828f25641e4804900860034001800b028e19c419789290dea24f429486730b3616b426585a50b4e251c0ed848511f223bc4a78ddb12621ecc3ad895c865f0034001800b0d2e0cba37ac6710092011c33e866d12a1051e4ac8093013602640a386a58ea62cc20a3c9590092011c0a389510d1e19b20a3c95900be24ec26c809b0caa1c640a3893d0dca24c435280eb0762248a352c69712520f2412c895909261a9466d894e828f136435181468dcb1d544ac46a587920d74191834d125a08946304697875e2562339c9590092010c35184ce8cc31b74397465f88be0d141dc45fd8b960d3a2f1c3dd1b091406280853a8b93016c64a40e781ce371a22ec00d0016000c197444b9bf6253a1e4c00d0006002c1978935073e2562197c05f118d08260678208804f009c02f8a4307622b22106c6d30fb2300c58541d188e6373a013c0271591064e18f871881f30fc42ee8b4c804f009c4df805f075e290a013c74f159625fc1978ab71d5227e44a8820d07aa03e41f883df07de1a5c550899d145227640fe8193031a17cc2f48c0103a20af443889910dca117c1768abf0e7a009c52d83c8831b06940c6843e841b112c1cf85c9041a112c2fe8ea913f21d3c565832f156e28545728add121a1d4c55085e3158e1a8c6c981fd08ba1ddc4ce8b470bba2c022e4ca8314ea3aa44fc8b4312fd08364bf832f156e08342f78aa10b92197c53a45c9865e2adc10685ef154225fc75489f90cc217245d94661865e2adc10685ef1542171c225874f15962b7448687770ea21e5c55f86610d7e1b4c35185310e6e0d344ec420d950608342e3874f15961d44330cac704f225fc75489f9157e19cc5a786c90fb22eca106c5c7089617f475489f90e9e2b2c4bf832f156e1d4c5508adf0cbe29d435185310ea2083455f8777142a2fd46f08add18a9197e7548b4313f117f64bf8ea913f203ac54145e38f62398a283c0a709750eee1dd857f0771064e05e89510a0d0636083818d019e05a40c98109121e00c4643845e831b063442645c98ea22d3a2bfc431079515be1af83df06e115b6205873d10fe1ce22b2c73d013e05a4616432f865e2b222a1c535012e1a9c39a8e310b6d141e04280890e7a371445d418f9522213415a818f05e513761af83c2899b132c0aa84c68957105c1c4448982be1c02241c49d17a221f412a8e0088d3045c0e6813e85b70b6c18682c6841b0e7c56440f995960f541f783f107be1a5c4ec899d145207f42f780bd041a22ec07c8d38841b0224106444b80be290a21fc3ff109a068220fc6c90cfe19221f4c5670aca04544ba43b383b2107a1d2c6910e1a1cc21d1c017148d0c2608a8df08413170c56c402f805e141c24a401b823603ac1ae80b3114622b457788af10b61f8472e838b18720dd40a0813f08260c24511801b014e1f940488499106208221a0c0b306be349a18ec225065a0ddc59f82d8825304a42bb42dd85ba344218bc78307822e440ae815f19310c463a7829885bb1b4c736429f972228b214ec5450a8636bc6da8e3285331ecc553412587160e1c0d88124851b1224241846884f709ec4c68c2284f727fc1f2898884d7046c1cc420984f60822103c2570cc107ee455855c83d718d4239868317d62ed20d5c77d11ed005e3b98771002d053e2b684a2829b03a45ff41478a523782081c67d0519005e00b87a4806b126433e825906ba02cc1b8885110ae2bbc46c87dd17760e2c32f8bb5085e10b408f863d15d9005e00b8b58804b1eb447b4017806a1d544f283b3135a0e945018c89004a2bfc56e890d10ae1f74428822d148a24ec3bb8103143a005c1918bb714861d4c51d814d131e17743cb86d313960cf40f781470c62070c0e483cd05ba0f4a0a3c3230a62051a0a6c035076626b43aa89e5074a280c644802515fe215c3ee822d002e0c8c5db8a4310a21ddc0818a1d15ba243452281f7029a171c2f985e90f2e32dc3698e5b139505365228035076626b43aa89e5074a280c644802515fe215c3ee822d06462edc5218d930c66051e51a87290d06345a00bc777006a1d544f283b3135a0e945018c89004a2bfc56e890d10ae2b9c4288a45028e263c0fb801713961b4c3cb8c1f0b8e28ec6c98a350d0611cc6f541478eee00d43aa89e5076626b41d28a031912009457f8add121a2164455835d148a232411680f10bba1e5c35f87370a6228d43418473140a2512081cb2315de322401a875513ca02cc1d989ad074a280c522893b084e2e1c26d8c67021e093c521866b0e061c4433687af1286051a00bcb2315de322401a875513ca02cc1d989ad074a280c00b8a4503ee040c50e8427170e136c633810f049e290c33587030cda1ebc0a3c5ff183618c429884a2820702f41ff8d39118e02240d285f30bd2240c48240258eaa279400b8a4512760f543a78a2f04d6009405e81f71a72231c04481a5033617cc2f48169196e240c19e86e105e503360e183cc806b322401a8a3512d6005c522893b0ea61d3c3a887551476292452089e5099a303406684a3094a30a408183d5145e09ac01281eb017a0d2472d8d39118e) (ReplayFast.packedGroup 6 0x191c0fd484d957616ae1d88c88868f300c4264339868e0ce404f41cf87ee21fa0c7c43f0816063c2d586f30dc2301a0ddc05f039e28fa058c0b10376067a0c3c071030d10fe21f8e8083570d940d5443f887e2aec241c05f158110fe4ea843f09062aea437c50309fa1342241cc890762120a38bc0f10bba3062241c7510ea6120a261c24f0cd9120e55a835d12f62a2c583885715ce0fbc20b86d3098626ec6888add121a21644058851115e2bbc1bf836d153a113402f851f147e120c2138777144a2d143d4899911f60fe455487171b8a010a241c0eb06ba02cc52989490afa166c2098aa9023614f461c840312d22dac0538482887f017c55d8a3f075e2a2c4ea843f10e22ad41ae886f10ae2b9c55d89bb1a220ec4386c35d06da25ec72e8aa90e1a29c43a9844c90e31d4455d486f95762a2c1f78b0b1376130e02f83af147d10fe261835d151627541f7885f15ae2c2c4dd81cf875e2aea07ac9990896021405e81f907f2069421f8d5d01ea073c531484d8fb20dda418cab91515208e1148cae8253128409447ff8d2e1af23f3c69306a61b7c34b87308f1b0bec18b473d828a05040ea889084bf136c5c3825f022634f237dc35f07ba0dc237ac7a911f51abe09a81b9838a06e422f430b88960f3217fc3ed1a9107ae1ee83768363109c42940f3947e0eac1d78ac113ea2fd44dd40a99afe03cc6b94059875e017c522402586da190463d89c1151e254c41880251bf60c02012c9c1106218d41b6864118f62a3c4a9802517e6124c428885715de1f745738d690dc900964e0883106da190463d8a8f12a6038402c802515fe2144185885680b3096431a835d0166052423981eb0c9a016446688d715de236441e8c671a6e2edc0d882ff173a0492012c0f313820964418863506ba0db43208c7b01662a3c4a980250fba2b9c4448bb70eea1b94680864d0a9e327416880a910be1abc278882300ba1e343f3887b0db5009607989c1106218d41ae836d0c8231ec0598a8f12a6218c63386e5106a20dc46c88cf193a153c01246e584b20d74059838b18ce06c45db877505fe02a4533430b93822bbc63388d9193a0c2c12c835d01660e2c0d888310c6a0db43208c7b151e254c52e87dd15ce2edc3ba8d010c9a153c05484f11bca23da180c2590c6a0d7405980eb19962fcc2228c610236045c4288857093623643ee888306021dd402a87d68ad3125c2508569155d0afe2c18c3884c70afc13146a5801e0ae405e8dbe8ce70b2c37d418d8ea62b32001c003031915b6001856c8acb000c2b2418f8006063a21fc003087d195600188708b5b000c43945ab80062132146c003051907b600181ec867f000c19f45a580062a422d0c0031519164e001890a8b1f000c48744df8006137a270c00309c111760018a58867b000c19e44518006223a0ddc0030375112e001873c813f000c04f430f861e09ca18bc3e1062d0ffe1f68b7685c7000c1ff84fd0a1202240b48191121e163c17b8ad5056a0b8c04f443b807a1ffa040ca031316020450b43c98b2615c2197c0e31b9902ee025813c81371a9c29a845081331a4c37a409381c601261f88ae4808710ec2bb40398bfe1eba00ac5dd01e20fc4005837710b22b74455890d001b2fec3cb400b8e8a1d2c4804003801a000c005867312b200340058003002a16ac46f8093013602642d08b310b4e21bc2cb88c30a7a15f41e4893f00721b94462801b15a61d444504015865e0034001800b08ba01244ac8043002a2d9443783b111be1d4c225404392b21d44006800b0006256422e83b111be227c021886f0136026404988a10eaa23146fd86a48087256422e83b100060034005889f008601242d288a10b5a1a3c3a980ba832719540c945438caa150a1d2c6551c6902ae32a80aa804f0e9401348c99752009a463c6551d6509d632a82748423084401348bb963e009a45bca1f004d1f0e3e18026907323d401345798af2009a418c65518dd209672d80268fd72dfc01347bd9c52009a3d6cb15004d1e4e64d80268f032c5c013473f9b56009a39ccd25004d1c666ce8026826304c401347179b02009a388cce3004d1c3667080268e0330a401346f59636009a375cbbd004d1aa65ad802684db09b4013427184e2009a134c269004d199e333802684cb0994013426f84de009a250c4a1004d1a6638880268d2f1c3401346658cca009a349c693004d1a3634680268d2b1a6401346918caa1aa2347c695004d1a2e34580268d131a4401344e58caa139213bc65504ed19be33780268cd719ac013466d8cda009a334c669004d13fe32a8716894f195425344a58caa1c620edc6550949051e3448026808f1a3c0134043865e24a427f800d028e25642d581db0016000c2d088f900be24ec2cb89470a7a0f2408d857d008624f4023850d0a12016c2d2894f08e637ec4988d9901aa039445b81fd080e0692225c00d0016000c47c805f127625641d783ab125224c42d2844a89ff026426b8147008e13fc284862916a61852021c147008e13fc28289590092010c2d384c8828f011c27f850512b20124021800d0006002c4778697127a132c35181468d2f256404d809901261a9434b804712b2017c49d86f512aa0cbc3758929129e37ec1d589308deb0034001800b11de1ef44ae874f12b11a5e491869708b919ce47789590f66)) (q (ReplayFast.packedGroup 6 0x43c5778ad70aea24541b885a7082e0fc4228891b132d00065108773019a29b4023874f154e093c335866d0e060002106ca6d0d06016c54d84a3023619b4127890e819b011c1d7839f0762010c298862f01e617d42df8bef17ee18542258459019900061d789b7073e283412a82511c5a1d4454f822d14420d741d889770e36110c4a08a4d0952016c34184a3041a217c4318ad70fba0dc40738b071c2e1e9c1f8800113a2265c427856d01420cda106ce2d075e26dc3a88a9f045a28841cf8a0d06ba0ec44bb80b3149a083456b837101ce2c1c1f889d1132e0d342b6891b0142105c44f420d8d06016c12a8251045a1ddc51080b3128220dc48b87a7064624a44928923082e10bc31b891b132e0fc457f8c1d10ae072c0ea884908be1fc41fb883f13a20ac4369820d030a0b5a494c10f070200e42ba49238d06016c49284171236265c1f88aff183a215c0e58ae708be367c1fb89d092370fe40fe845e921f0d740598b290ee91d0e574874292171ecc0fd49038efa2bf2375c1fd0bd2183234dc6a70c65187e03482a088070fc4201457383f611342514321953e2bfc5068aa5073e28ea058c171016109b61368b35025a1bac250857304e21a6a136c689166a14c439f84a10e221bac3c084cf090a09b4009832118a207bc30f49018a6218ba347c5310d121654250862f0e2217d42678c4f1c4d18be10281f10c5d0f2625083c90d121a3a06bc15f01ae062243cc8811181198634b866088ff08141ab845e884711fc43c887e85770aec37382ee86e702cc1af837310a22bbc6a8861917da10444b4842311f3029c45048f58a7a16042ab462b80be291a0d9c1b30f5d03d607a862a8e7b03d439e40a981ea02a2372c0f50dc90c0607a8300806b03d401a429d81ea0a7228ec0f50a39006e07a801a862f03d418b421f81ea087a1ebc0f507ad23c607a8ae0874303d41d041d781ea075a477c0f51be5184607a861091d303d46b9404f81ea013a470c0f51b69237e07a8a26918b03d464148c381ea3682212c0f50849228607a8d30913f03d4620489b81ea35023f7c0f50fdd226607a8b24890303d424046d981ea1b622f0c0f50bc1224e07a8d2c912303d46ad44d381ea134a3e3c0f50f8d1f4607a87d0911f03d444d488381ea22623ebc0f50fad1fd607a87f48fe303d43f8409181ea024243fc0f511251f4e07a87d290f703d4653487381ea2e62438c0f511211f9607a87e4909b3a84552414f8c1a053c2fa48318a5a17d2414c45b0be91e3629984c88007000c6d180850895187e2d1861e8e33017c4e547178a660814079471189421654263470d8a62131a34dc59d0b4e027c1908533099d03d607a8a928d1f14c421f85f309421cfc14684c68c8f149c3cf46338a621cda07ac0f50eaa27b2318c6090bea06f4102862f813e114434c87348c5b2cd410185f48c570f843c643018cee0c020ebc76d03ad18a62138d908c4f1db4414420d844a0832312c0f518e9188e1f887168b9319f42e4427f816609fa2a9c22d0aa5146e366851a80d71d9403541298b3a04a213dc3bd04f5185e34f8c708b67185c2d945af8c2e16ba2fdc6170bf517e630b85f88a73185c29c46138c2e184a079c63101e5187e31580f28c1b18bc079460b8c5a03ca304c62901e517d631980f2840308040794205840a03ca0f7c1ef01e507c60f880f28be7182407945e98bd203ca2f3c5e701e517962f280f28be318940794203840603ca2c8c59101e516662cc80f28b2b165407945ef8c4e03ca2f6c62301e514de29b80f28a6714cc07945318a6203ca2d5c61f01e5169e30680f28b47182c079452d8a5a03ca2cfc5ed01e5165e2f980f28a4f17c4079451f8a4e03ca28ac5ef01e507de0fb80f28a2717d407944838b4603ca226c59701e507f60fe80f2887f167c07941bb8d2e2eaa0c9c35308bd063e250866c81eb2a4c07a8193136606ec4b9839f031e29a43a98a7d1bf63aea0c7ca09037625cc0c989b3031e145428980b30ea629f407580431502160c6f388b90ea2216c5fa8a8880871a3c2cd804283f7169c07941bb80be0ec451b4193875e03d20c7c0f515260ec44b98a930ea61d4453e8a8900be28dc0c783af1365063e02f8a3701d62a4c2898445073e282207ac05f146d03ce55d875310622aec2d581fb13322a740dd8a8b12f6017c51f80f3031e289455d8755008e03d44fa839f0ea2072c2d283df0a3e284434c84110f262aa20c7c43f00be28fc1a681fb1332063c55d80f581e610fc16581fb153a25ec02f8a3f1b1a0d340dd89bb0eaa0e7c4fa845f0ea228440758417156a384438640f3887e0b2c0fd8a9d12f6017c51f8d8d069a26640dd89bb15161e2455d875513ea0e7c075864714221134512818f08be105c07a8c6715ea217c0c98ad70e6203cc664444d8eaa27d40dd89bb04b22a2c57c833390a22bbc26d41fb9d022a740dd89bb109a25ec55d864703f615f41998e2f09061d441bf8ab5008619dc22640438942003e38c800f0085191e0dd86a30d36147a0fdc64703f621344bd8abb0ea2113654e836d037626ec5428949156a113411683010905191e0fd8a9d01e22a2c07c883707e221344bd8abb037626ec3a88ab50a3e08b468a837908da216438888ab0ba22aa20fdca9d01e22a2c2ee83f1157606ec4dd8751156a08b41bc801510b2) (ReplayFast.packedGroup 6 0x1b1c35a82d48e7b14b439b834d0e3211443178aa50c82298453c875715a21b3c33689fd09460d745d889390b4e21642be85990c1a202c4558983109a171c2cb814d0e7a2682235c01300120044235486f87da34ea415c11b01d6160c727480386be0f7469d47ab8eaa00a23b7c7ab0c05090612087188ccb140c43786650991141e057850683df07bc079476d805227f231ec365084e2e422aac1270876200c31e82531102355a291c63d12c5107e63c8718835b1e0c2138d9b163a1eba027c769085e226c46f8e008053180c02789eb121600a2027c05f13ca2874716876d12ca16343a889f70c06279c4978773075e0e7c3b889a713c2016c2918aef115e155401085210246202441b8887192e125c00789f311f606b44d785ff13f618bc079400f80b61634007857704b2043c081804f015a050a091c6830b1a11cc57188cf101a107a010c05b0d0616342398123097a221c57188cf101a00822aac05b0d06163423989e7125e171c2ec85dd131207f42fa8521097a221c57188cf101a00846a7821e8a47016c341858d08e6279c49788850a4612f42e385dd0a4226240fe85f4841b1da45778b231b362e1c26d824f0419148e341858d08e6228c466814d083f00842aa41ad88e619fc3b7811b0a7a279c497805b1b3203a406d80e5131207f451188a3115a22a445787e110562b9c2b38143097a107c0d685230e92276a511c4730a7a15542e385d9043e233446a88af1116159c25e85ff0a421832473c8e70e3128861a68718943f161c2b349bb87ee1c62482c5ff0b8e182a3b6c05f0762279219ec33d120900a6014805f13c9078e0f18718805327ac4dd8e4d0a621d444fb86a3187a0e7c4f083af134e0ec43b68029092e339447188d910ce366c51689e3119a344438c49e38a621a8c1a686330e6a1adc0e784a48edb14c43518e2d073e27841d88965075e010c066862f13e6278c0798365084e12da027c2590eda0e2c4ca8367085a10bc44d804f1c0d26ee4dd89fa943b1ecc3014a1593fa26845528a2d15620f744ce47118a621a243884a1198620b1418a866a941b103438c4a098f6236ea502c0e305fd280e36286d5111d28062a0853f11e127fe3a78ace93f30f843c18e1b05f624b2060c0c10a7127d6127894693db26b450c49df846619424eecd1b11e1276e46f838a8fcb1f9421681d693b31c6c59d86a70e610a763a3829c920324044bd470d887e1c320ffc1ff06ae030a010c7470a8238cc10f40198032008414549d786d2388a4e9c45108bd274601784d0939b07f428a897a93931aac49149c78e8221fa38cc9d913be1ecc38c49a58b16006c6c5496384a62d7a38cc9dd0e321d3c4ef492b80362b4a38cc7b113ba1c644b1813b1256276c4e9875113ae0ebc4d2839f07561d4c4e489c713a22ab46fd8301008627324edc9dd0e32276c1d789a493b727744f689dd1b9627744b189f513b627e44e489ff0ac2277438c8963125627340fd853114021d4c31789d10bea03ac29e8583003637da500c9cd04f2276c4b1813b094e00a24ffc96313ba011c35189af139927d66fd89f493f327741cf871892c7258c4ee83b10e3127d63a989d093db1d444eb49d98e9e27722a3c0c90236151a18bc365062d27562f985c49397160c3698e56937f17fc07941bf837e17124ddc7b10c0526d642c885711562b9c70449ad935a270a4d9c759020926b602f839b148d267662c80f116c520ce419888293331c0c335499782c2057444c41eb86be07aa4c8c6011bb90c5e17d831683df08040f7809e931f063c2bc824f021e251a4c6c3f91192128c298872f0e6a11545cb497f8c1a182c29885b092f710fc4bbc5310be925ce0e48614814f029c3f2496b8c5e18324aec32b114125660bb83ce92ab14c439745458a8a047c2b3402b833e00ac0d048f9827e23e40a04951845234445f185c8917708140f8809f0d3209a445d4173861605cc04f40ef81de11f45028d68929f1f6457f49498896117a117c22f197d251e0598c049287105c63349418e02027a49fc6a70a621342319c6a30c6516ee026828e878b109c3c1836519561f341e28b91102616ec1ee8164927b043c354493b88960f2a0f4c1e9086a117a49cc1f10b4e03ca2a1c3550a8524d6353835317ed24c605081d6925b057c0b088f09247128c334490f86922f0a44fc4a10d55213e2508c508cfb1654304459b867a1cca2b2c1f1040a027a1dec05f14750cde1fd8e030bf60b042b2432180022a920a4c53701e502ae12c805b0b92040c5c28227064a0cac43840019c5a02cc1d8839f075e25dc50689b706ba000412c80ab10a2215c57788d90fba0e2c087811b15360524536805b0cfa1dd472241498b361d4454f8e0b19c902ae3b980011c5a0e7c50683af136e0ec44bb8751153e02ac53681db135e05246918a9a815738b41d88977075e26dc1cf8a0d0ea22a7c5fa80e3132e2bfc116800106ba1a8c7288789176230fc4e8856d01562c22188c5310053131c26780ab00510006716839f141a0d741d789b7076225dc0598443008e00041de8311066e21443a78751187e0c8219bc4270f062bbc59184db17da2e1c1278a9b089a08363358703125100061888a21008e38b41cf8a0d06ba0ebc4db83b112ee1dcc3a78751154e2a7c11680cd14da016c341820d00021dd44878835106e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f432780230d8a01fa0eec2d3042e02c400f827d0ea213dc0ee8bf289ef04ec5ba80eb0d0213d20eec85910162144591827906fe096400f82d30ea202cc058813b050619c412781dd153e0f145558043089a29cc3a7876f0cd616343bb8703125205021e2c11b0b0605020eec859101602c400f82830d0607742be81fb089a2c840a041dd803e085c169868109ea1a0c56e890d10a22c8c577827904b21d4405980b1050619c4127866b0e9e1c0c3368497105613dc1e2868514f61a643bb8565125208344928a2d082e0774394891b08be264c1ea83f70bba337c38c41dd81e617d449c85f308a2246c0ee873689ef1d3c59188af02760dfc0218569156614c406687770c5e03cc49b85ff084e1eba27ac001154513ce0a684750c3612d21e2ca6f0d062aaa169c753003d085e00f821705a61a040f642d380be290210bc751003d02c6058801f00be085c4c083b1002d085e00f8681042e0ec462d42178d02017c3d2801e8163007c38d80b103db017c00b40b1803e1d5400f83b11c7a007c01480b3049e096433883b104fa1ddc05887510cd625f438186990d0625c43d985310aca033407989370bfe109c2b780fd92261eba058c24f04b2007c338866d0f6615ca00fc27d0ce2096413c805f148e007c56186810d062b3453c80b10e320d3407e89fd06ba085c4c181ed15a21ecc2988203166a0df415fce0f01e507b61a68ccf081a1bc42798759004e1cc439b8c370d3214a429a81ed1946027c22f85bf086a07143f58a14842f0dfc0a1c13b077103f612c86710506007c5618681159a1a0c53c80b101fa093c516842706ca017c52387690752260c1e2811b17da219444b87610cda2a9424b82be81fb1c6402f8a470752260c412834d01fa14c439b86f10de62b4465181b313421d84552868f0bba039427a8ab081fb1c6402f8a470752260c202834d049e03f422f818f03962ac430085850236050c40388af11f626cc55240fd8e32017c523834d089614d439b86f1020902c612782590ce2007c561868314f20b4c3408acd01fa02c44d0805f148e180c10b89830f660df6298862c842f2b0c1e283f30eee017c52389cb154a1ecc48040b193fa017c52386030752063c55887890596017c5238983023602c410b8a2d170e1ecc43281fd139a25fc44b83271549085e203830b07a20d5c29a81f90e6e06843df86b90a5d02c602f8a47080e056427b8a2d02d211440b880b10b4a1a64160873a816305a4228840702fe117c05883c719660df410b40b182d2114420381a501621a5c1608735016a027a27bc77706ca109c1f18b870e260f02058c407016205a465184510a52143439b40fd85a627f400f8ac30d0629e43408acd050209f4338825909ee268430180fd082e109c516805f148e101c1e6819102d2274a07ecac30b8e158c51683e301fa2d2c66f456380be291c3d989cd0bd2165c3478ca30d2e263207ecac30da61ddc02f8a47080e0d941f18cdf05b2241c0388aef10d22e1c1e081590f6607f44e6868f03362ac407e811b1305151634b8ca28a3322cc3d744f785a627f400f8ac30d0629e4141867104b2093c65089fd00be291c2e3818f15620ea44c180e509eb046c2c18d971b110b4e00f8ac30d0629e43388259049e0b4c1e2c18f15610b4e12c8671003e2b0c3408acd0d0629e41698ad1139e017c523801f15861a0456682590ce21a0c53c82d315a20d74530828304a2093c01f85490a7a0f1427a8b6b09e621bc4d081f50c0213dc45c885b10ee2fd451680d519b22f1c28bc739194513de3b48cc70a8a25d2279c53104062cd427944f58afa344c298820309e706ec2fa84f18bce149c65143c58a92260c426811b0b061462169cac306ba017c52387770da62c1c1f787b310a22b7429888af121a18bc3cb85c712f617d43068aa50d1e2cd42ff8ab111f6260a00fc6cf0f12007c74441b387ee07f42f4817103420214185401f8d9e1a1c12c805f148e0a0413e867104a20954127803f06fe09e439e83c5145a007c38c875f0dda0d341fb8737077214dc1018948803f28b43bb805f148e19c400f875f13fa0d745d883ef10ae2b74424890d05b21e5c03885c70eba19ac5528699168a15944d0817107f2068200fc71b0eee16d4320876914c20f5c36386d7108a21fc28b888f0c7e1d7c4fe835d17620fbc428885716462124169875d154a275c3ea8073003e226c44c81b314a90f16367827d078a244442d84f2878b109c1b2805f148e1cf438d86cf0eee1a1c2da82590c821da45308283050209f4338825104aa00fc3fe8aef10d22c8c5c384f50e321d7c376834d13fa1cc41ef856f0e062e441e088570f5e031c0d785630f2e1ac436c82af078a13c427b88430046205c07681648ac72c8c3bb805f148e1c64376834d0e621c0c3d785ff02b2171c2e244f595de2e1c434842706ca1c6c3bb85b50c821da453083e30ebe2e441e089fd055606bc2b788571092158c36b82d909ea1e5a2b1cb2310fe145c3e8863f0f5e23041a085630c0d1ff6367827d10a213ce2b784f28d0f1a1c39ec7b30d9f190433c46878c820a0c140827d04b2094412a824f0eba1a1c3d886788d0f2a94320805f148e1da43388acd18d21ce4651852d0e6e0d3438c873d095228e434386cf0cf214f447289fd0eee0d745d883ef10a2215c47b88490ffa) (ReplayFast.packedGroup 6 0x2ecc56e890d10ae1f7442c88ab101621445918aef01d602cc023805b0b1a343c4b481410bfa06a4555810f041a15d449b85ff0b4e11442a589150f5e093c4cc454b94ae25343bb8417085a0e0448d828713360cac5a285058fae0f5a1dac3ef110229bc50386f510a50cf638d833c801f0b4c38d800f00520cf61d581ec85a71c6c1d781ec801f1c6c007839f03d9003e3b8882706da0ed43a88c4507de1e240f4871b067a11343a984f501d62ecc428885910ae2b74577880b0fba2b9c486800f0a6224e422886330e6a1afc3df86b717ee1b8425283a5110a0b4c28280971276072c0fe84d1145a13ac025877d12062fa45a2854b1336261c313898a801f18fc0ed8d1114e6253452b800f14250cf6413836d076a1d440f484a70622000462283ef1766215c573833d0c7f26c467489bc867b0fbc31f8d11102d0c46413831083d3209c71d871b104e017c00b83ab00520ebc3a789850a92225c510875112fa1f641ea883b07e224dc4af81e903fa1c4c0d980030896165c0428a5f057a0cf23ecc71b104e017c00b889714421d3c4c283ab00520ebc4b0839f12ce08b457f885110ae2b74577886915ce2434422889f12be07f438984171d4e24544928047049e007c39c88a50fb237ac2e38473110a25c2452c4170e36209c02f8017075600a41cf896706ba1d3c4c2877712da1afc39b85370a5a112c52f8a2d0b6a231244fc8270e9e261438d805f002e0eac014839f12ce0ebc4b08aff15ba2434116885715ce211442c88ab10b6225c510835d0eee25b449085dd01e22d1435f86c30c6625c423986830a5e0f142ad4897904e1d3c4c2871b00be005c1d58029075e25841cf89670eee0fbc6218add121a1d444be86d3112e2d140fe895e862307ec1884897904e1d3c4c2871b00be005c1d5802907de0e7c4b383af12c2310c56e890d10ae2b9c11286d319be171c4428cb912e122160fd8976815302a41a048818da611cc075823300ce2b4c3a58747186a3952033c2330da622b4454885b15ce019c72a437381d60dca437c8771459219602587a6908b1b4423c85d91456193a41dc3df0f5520ae36980148c4f109c3c1862690531c6c0f640018ea60002413c71b076207b231fca0714e629bc08d82590c7e2bfa412c9d10185006633b8018903b249c4dc8961134a271240bcaab1d8625f2201c5870a7a24aa180c0eb088a0104116830085e3038c20142c9800e0b24178471980862aba35ac35f016621a447b86b509b9150602c89c081bf150406f855681d311f40748bd2847b11cc02d858d106e20ec57188cf02462034405823d1a7e35d42ec80db11e113062608cf8869b0d3438c41dd83ba1c620d9c1b30e310cf619e871885970b2c50847fd93c61c623e7c2cb0f9d1fd61658e4a8b37166c38c47ed921e1c6215dc2bb0e31000e00187188d4b1a9438c433986721c622b6c56d0e311f5641287188f8322dc38c465f8cbe1c623d6c7ad0e310b8e17187188cab195438c41cf839e1c623dfc2cb0f7d1ee647687188f6b1ee438c477f8efe1c6230bc6170e311e96737871886630b2c19847a395321c6211dc23b0e311dbe3e0871884eb09d438c40bd817a1c6239ece930e3105e616581788e77324c38c43fd87fa1c62394c2cb1b851c4e6d187188b1f163c38c46ff999e1c6237ecc850e311bde61787188de723fc38c46f199021c62376c81d0e31021604287188107020c38c42b7856e1c62173c2e70e310ace159871885bf0b7c38c42e185c21c6219dc33b0e310af615e871885d70bac38c46e78dce1c62370c2cb0dfd1b6616586fc8113022438c42b985721c621a2c3450e31023e165808e858f0b2c16342c585960b12367caf70e310bd617a871885e30bc438c42f385e61c62045c08b0e311a1e37b871884930b2c12442ef85de1c6217bc2f70e31105616584148c8b1b8438c440b8de61c62202c6f10e3110062008718847f08fc38c4237846e1c621a4c3490e310d2e1a58718844f102c38c4103880a1c6202ac0551a9902ae12c805b0b9202ac0818b85044e265419583250f9a1e8c3e940db81b6308231fc85115de251a30dc4171262112a2d2c5990c1516166c1879680b3016456645738ac62602111c77d0bba157445688a710b6243411181ea8ad3169c2ba45639d622912111c2230c8a2d12111c8a7121a228c111823501661df41af8b4511ee1b0c3688a008a5f235c45680f119b90ad615a8718836b06d43da42ed85da1c62286c5310d3a1cda00cc259193a08b4471885b10ce20f45fa80190dc913de0488d64881b03946a58557117a1734448434d8dee10341a68c7d199d13ce250866e88cb0d9447b43f78be6182a1e2c7470a9a150429f89c712890b4e29881fb10510a0e29886890c5d09f6376871883df14c40f741e78fea209c0f34217886a25620efc6df0d6e19bc44f866a83bb0d341fb845e83a722941e240b18a622cd4317807f86fa16fc079401f803e1eac16982170162007c03f875109ed01fe00f875103ba0b4c058813b003e0a0c13e825904aa0dfc13c8bf310b2202c44588ab00fe295c54f83c50b162aac0a2814103a6077c02181130ff2237c2798a7280ff09f45f9885715ce2164455880b05a6085c058813b003e0a0c12a803f0d0213d42c58d1b028a0504288846503a6077c0ec811311221fc446f86370fda)) (q (ReplayFast.packedGroup 6 0x2834510839d0b8e117c50c83ad082e2b9421089c310b614f45c4852f1d4e2ac439f8a78878b19043b6835f00022a94078895714c208cc1bb85c910a2216442b8a7911562b9c2988b3506fa16f45e985c7126a11e423e80df0aae270c43f87cd11d214f4154820f1562094c34740e98002387c65185270c8e39843ab86ff07aa0fec2048311158628b43b6823306be03a4101837d106229e42be8483154a03c42e440e98002149c3ab8ac30c8e10243b683fb145a0d7c37f82331cc20c441ea84e712ae298474d80e306ee214442c885710d2202c4558ae70ee21d6455283c501d216f44fc888f084e10a42158a190fe2352c4d643c58a4e1bfc0008757158608cc1af837710ae2b9c3b8885109ce255c530857d0b1a0f144188a79068218d414147718c6e1b1432546f5877e386c15289968de703ac2c1853d0016306236dc0b30ed22782321c64314351a8e19c823f05d91956000862a8c87335c4e2463f938618ce00085408a0b1df4436890d077e0f043cb82a502c2057428245598e8e190c2ac4619846620aa2e4c47306ee251442c8747115639a204dc09b013d15c607882fe89d70004275805f076229122b6c85b03d5152e269884289d71d3c27545258d6232aa275c7b109d514560fb831089d7017c1d88a488987000454340ff81fe0c42255c7e3120d1136113831087ef179c1fb401d803a1dd205ec0bd0621102e28a8310868f0fc42ee80f1068d0ba6196822505d10f9e21f828312ed0ede0fe8310876b28b411686fa86230c444d043ab8aca077215dc6a711390a4e15d82930f710cf63c2896e864324e422840db8db6134c47540ab80b6036c0554311800228244cf42e3800231b2169c001130628b40fa80bd05a625e418888cb0112066c0b882e30012191432a431182da1e940cd80850116112c3798ca285a702f44bc8c2b0f450afe325862104f719fc4d8421f919e2b8c40680db043d083621881dc83db0edc53541e98bea18342f985b08363165449c41a9815e1492080c697165d03de296878a808f16442f285f30c1615942b8800f83b61c02000c71b03da1d4c0004003884e3a9a000c71b09ea0004080858b075600a4075839f0006011c07b80b90166003c0d4841b1bb6006c30c8b4906ea11b410c82250e9e239c56241a98ea2003c08083ab00520ebc3a78b111565040600088271c7103de22180811316103c07b40b988860d742758c490101011e000839f0e9e03dc00087b30e3613d40008827075600a43a78e370b16256c0238ab300363162023c82700020eac014874f1c6e0ebc3a88b10801f1ecc00040038ea21d4c1d783ab00520e7c4d4882712c2000438d84f500061d3c40e40038e9e1ecc58840018e3607a416980010eaa00a44148a2100061a8c0fd85310c661cd435f84050c8a102c0808311094a02e42538097138a34a43a9800f0be613d43fe860901d6011c5164101800614c40fd86a3000220a45108283057e152a05cc00110522884001863304fa1d5401484050d4614c439a87030816191435f81fb05a607a44138311092e129c05c87531622282c5ba87fd0be628b4375860904f6011e2e3890280071d44001400f90760fc449b863f130d000e000882914420e7c3aa802905a607a4413871b0ea613d4007844d008e26f44d489b108e616343a7877116221ddc068898703fa089c3898417020220ec49b80030ada06cc2cb85371a52191439b410181662e4c658885f122e043c48a89290aee093c38181db0cd5034607585dd07e215745898a6a819b109c51640478e3620a43a984f503d2011c539858d00b600043aa8029073e284c1ae80eb0166209c066810f01a22e6c0a08937100e26ec57784ab079903363b8800f089a00044148a210aee15d40ed85a70be6033433387310202191450540cd800219ac39c86991416078c04f4047801e11340f480010eaa00a438d88290ea613d40758a21073e02cc6fd822d140e2fcc1808851008e06a45778b230eee083449b89bb039e159422f841708962454492853718ae24a2007c1e90eaa00a438d88290ea613d4075839f01660b4c25183e7083603340078dfb045a1dc45038301023619b41278cca819b26f44d484031361003e0f48755005220a41cf871b0ea613d405980eb05a60f9c2c184a3142629cc1ae89af0236016c42e80470985000638d81ed001e1d4416981e9075600a406680010d460c4425387530e9e2c42000c0cd075600a41cf875103d206c41908a73140e0c040004321873e003c68281b1019a0b4c3a883ab005231140f485c9106e2b5c1d5802906ba07a43a9832101d60dd20d8c2d3001e397a066c00f075600a438d875309ea03340d4c2d303d21d3c33c89c51bf629ea066c71b0ea613d41d58029073e003c16981e9104e010c0fd80cd0e9e34145168ab30fea06c2007c773001e0cf401483ef03d20b4c3a88c450e361d4c02f801709ea2ecc56e890d10a222bc1cf80470eee06a4369888119be2d142e3854b076a26c45038993041a07f449b860b0bea169c29b84510c7f112c48d454b8e36017c00b8283110906a63b9800f067a00a41f781e905a61d44622871b0ea6209c02f801709ea2ecc42c88ab01d60e7c0d48a73008614c41418aab1b9217d20d4c7510e36003c3a9805f002e0e7c50982d3137a1ddc3b9833d00520fbc0f48c4509ea) (ReplayFast.packedGroup 6 0xfbc62141fd856a159432f41f7954e27145598985143603ac11288fb1bb22fca0d9c3bf07820abc0b0854a82870db400083d507de0fc41ef831102860b4a096c22d0caa00040078ad10d2e06cc2258a2d025a054a0d9c53706ae1cca0a9c3df0aae15ba096c2a30d7902a60788aa480cf08cc3a18bf8809b00042a4804d10a2019c06a884d01e20c440fb85e9025a183429b862b015228b40b883f9061502a61b686410002003c56880a90add04b62f485c3033e18ac11383f910dd023e2f985a480cf228c428800114f211cc0078ad115f2268c5168ab100ce260c440805f0b1a291c2ae81b30bba0c42033c5f30002003c5688af9145a16642ba812d14320d745728e5507d60b8c0d98a46809b000453c8473001e2b444ab8a6115de01344c1808f0b8e17a42df831105c603c4033862b02a628b4111857d0b022ac42ba810f025a2e1c50c41538002080c0ee839d075a112c50c89c30a6e0d74116868301e615f42e4406781e21b4c119857100ce215c2ad8ae71bc5023e000804d1306023c51686550406054c188817107f20c2c0cf853702a217d20a9c001001e2b441f880f103fa17cc558853d0b02054c64889ec83fb183430585370afa112c30c81dc811f0004315835f0002003c56883df009a260c1b68641011e02a41b8408f800201344c1820306da190404780a997120eb44e1408f95ba243442b8ae710b222ac000800f15a20f7c23985b512ae2114047860b0be62ac429e89a30b0202a2047c47312ae15f42cc8ab10a7a02a44d1404d90d22bbc23985b5016600040078ad112ae2984440805f01d637ec2c68a47135a28641ae80d1062207f40d987130bd2089c516841707be1df457c8d51078224541df836310ae05640b2820b0342204c3e680710e820144011400f80021c6c3c4804d0b6a179c3ab865508861bfc5308ac3011e003c501891d0f89023e0478e9b0eb20004552804d0bce19543ad876d0dfe0bfc51683db1a86216445588510f0621343ab8ac30b6a14c424082830c6a0d0429e81351561120625488af06be02cc4ab85f50c1a15f42ca85ff156214f45a48b95022a22f45b5833d09010bfe02685e70caa1d6c047876d00021d6442686ff0eae2b0c1198aa505fe15c45f983111466286217fc04d0bce19541fd879f0d7e003c29886ff0eb61db40008757158608cc4288857115e2b9c17f8b9f07f60004338867713860d4c2a18b2b118e0c6449d42ff809a179c32a83fb0f3e1afc00785310eb20004552808f1d361d5c141868f0c1a2ac42ff85c311f6093450c400f809a179c32a875b011e3a6c3b680010eb2213437f8757158608cc552800f14f20c44239858d05fe10a64da885910ae22ac57385590c9d060e34c873082df0fec4a4416b80021cdc39986910d3104d62f9867c8057039407189f0801f01342f38655081e07f43cf808f0eb21d6c37f84d7000207a429b872d0056117c2e1817102d605bc22e897f088204d41dc800f0af5023e02685e70caa00043ab820306fa060c2be85990946023c2078ce70f3e1afc0a8819f0b861bac290872b0e4619a45618ab119fa29e2047c1830b3201342f3865506fa1d6c00087590dfe1d5c04743bb8b462c620c1c04d0bce19541be82030eb600043ac86ff0eae135c1fb85f50c1614dc2e1802b011f0c44561876d156229e40c18aa48057103c0d0802b011d060e07885711626268a074c2a9055623c2026c0010c56000402686711c3e03a41a984e70e6e29e42968ca311fa1f9a074c0011c3e013433889c301d21d5c561868314f214c41dd87371946116432340e98f1219dc33c404d81d2060c0268310878b1b7c3ff84d50f790d3e2cc85a7175d0c862b285ef1af5060e289840f1c05013607486df0eb20004552834f009a270c2738a790b1a0eb474d404d8f1219e436f875b0eda1d640008aa501e202cc4ab8a610d5a08b41908a2d0f060d7c1ee81eb10a2216442b886911562b9c1e287470c6a18e43ff82a3077e0f0c214842b02c2057c293855b0bb6060c4968899009a008a293c47308f211f424043c586821534326432184f215f43ad876d0eb2000455283fb058215941e28e9b077237ec2c1843114f22ac422f853106410f1636f879f0b8e1d6c3b6822d0eb2000455280f112ae04ec1ce8a1917ea214442c885715de22ac3ee8ae701de0f140e88a78878b08b425485bc869f03a436f875b0eda1d640008aa501e2255c3c483c5145a0fec3ab86790f3e171c2938b8906c2217c41b834f02760e7450c835d17ea374c42d852f14f216f637283bb8a621a240dd434f8dbe0fec3cf85c70eb61db43ac8001154a03c43ab852717120d8441b880904f20b042b287890cf21ab474d83bb077237ec68a8d4b0d760af42188a7908f20bfc22f853110b20c8c228872f11560a240d38689069e095c448452787f61b7c16085650f3e171c3c486790eb61db43ac8001154a298422189ad138628643f38b3309ce064c1ae8e9b14f2374c239861b1bae15721e2c0e90dbe1d6c3b6875900022a94356878907ba0f1474d86790a4e08641168233135a28345108a1905de350c151855790a221a431e452787ba0d7c078800114c2110c3c4871b06ee214442c885711562b9c2de8bd308f21f4448f87c489cf0d4c34d43c58f1219e4074875900022a943b680f104061ab432083c50dfe))) (q (q (ReplayFast.packedGroup 6 0x1a240078789000206ec25082150e72004c29486ef0a0a0fac3cf87430e6e1d6c2818a21058a0c561248e950c0509262508603154a2ac41f68c451339085634482150cce19ec5b88012837702a4344866901521a243e1875700021e2434b80130a521bbc1f587430e6e2884336824f042a24ec060c6031586270c5168333143102d656189c3145a2864199876c80c71c0c3ac80a9001e000424b84a10cce018a01bc75901521a2405a80c103761ce401b800880c7018c1cb82c480c72a945588a2d14321d9c3008cc7084e146201bc0a90a521a24377873714421e7c28585c70e5e1d0c1f584870a0a1d5c0008759001e1d6c124866d092e0b1436d831500c60e6401b857d01aa2a944c88b2c862b000438d876d15862a944e186791562376c50c42c581521d5c00087590d12003c1ce845d1d360e542d781d90056043c268804b027a202456b8363158506ee34481bb0a6a14a400486970dbe19ec19b8731062a0b1451041bb8d12003c00081bb00121bbc24387430e6e1cbc1878667073a16bc26340c181521d5c00087590d12003c39f84a1001214a43778505090e1cbc26584c70e861cdc34c804b00c615f4510818f04e61d6c4d68e9b00561db45c481d907da2fa205ac001119502a63ac80c1080202a46d884d700021d5c0078ac3154a270c4f6835306ba10a43a1834d0a7203c45ea8289016a22b450682f710b61c2a214c00f00022a942c48473078a0eb442643c5880a08cc35f842917e50a2611980f117aa0fb45b140a9880203043ab82831b6200040078289069a02a45528589158637ec29783c5130502a6144834d000202a21a6c40f05a61e7a144c6bf080a0a2406a800115862a94426847301e207d46f5840f05a6235c0cf885b02e22efc51642898d7e003c0008ac3154a11cc2c48dfb136a0a244c140e182e20932060c71b0cfa0d3436f800f09b21a5c06086710eb61f9c00087570eda29844ab8ac3154a270c6fd86f7171218944c18837110e03845e788ad078b216c144cbf518fd0386007858908e61b7c34b87e70e36110c07880e1081e0e7404083c5092e325c25985210e660c8c2288289034e23ba1a6c75b06991d0e3498bc488031c6c33e434d8e3619f43b68001154a00043ab8ac30002328c239800f0dde14145eb80f1115a22a442d8ae70e860d3420086ff1442358c285873705ee19c410c864d0e920dd23a1c00f0dde14145eb88ad10b615c2282c40f0a0a1e7a37bc5c70baa164e207879e8a870f442e1860d016a1bdc35185928663179c3ad82790c5626b41fd83ad0f3e1f3c0fe854284270cc416382130c3d1d0604281a08e571a244aa42df83420b7c1e741c1845a2e2c6f5417b857a138c3d283cb038205ea37ac22d129d1b9624c85870971097612e88a08dc703fc205855e8bf7161c61245f78b1a016c6bc8bcc8b4305b43d243098b0637ec075822d0d0202cc428885910ae22bc4558ae70bfa34043108893061223a200bc0170e9e1ec45244415885a1ad20f9c5a103e505fe0bf85fa862305fc20a410b82fe042a046c17f011905ee0bf817a820f05fc083419b83360c420d0c1a10621068e0d18310833f067c18845138a260c422cbc597062117a62f48310810b02141884197832e0c420ccc19906210226044831081f703ec18841f983f20c420fac1f506210fe61fc8310881f103c1884407880e0c42045c08b062114162fb831082e305c4188419183220c420cac195062105a60b4831082cf059c188416d82da0c42055c58d01550f861f086f487c70f8c282456b845a1b921f4c56b07d10c5e1f0831687070e0c49446b59a1223e219bc337001d189e1b2862686e7017c1b94293800225fa11bc237052519963c286b4835b1d940d641df8dc6077a297c22d0a5d148e1ef890288c3160c72b401b8b06006a19cc5d506710f261e4868e85d30fb4174442388c2108a180cdfb060107be59a81ee89fb1d94291439989fa19921aac3f10731009602c802481f303c407c43138626150215dc35505750d3626c834c8cc3051c330414d8b1a0532389c3490f6916de1aa85b68e1b1d5473246eb800231aa133c69d04cd1a160008c6884771d5411d467b8dbe1ffa2abc0011c3d13d63aa8556877b13d41de4501816a140216dc21305b5160633d8a19154a1db40788580860f0c1c656467d94f2000453b45a98bbe16a22b4c9570002254a099c1330ad119e64c18001130118e6530800114b9186650c8ac3164e270a2f5c00115a1176e31a850f0c96193c53c867108da1c322e4c23307de2fe42decafb19bd16965618a79050611cc5f282888b030d74112832d16c10ce607281d9031501fe1ce83a9075a28643b68223138500fe59a8531040601fa01ec03d007e251c4994083812a0ce4041823f05ed13b627484ed0ca1156e059877d06be34ba1b5c0e307fd0a063b68ae51431083e114863905520dac69f820f05020b52060c0c10e5d15665ec8310899b1c8c39084cc8aaf0ea431541a5834a0c42199c3db0665153629b87368a97136c52885e28a8726ec1e545278b2a17cc07944818f2e2e946cd43eb8a6a31da197c9830b160cba1b1ca050ed90cce1998afe86af1d843b642ff89aa1af2171c3e314590a0e342800114f21a0c561426d8a620a0c250859504da133c2fa806d109e2fba169c5eb0621089e2d3809e8447) (ReplayFast.packedGroup 6 0x19c438d85bf0bd201b4568810b0082118c24b867913862b0c53c857b01ca048c02d810f1d8104e6000871b152a19e2085c0010e362b4453089570cf2270c5618a79024611cc02d8d5e80db003c1d4876107b2026c08540638ec21d7c1e4809c80271d7c1d483a70ec20f6400585c7001e000400987350a422b44019c0010e36018a009c001001e1d841ec83a714420e5c22c850915a21b8422a872d08a2002c2e3809d127219ac2be801305861ddc4e18ac314f200cc1418e1280270c3c009400b8a12000435b800b0bca328a005c6b70a12000465183d9027219541d483a70e461adc39085090b8e003c000871b0b7e17a453089570cf2270c072800b0c5e027407985270afa29e402d806d04fa0a0c561812308e6202444384b91ae20502005c655074e00044e18397143217a42e085bf02721c8c35f85c7001615f4079845b08ae159418c8777079e04de51683e50901002e2f483d90e3619541d4867901ca0e9c00089c3072e28642e081390e461c9435b86bf0b8e027425282f9063e0c64005845b079e28b41f28d9b026e217a005ca610a4e117c53c83d5020604dc005885f106e230a09cc00f0bd504de5718909001904ae3538531165504a62f48ca2816f15d4251409d87b202dc1fa809b09c60b045cb85ad0aca10d429b8615013a03ca05bc3a9072e003c221810b080e02da085c6bf020f000438d8ad1145a0f9401b40b78a1200042f480b70c8a328a060c0010e362ac42c18678816f14242e3800f00021c6c2f4808119461b745688ac3145a2ac4019867919be109c1b284aa812b025c04a844108fd02761d480010b6217b42f88509001e0fd404d84e30d6e2e5c2d6846718c611540ca8735098a030a04dc50907ea0ea41cb800f0002328c2df85c10bca17a462983d106160f64219845508ae10d429b80f3027216c404e809b000e018416380a985ce030a04ec0010e3605e406982e701aa030c0258ad11562286433c81d30ba1026e26f82b900db1d7c370403795a22ac433c877708c1004e39a80130b7e00dc29885ef0a6e17b4036837b08bd01b6225831b088207142ba8922806f0004002810480271cd4002801304e60c6c3b08c630bf2101c2f7845e80271cd429087310b8e0014000871b00261b7401b85310ec20f641d48ad100c729844ab8ac314f2270c0108678806f1d842fc403385c62b42008ca2d07b61db2002c759002202a43448669000a02a42508409081e0fec0078001006d00460028409081e0fec054800f000200442508759006d00460318699015214d404f85290d2e0014204840f07f6003c000801100121d64019860f006d00ce01386990152018c29a809f0a521a5c008800900661d640028409081e0fec0078001037100ce0e381be8023009c0318699015214d404f85290d2e0014204840f07f6003c0008759013a00cc00881750b8a071c06940338002003c0548689000a0fec2078409004e1a5c03185350a521a6404f87570eb200cc05b84df013619b427d826500d902de0008ca280671d646518033006e04ac3078578813b041c0858129006d018e002879b00c5026e04f85af0c1e026c20e4063800a02a434484590e6d00ce2ce8036805f0d0c0c140278f3a0016013802f080a02a400284a1092e1d643ab800f0f1200040194027805e101405480050942009c3ac800f0002018c1d685af06a6138c3ab8689013a05dc380809f0a6a0aec0348213104a115c1e5409d86a60c2c1e8809704260aea04cc4e3013a0b1c10b4063804e018c04a81770615018e00780a9000a12843098063000200bc20280270eb21d5c3cc87890b8a0c540b84063805e101405480050942125c01384e30eb21d5c0078001073a018c2bf89e902f21ca409b84310729018e3c480338c062b0c5528ab1145a331c6ec8876805f02a400284a1004e00043ac8689001e0fac1a6879f0eb617041858036800b009c26b875901521d5c3448789000219b4334824f0d32026400283ad09aa08441398007092a13341f5834d1276023406082f4800b026405486890cda1d6c05b82950eb2000400780a90d121d5c01384d70cd2018c39181bb0b5e19b427184050e521e643ad8099016e0d4c13c824f0f12132c723802f00660014357857b0b860f440d18603154a27b42a58a2c80c702a43448759004e1d6c3348099016e1a643ab8001001e0fac1a6879f0b8216fc031830b037315ec01b40b780020ee204cc0a90d1219a434c866d0eb6009c2da84e309ae1d5c0008759001e1e241ce80991d3606e437f879f0e521afc39287230afe06ec2be85af07260e3c2bd81cb037a027c05b81f9099600ac236860314c2255c5618aa5138628b41f68c4517d2345414287ee8377131c71384ce83731d6c00080a90d1219a434c80270eb2003c16985c10f3216fc12683eb006e026e02287ea80c70d4c031809b0372027a04dc095075a04e2031c35309ae31442ce86af000a04bc24a809a806f2a945588a2d10061db2013c0a90d1206ec01b8005004e232400885290dde2dc41f5879f0e861a6428184cb00da0e74139866c804f06ec3ac80a90d12018c3338b7108d61b7c33d83eb004e0cdc1658a2080c706ec01b80a90d121ce400880a90a521a24377872f0e6e0d0c510879f0a061d0c1f585050eb21d5c0078789000205cc0318745049106ee3ac80a90eae)) (q (ReplayFast.packedGroup 6 0xe8c2a0863f06a626b40e982330ad218e40078005075a1d6431a8679021a2a9442682890b16214442c885715de22ac57385111a360d1c0c8844b0c3616dc23e83c48323103c22f83cd032205c42ab879e868f21a4577876d06ba074c11980b3145a00443c18427170e0f0446289d705f63544223433b875e26a20cdc39f135905ce226834b0b1e0cec0b48173068e066a1ccc1d9167a25821c9c2590c6a0d74340822d17ea3184428885711b22b9c64e871d0c410dee4e2898512b6286c180801b06f50e3e1ee822d0166245442a801f04a20704325872708f218dc0d9438d94320c044c143878baa0106078867717ea124c222885110b2215c0208aef11561f7457380ef0ad50cde551833713f50dee0218ab286e7341c43f436f882e319216fc41708ae0b7c1e0436795a2000456742cb9ca60f3a0ecc3ad1671037e1b2842503ad01ee2ea80e501be2772006c76d07da08cc31a89ed15a2260c1a186d300ce175c0ec80e310b2215c56e87df11562b9c486818b001a193c3cb807700f61524165434d8eda27b453c806715a10d0e3b689ed17f22b42006c84d154a162c2e9800c821b1db438d80010eb219f418c84290512213455286f702190a263b689ed109a2fca122c2330baa0a243a5834283030b5c0c083c281f703ec12243478112232a1a1c58916a10cde0128a16866705c465143199432000450b4317945a2ac43b68a19154a004413d43158e82347c0d2430f92ae2ac43b68a1900362a92184c00f0a2606fc3068d630db10bd625b8ab085cf0d141634209810a1d0410481a485c703942ee858d08e6161216fc159033d0b4e1db83f908bd0b2e3bd877908450b1e1db844d08bd0b162cf8830858714cc31642c19562255c0e98a790d56128c470866d023e27d215fc18902b20f3a15dc573057308b434086c9068d0a5609d800103a608cc1f786d31766215c56e8ae7121a3904688884500fa0e7c4998a1700860e3414a407d83a61b4c119831300fa1d2415f421583a629e414182b880fb074c3698233160e215c5738e410fba0854189807d136e3314536407d84662c1c42b8ae70da60fbc03684ef0ee2277c3ee80eb1102172c23e89b10f8e015403e831c857311cc0e042958612283a142c285073e270c6fd8a78850b2c144d4427b816603ac20d837284031d5427a8982829308040a442138a62084c34d4273870a1d2400f8d9e84cb11b40e041d183a60a0c0e8867c849334fc1f4422f80be005a10bc1d30d023a945674017802e291a10ac1d3050609ec2a0421380c61822108c5310d121cac031863083e703540cf410782d20b7a07fc40b090603fc08341d3958618745628001097d071e35b879282df05c43a081a108960b9c1e740a98b2a1852034c5e7068a0e6c0e785650cbe05bc66885430a6601a4054401b81d6006a0e2c5e70406023a00dc01b1b11065e510873b05de0bdc15b8197033206540428089013e117c62e84e0837f144c2c941bd8c1a018c39941b982d20edc4e9408d861605a404f402d85e60bbc016808c8347080c079419d80c619ca0c1c591156105d65668ac30cfe29e2061c0610a56030a09bc40b0b220edc0ce81a4820f1b8c24881a4813b109c18b847b07c1026e56e88d1191501b61198c4680c7003c0008ad100da1a1456186eb0d7e171c315800b14f2018c3b683ef04661724623868313d901b6000862b001601b40318ac3020e1db2036c0010016003c56886bf0b8e09f434285e50bd22a9403680630ed901b61f980f100262b744868c7280272b941ff89ec8017003c0008ad10d7e171c38d853100161db4009827d0d0a1a743ae83ef0b7e170401f8aa5109a19e429186f3145a2ac42ca85270e2e24e42b2844b08a21cd418c83d28027003c0008ad100161db429886bf0b8e1c6c00985c10bca17a43df803f154a21341f886790a461bcc5168ab113761654293824d1272159422b83b91b7a07ca009c0011586003c568800b0eda142435f85c70e361bac651823307de1adc623812b138619dc1e48ab1002619e43798aa5081616f41b140138002171c0078ad100161db437585c918fd002e007800115a21424005801300da0274095809b13862b0c1cb8a1904b204dc3758c6306de0edc2038d44826f1afc2e385c10bd21efc1fe8777026d041e00085e5009a2a9204dc06300161b7428486bf001e14c4036869d07b21cd41a1856502ea318c2df852703de026c0834175800204a204ec5310016027434e84550e690276005812b0026000404e89c30cee2b0a04ec41708ae114c1d4839700da0004005812b0a62004c22185090d7e003c38d8765013a270c29385eb18c6020453086790dd62b0c12c8af31b523444384832b119a235c577883d070e0e14117836710e101b6005812b0026171c00780010bca102c3ae89c30bd61bac1f9877705ba2b0a031c3a906da39dc3af80130002018c55e8ac280c704e400984430d7e171c00780010e362b4433c8ac314f21ddc5f0847311aa365445583d50aba0e5c07280810bd21bac4a883a71385004e22185090d7e171c00780010e361d841ec8063002619c40a3869300da138c3228c63080e0e5c1d4808102722b4453089570cf2270c5618a79045208f4091805b0516221c1278c97092e1ef2036c5090002328c3b083d900c6004c0a3800f075204e42e380010d26) (ReplayFast.packedGroup 6 0x148405d856111f616c44df40bb893e1fe443e8e050bed02ae2b486390da619d45f088cd11ae0e5c1d38aef0fc220f418c80ab19f500de0008037154a1d8400640a9876e102c4bd403780ce195404e813b000201043bb81d30da61e2400680a907e6177401b83c905ba0e9c31f40a980ce14c432a809d02760004020800d03a60e5c1db840706321da41d38cfb01521a241e48ab10182046c05d896b0bfe23ec45c88b10fc2219c4678b87145a032c139838881970edc2218417085a10bc0dc81f30d6902ee033800100821e240ce85970bd2151439540a983a608a403385310caa0104369878915e6302c38183230e66117c0de80630f7e072405485f4813b1954000898307520032043c37d0016139a03fc78308c901ee70a800c80eb02740e940678f66010673f800d83a61db403380410da61ddc006863309d619e41b58add121a2d14261400d80821ddc0e986d30eda019c1f682330ad218e402f83a3159a003403d87b300ea19e41b1885110ae2b7457787dd10922b9c4868cbb0f2e2d142e385cf0bbe2a941f3867d0506016c69f8d7d13be0a2c0f088e110fe0c94417889904c2073421781b5022e056c3f9407580be0e8c566876d00ce010400687b300f61ddc2b4863903a6080c1ce831906ba172403a85c7154a0f9c24182830eee074c36983ed046602cc11186f50136214442b85c70b9e177c423891915de2b9c3058cbb1afa17fc447889b122a359c3d7407d8906080c162803f0a8a084203dc1d300be0e8c68888d710b60dac03f8982801b2b34020877703a61b4c3c480670eda08cc2b4863900be0e8c31f89ed06ba01d4552800d00f619e41a1885110b2215c3d985c9115e202c4248ae70b8e173c2ef83e70cfa021c3a3807d0c95021e34983ed016602ec31880870a5a1594134802f0e721b8205dc0b30afa1644558826b02361ea42b340878d26182c31885ff0a6e021c558811b143d021e2d3894080fb038c1ae83ed046602cc47b864f096212bc2348be9028207540c285470fa60b5c153887e80f7017c1d183ad0c7d00360e9876d00ce01043bb89ed06ba01d4552863f159a1b4c3c482330166017c1d18635075a003433c8343069a038c428885910ae10fc09584e711b22c8c4058ae70e061adc03187bf0bb60a344bd8497094e24fc0e58663070602ea03ac6d301e22d1457d8e5480830d9c3a78041139e0d9a036c1d304663404036856d11ad01b606e80ed06be1e0c1f681d30466340446688d710d2086c42581810f9a32ec15280f508561f4a001c00303a501061b3874f0eda019c1f681d3046615a431c805f07462b3400780050baa18d403686770ae2216442b87df11562b9c67c80ef1afa1b5402086790b160ce4678807b059e1d2c3fb404182760e74020831880db074c566800f0eda019c02f83a3000a09142ea80f107da08cc31c863f13da0d745f9885110b22bbc40587df075a19e42c584690672374c1d980750fc9019e03e84c300fa1db404383ef03a61b4c03385690c72017c1d18acd154a1ecc1db840b12f619f414181910cf2016c0d7837f041e01b43a4835f0f7628b446b8431107a0b4c19181e080db0fbc369806d00b608cc0e08b0b08ee11c442888570fba2b9c02a828b03c21eec6be8d3f064a1d1c2f0851d083216e408880d90195083e1f786d31a2210f446b835f107a28b40f0843106460b4a0d7c279077106460e98483073a1b8c05c826480fb1db4043806704f2017c1d185490322083c03e837f052a06ba03ec05f07461ecc1db80010a92074c13c83190446172442888570b8e22bc57383b10cf201f40fd80430c160c9c557420f80be0e8c0c880010a92074c1cf8336835f13ac33c41918eda021c03382d100be0e8c566819106321ecc1db854907de1ddc0e986d3046606bc428885910ae2b74455884915ce24343cb85c7041e28b421883f905a606e419182ca841f22bc02f83a3159a15240e980b30c720d7c107821509520df41e48679109a2ac40608293169214f42ff847d07d10b4602f83a30eda019c0438191063215241f781d31a22235c42d81af84660de41ce884c83232b342a483ef03a61b4c02f83a304460d743d985c9042a214421e83b70b8e0df41e488af052619e41938ab0810f0d9c673836703222b34043800e83231d3c1b34087835e0c6402f83a306ce103c03385690c721db40e98acd000a0e7433b86790b16345423c847d05a210c41e6808703210b460e986350eda28b40088bbf06be10f442886c5043628041a041af9d2e06bc1de8aa4835f0d9c3a780670eda0dfc02f83a3081e09e40e98233159a00141c6825903ea02d40c184171d4e319c30c82d10981060e22f83cd010f05a4228406783a61db4119805f074618cc2a0863f13da0d4c1ae834706ce0d2c1db839b154a102c4bd867d1762019c4288a2d15de0b4c1d68417089619e429b8e5d030617d2033c42707de0d740e98233176217240338153010e21442dc82a515de21a43148b87105a031c0d78d6087370d2c2a0876d068e0d9c31989ed0c7e017c1d183b706ba0d4c0e982330c722ec42e488510b8e172c2ec8aef073628b416983ad082e112c33c8537110239742fa8a790b2a2ac21cdc1d304660d745d8885115de109c5c38153010e0aac06381af02ca2064441434b868e1ecc1b343478eda18cc4f6835d00be)))) (q (q (q (ReplayFast.packedGroup 6 0x136c31e88550226094465581b30d9611ec27784ed00f213e203bc6ed0755013e1c5838506d2013a035c7b11d2d01060208e9680bb022c65140418f62010431f4055801a113402a40418c66010431540558a2a03fa020c3ad0081011e322807680831504006834900d618cc4f689ad13061d843b6835d008214c4054843f0d4e139c10983f101c6018c37583e712f617cc0e58ab1094e046c267804b182901063b6835d130615a431c800d06921ddc33e80410d2601540238ab10b0e01fc20582e7076e105c72e885f15ae21ac02e8a2d0faa112c3a081e3066501761ef8af901aa0b7a023c693001a164402e80470dd6328c03bc6970f810156349800d1376015403b8a2d10a22ac42138aef0b22245402e824f008e145a020c76d06ba260c3b4800d06921ddc0e985490c6a19d40ed809115620274020809307e2038c428885910ae2bbc43488f70fbe2b9c721809b145a186c0c981fd03960f3c39e8159030d026e2138b8709b6026c1e0409d83a619d431a835d0eee00341ea844d137601540718a2d10a2215c13f842715de21a45738355122a0f04721809b8226096c0b087fa8123074c33a863506ba1da43bb800d0b0e046c24c88b50e9a096c03b807f05ce105c72e80c510c62144466888901ce196c383829c80ff0fc4178836f04d501de00683d5089a26ec066826a80831644020406b8a8218cc0078ad080bb167c296863080ab0f543b1844c808337a409b40059a56010402f801715a200145688055001a017c00b8a0d0022260c4d68aa5068a074c20286ff0dee1d6c187805d03b616cc0868c5104320bdc285817f032e328a02ec05f002e003437f8405141a0d144ec85b70fda14a402e800d02fe00b427183a480bb1bfc2028a0d068a313411b81970e1e1aec11f809f05e6138409781670332034a002c00500ab1edc2a040418f6e18ca008c05f03b2005a006c00d0f6201043d580410ea60104035801100aa2c0c02e407599ce2a9a035c00d0f62010402f801700aa0ebc4e2405d89d63a7202ac74f00810046020801116f5010602a8e97001a1ec4301801114f200340e98aa50082208c46b885b00ba2b446fd8e9d0ae200343db805f002e080c63f81d3002229e400687b70a26017c00b840f1046235c42d871b04f21aac19682290d9a2fd406a85a5034a093c280814f0cd9010673f805f002e270c552801114f200340e9876d0466146c46b885b0081017602e801114f2074c552800d0d9a2f8446b883d065a18d446688d900d61c6c0ba88d111e61c1438f84ad03c1017673f800d03a62a94366801114f22f844e1805f002e235c42d876d046601061d68288802300343d88041002212a402f801700ea13ac3a78e9d0f56256c532839f01c6017468240758082017c00b806d875e397a020c00d0f622b443ad8e9700221db41f6800d00820cb40e9822915a2255c53084a900be005c3668aa501e201fc42382d5054601b402e8a19013612a40088a6112ae03c402e81d3001a1b3411483ed065a01fc42382d900ee0b5465d886d06be07ac15282a901ea215c21587dd0a3a37d202ec1d3001a1b3411483ed065a01fc42382d900ee0b5465d82e910da1a04621835d18c21c9c0e0885110ae09541288aef0fba2b9c6088d7d00ea0ac44208843107e1fa43e6809109a6226c02e811d02c607340da81b680db003419681d304521b343b683ed154a03c403f884705aa0a8c4ab8a6100be005c2c0806d013728b41fd857e80ff2b743ed40419cce2b443ad804080f7074c31a870506ca1e0c3b4886911b22c8c03f83c117ce1ebc29f815d093621e4303404195a2270c00681d30eda00441f689ed06ba08cc55280f106ee215c5738e3f0d2a214457784a900be005c38d83990082026c55885950942027451683fb00f6263c323879f0b5606ea04ec93d170d026e1ae81d30a7a07b442989690822160c5b58605085a029a008c00d0f62004202ac7b10019004674b805f002e01041db80110e9e180c55381fb00be005c1d781d300aa13ac1cf804303ee24141bd4055801a074c4e2832d00be005c366839f0c8500460208ad1013a1d6c00681d30d020cb411482790e36017c00b81bf0f9e144c20783b70d9a1db405580b51306213405d8a19019628b4008835f177e026c18e8c6110ae211c03887dd15ce0b540d281a100aa34fc15280cf02fa069c28e40cb881e003438d81bf0f9e0edc218824d0afe0b4c5cb8169061a0c24394871509e6185205dc27906fe0ee205ac00d0e36017c00b839d058618b428f86d90d721adc49d80b5049e19bc0ef8cc2815700340e98681065a08a44ab8a6100be005c36687051a0236b446688d711a2286446c885b107a23cc1ce84fd193e1c7c4c182570a42385c02a8d550bea18343e485950c2a069c3f8409d80be005c5688041037e2a94006871b03a6270c73f89ed0eda08cc5998983109a0a24428885910ae2bbc4058ae71c7e1a5403d8ab10b06397408d8413082901ee3c981c719da063a033c19b067501063db800d801a01ea01bc5df08e2234c3cb400d801a000465080370cfa0274020877703a61b4c03383f305c5019e0e9800d00ce010404e8655006e19f409d8549027202ac23985690c7200043698397076e0e9c18c8cfb04520a0c02d8651047a07845c288cd11ae235402a8325115e1f8444584bd192e) (ReplayFast.packedGroup 6 0x26ec2fa81cb0aca115c15a83cf0f2202fa010c05f002e00343c48e8d1442074c36486d10d7e255c53082790952163402d80210246148440488870e6e2f342fd8c970d2206a443a849e80cf00b403387b10c65019e02f80171386019c1d3876c80cf260c4e1877703a6017c00b87b10126150456e890d168a1afc273813914f211cc068402d80be005c0068009005a00ec01ec39f1a0900ee4dd8ad114321bb4218857f0aca117c37882e109e21e7a016ce9d0c060024072802d04f20dfc01d8001042e1d3c1bf81d301ca2fd44288aef007a215c573885910160c041168dfb04f20d9c5328a7b06f6010c2e68ab31126160c72e8d4b113500ee301836d077100b602f8017005a01b44f6800d00be005c301836d1d3a26ec0e989c312ae2b443bf8345001e179c198806908ae112c21a8a790a86100c1e389d5156100b602f801700da2b4400789ad001a007402f80170c060db474e89bb03a6270c56883450f3e073c2e384f1061e0af43b786bd04320a4414d84ff0512063c42c885714f205d4686400983a6017c00b8a2d00ce00242ee83e5005a1db407882b9076a148c31c867910a2216442b86bf0d861b446fd88ab15ce00ec2e88319073e01ae33e805f002e15a431c81d3045a00345668ab114420f2429886350cee1ccc6b483410e0614fc1b9402d945a00241f285dd00ce1e0c0e9805f002e1d54100802d08c21e5c1718ab1120e29e40358397143101ae577801d00be005c6cd868f06b500b6006820101ca1d544ab8a6100be005c0818a2d00120f942ee878900ce074c35f86c90d861b447468a21072e025450c87690076201c40d8835005a21b443088dd10aa2e1c26d80410136007c12881391aaa352c438402d801a1d5410083e514c2017c00b8103072e286401d88a30ba22ac42ee80e51036361c4668365084e28843c1863d07820a8c0b082ef005a1f4410c852d11820744399860707921c0c0d6403b86ca109c3b48783001a2bbc434885509b609440d94009945a019c3c181d300be005c0068e9d01ca180c059822d076a0f746fd835f10a2216442b885b15de21a446c8d2f10161f7c4558ae7001201ac506800f042e07043258d3f08f211f43a3863700fa00ec03b8d890e9e01c4566407786be0f7407285cd0aa2134c6848843125a0c1426e403b83a611f423c80e50f06017c00b800d0396159417c81b3085610342c1855101ae062421d892d007604f2035c05f002e180c1af81d306ce2b444ad868100fe36e2004c00d00be005c30180b306be1e0c0e98d2f11b221a46fd83dd06da039413c86bf00d62834007879f0c8e085c2e385e701de362403b80090e9e2b3436586c100e31e0c02f8017001a255c53c8ab114321654099858f08be105c1c883c10d5213f4496400980be005c00681cb03e21594102818b0b1e00b403882b3056e0bdc004824a80ef02cc1af87831a5e21a457783dd001a152c5dc848910aa18f4128852480d7017c00b860306ce2b4404e8db880cf074c03385dd00d61db40788af90a46214436486c30da221a42ad863300fa27b2035c05f002e0e9c67d40678f06074c02f80171d3a039430180b307ba0d7c6a1885110b2215c57788691a5e22ac573806b001e150403d85c71b12019c2a5863d17720c0c105809d00ee097c11a847d065102760e986cb0d8201f2033c06713d901f61af83dd0f060034213854b0c7a0c0c053407b801e1504006805f002e28341ee8d4310ae2b9c059835f0f06074c4288d2f10d22bbc3cf807b0d7e109c2a5863d10a62ee403b8303041618a412f882d046a11f441f864f0c6e0aba03dc74f13d901de21381d317c201ea035c9c5075e2b4202ac17b0796388422a876e808314c439987370e063274344401d803a08ba01bcced0cd9007603584eb003a102c02a837d1d150076035839d00d613ac0208e970f622b344ab876117121db409d81d3063201dc428885715de1f745738037095201f431a867704b215ac00e864c806f074c020800d00d613ac74b84830ec21db410187b1063201dc428886915de0d7456682c50eee0fc40598a6117120a0c53c8037013a171c2f28c4719461b0c0528a2d084e054c26d8855014f082c0d940a583ba250c3ea409d83a601dc4288b2310d22bbc1ae877707e202cc006860b0bea17fc29b8091145a109c0a984db10aa1ebc10586b3036500de36880368123112c0ee407787e22bfa035c09d00d602a4747406b80d60634006809d01221d843b6806b00ee28b474b83f1008219e40e9822d01c60de442b8ae70fba21643ef885111b215a4059843f0886288429880a50b8e17940318bf70e6619c434487030c6a196c32e864d092e095c23684c901362192052c531045a02cc21f827907ce25ec31a86771a02193435f846d0e66157c381814b052e196a048c09106ad02761ab800d013a102c22683b700d602441cf8acd1442117c218845d0a6e0824306409d83a6010411682831d2e1ddc221800d07e201ac31c85690cf219f4071805b06f2214442c885710d21f7c3ee8ae70f4e0a2c17e809106fe01dc516809b0bbe173c04e86350a1e094c72186c3125a134c65484dc813b173c2ef81d3045a1e3c3258d3f0c6e20cc130409b9b0e13dc0ea80a480ef26ec218839f00ee2b32048c36d008209e4374407f83a608b468e83dd0f0602cc0068427170e)) (q (ReplayFast.packedGroup 6 0x34004805f002e080c00d8e87004326ec28981bf02de1dfa00dc00d001213d40088b8900be005c1ce8a190eda04ec0e980f117ea214442c885715ba23644558ae7121a006c3bb82bb0bba0ae45a28a2103a21afc020401b83a60044006800909ea1db402f801700060e7450c80f117ea215c5738b8904f226ec568800f0ac6085c1c98d1d003613c415e80548037017c00b800f10ae2b9c4288aef001a13d45c48279073a28644dd876d0406074c3cf86bf0efe194469f85b5038a0b0459a82c30c16170c18540038012017c00b8c7f001a017c00b801b089a002427a8a2d00222e243b6835f0f06298410181d3084e008456883df0ade054c001885110ae2b741518aef10d22b9c4868b87108a1ec45668a2108be00943cb86bf118a04b417985b500b900960e98a2d001213d43b6802115a20f7c0088b890ade2b7448687b1159a215c573884510a22bbc5c38869084e006c1af878314c2017c00b85c70b960df401d82148043003402f801700361134516801104f2002410181d3001e144c0df877f0dce0714558853d0c4e008459a82c30c16170c2d1819f0342163c04f80fb05d6387422f40218d56272425180368037002427a8a2d00221db402f801703a60ed4428885715de21a45738c7f0022003400484f50eda0d7c53081d300be109c00d838f15a20274007856280230044004401b83a603c42f185dd10a2148c43486c30da201f2004c05f002e0034004844d004200b41cf801b0f62020200dc01d00be00840168017001a00241cf83af0eaa00cc02185c7005200040e987b10ad219e418980250035010e1db844d0086115422580850e820c540d283c700620bb2021c3b700720b1a019c01d00be005c004802d075e0e7c3aa8029000200840e98a2d10761ec433c831306320094021827b155d00b6010805f002e00241db800d005a286401984310f6207745664039889a041c2c74033805a28644f689830042074c516803300721db40758af90a4637ec428885910ae1afc36486c30da222ac5738d8900d500ce0168a1913da260c010805f002e00241db800d089a074c2e380390eda37ec53c87b1159a2884298845f0c1a082422e402d86fe017c00b8009076e0034226802d04f200cc1dc870d007a165c2f48ca3057a1a942d087a502e608ec0ca82ec807b06940cf808902da05c435288ca8067260c02f801700120edc0068a2d084e0d94033803d00c61bac01985310c1a149c17a403380ce003401e86eb00c600b4010801d00be005c00483b7027207a4290803280cf3a64010403d945a00b402f8017001a074c510803d0a62010439b88e30d12219c6cd403d80be005c00483b7001a1134510845f005a09e41bf8021027200cc29087330e6e00f434885970bd2151201ec01d03d2183401e89728067260c53c805b03a611cc141827912ae298401984bd0bb2223444387e1043d00f602f8017001a2884306816b0b4e110201dc795118900b60108789003a017c00b8009076e003422689c3068a0b9c1d3802d145a112c21a80bd010a00ec01e859700c61be415e86a30b42232a01ec0850e820c541e386a2807702141798083057a0c542cb8128805b260c4e1805f002e00241db800d074e1db4075802103a60f7c57c827b10a2215c5588aef10d22b9c26d863d0f62093c1518541005a1bac02685310a4d00b602f8017001a11341a283a70eda074c27382ef05e629e402682190536022c67485168043017c00b80091d3a008401e800d00be005c30180eb01660edc0e98a6113da2b4401d8279045a37ec00781bf145a0a1410b86bf0efe0d7c01683751562214442c88570a7a160c45788ab15ce2dac19e894b1a020922010ce9d00be005c30180eb00120edc0e9837f00420ebc72f8dfb17ea0c0442888af0e9e29ec1bd81fb0086171c305832715650086006801d00be005c301835d06fe0db474e8009076e11340e98ad1001e144c0df865f0efe1a1c20b816f19a228b42208783012e0c7c18d83b9004200b455888390a7a1122016c59507ed008629d81e88013017c00b81d3005a008400480010eaa0ebc014839f13520ae450b4009804200b42ee805f002e003400489bb03a6260c4f68a1901ca10c401c876d17120ae41f88acd06f20eac0ee8859056a072c3ef82be8073017c1cb8016804300b42ee801d00be074c1bf806704f20084000875500520aec15c83010ad20c4c00dc01b0e310086033827906fe0ee44c180e5005a0034010835b00c61bac01c8531026a030455885d10236228c45688af0fc223ec09f85ff0396183201cc021001a00b4033898306b61bac031801d01ca255c53082790bba1e240e9803302720a0c53c810b0a4212b409181e9101226aa010c009005a019c4c1802100be005c00689bb03a60d6c51080390a620104399873711b619c434488cf0c6a192c10c82ef056a0af4252403980be005c0068a21130603944ab8a6100ce09e401685dd0f1200240e9803302720a0c53c810b0a4212b423981230e6e05ac2ae885f10121a441d588a91a9611a42fd841715ce1fe432482551d59008607287690bba1ddc3c4805f002e00340e986bf1d1a28840108a790a62010439988e311b62374381881f15c624642e88ab10b2a01a403681dd01e6105c01c406d944226ec2b2845706420ad462986fd194501a602f8017001a) (ReplayFast.packedGroup 6 0x45668531004628b400b8ab1018236242fe85c70c1a17fc6f38b95093a046408a887d1022059429e88bd0cca223a00bc53100d6149c38880171945008e21883f90305007e3d980670c56025c74c400785ee00c40b68108800710c41fc85588003006400d8ad10eda00940038001145a1ec44e180031432109c1ef835d0eee0024552862b14c2255c04a8acd00ba011c2ee80f11b0a152c291885110ae2b7412a8251003e21a43ee863d07821ac40af816100aa025c0d98cab14f211bc03c80530456008a02ac22507c61b5c16685bb01d1011e566807b00ba18ac04a8055008e165c02f8ca2808f18ac04a8acd00ba01ec01789c30eee28643b48047094619a43818697194614b403f896b144217fc07e822280ab0254566853106fa01ac2cb8ca28007286421383df06ba1ddc3b48009154a29844c1884d1a8632c4429885110b2045c0898aef10d2202c44588ab10aa136c1e0824f003e00142c68bcd0bfa000c24f87f910fa352c6b040038b1a000c283887a80031ec400389c30eda0024552862b14320254566805d00f600bc2b283b9000229e4020822310b222ac0348ca30a5a01fc22880550bba03c447a8ab10b3224e202ac07b000201a4651809507f2165c02a406980ba017e34b82ff0e71015604a805d00f600bc2b28047094619a434b8ca30a5a20c403f896b02a211440e1819e808f15942cc8088808328842a680908003017403d802f012a14c403a83eb03de01ac228844b0386328c00082db07a5001e3b680470f622864516842707be270c0048aa50c560254566805d000e02c453c80410bba03c46c2854b14aa2164127810f115623d43368ab10b3217cc05b4041812a18ac1018a19145a109c2da8009154a1da42f4808f156214f402a8223044a21440a98c8f15de06ac15482ab170e0104090811f102901562f4805d14420084226845f005e01b2003ca19084e270c3158009154a298404a8983109a350c4298cb110a22164558810f022e044c577880b1116001c2f9857b09b629e409c849711de007c5e68003097602bc43d40478f621db450c877700122a943158095159a01740a183b9016229e402385dd01e2361442c8add1156243447a8b4515621afc2cc85f3005e05241a7809e808f080c02e85e907f205c40cf81510c6214dc185402595a21ec4315802500d20254566835300fe328c03d8100804b1db456880950c562b3402f804707de00245528a19004a28b421380550b8e17a403185bf01e20eb43a18a55130617b40878575061d01b61dd844080ab18ac0128a2d0eda2b4404a8acd00be011c1f7806d04f20eb450c842714f200245528a6112ae02544c1813903d229ac4298cb10a42214442c8ab1021e2bbc434888b0be615ec31e82fb092e0a9412f847500a212d2012c009154a28643b68ad1012a2b3402f804707de01a41d6898314d621644558139109a1c0402a85c700c616fc187855d0e8611b429b85ed004a027c2ba812f00e101565668701012a2b443b6805f008e0eb4036800903d214dc1a9844b013e0b4c2d1805480bf2b341a9809500d228640048aa5012e14c403a808707de018c03d898312d604d42ff81ed156100ee010803a800f019c00340558b8a33440bb83110325011e1a2807d00d2002403f80210086011c02a870105ca123c4dd82c8800711d4001400780be001c04040978a6228840108736812b0064082403b80760b9417b401d803a0162044c05d0c62182c29b822681070fe40bc400184ce0002040c26d000101fe07b800080fb0904000407b8d0a000203bc335000101d6286800080e32da4000406d91760002035c661000101a6346800080cf1a2c000405f8f02000202ec147000101563d68000809b1c4c00040438c2e0002002c0051471010600288208077107c000403784720002019c243000100b634e80008053122c0004027891a0002012c6530001008613e8000803b1a7c000401b8ebe000200cc7570001005e242800080231a84000400d8ea20002004c75d0001001632080008007014c25c4001800a00040048e968003000414c8002800b1d643c4807500030024002800113fe1edc001400580061524004800504f2017c00b800d03a62b4453080110276162c00c85d501ca1edc56686ff004e1d6c3b286770eda2e246fd838d060234541b0847d11b62024197810f003628b41da83dd100621646d387df1b0e155200dc43104e9006600180110b1604ec006854900be005c0048ad114c200140e987b7159a1bfc013875b189a18d43b286770c062e243568d15109a37ec1c6847914f20064516878306be0dd4428885711ee2b9c29f80db1a01006650686ed017a093421880e102da05a404686f11196163c04281f90186328a008c00915a2000c2a4800500be005c00681d3130608043b680110f6e0e745668a190dfe0e1c0134011801a08043b680b30006152400480051712260c02f801715a228344ab8a6103a607d43db839d159a02e450c8a210dfe009c22f85c70c6a19dc20b8c670aa6217c1b088cf0c4a153c3d0801880131ecc001c01d00062a944f78003003a2a943d883bc8007000c27580088007003402f80170012080c001801b00422b440088279073a286427a876d03a600945668a2103ba02440a18417010a14dc7538a4b03fe1f5402681551946165c2fa40258006))) (q (q (ReplayFast.packedGroup 5 0x2144089805700a22bbc06f81d70f9a0e041108cc0800f001c002805906a601f402c801d0075001e0008353000a1134010804300fa0bdc01382ef010a139403782a0800b00640068ad1000e00243d8800100222b34002800b094d00160088b35000a0df4298802d189e068c2df8c62800f006c003400b805a14c42ca893908a21cdc005813500f5001e3d88777001200440028983159a1db4552802b000e14c41f8801310b22b74455890d0ba22d1455886bf0b2a24e42288074802f26b41404011801a0412002c00d003604140028ad10eda000459a8011002e1ec4566837d007e14c40168bf70646114449c84a7099e012c1ce8001044a286412c844f0445005e4e180871d31001600d810515a23a64008876d1306001411283ef01660edc0048531154a21345d9885110b2215c45587dd035e008c516835f0efa00a42e380631b12005c03a4029800222bc4ab85f50c1a15f42ca85ff0bfa2ac46f38b950a7a045447b88bd10e6195c32c8cbe802f2ac40d88450800b3a644d689c3076e002429884e7001601ec30685f3000a0c5a001c4310005004674c8007805a025a002c083000a00dc01984de800b00040b8808309c600441fc80050132137c19f8065054209dc3948246800b05c4271801107f2098c04683510c3e1ca41e84001801a006c00c862b020a1db45688005000e005c22183ef000226b41128a7900122a94530895706fe260c426858d00b6343c5d9885110b2215c434880b11561f7442485f7028217f40878777002a00940178287082e10c40148a2d0dae0d7c462401587de2ecc42c88ab0bba00542e88da707ae2014093402f800226b44ab8025181d00a616a82d90606028c4504025864a2572003c62b002e00044d6800514f2260c02d8009154a16343b6884d08860414568837f0eee001c20b843108ba28b4050835f07be350c604885110b221a440588ab077e0f042fb81410bfa031c00f85dd0c4617440a68611055a32f200fc80f03c9001e00089ad000a29e44c1805b00122a942c6876d109a0414568800707e2177407c87b110122b345e6814100ba0084510802f0e62072c08780410e6e01fc34b8a2d0a6e328c1ca8421013e199c29e85a30af62ac2003cad1020a1ec41638a211599000e1db844d00061bc403b8ca30b2e022c0d08039000e00f2002c62b000a005e1ce8000800b2b443d9876d000226b44c184a900122a9400f822507de2ecc42c88ab002e1744558800509421654098857704e209bc4658045005201843c640178eda0fbc4c18009154a00044d682251766216445588510f621ecc3b6862b076e22bc004884d130612a40598aa514c2) (ReplayFast.packedGroup 4 0xc07183f100122a9409c80f9101217dc0a08011044a004c00a8859115617f2008c00100b6038c07c8809028a072c00881410bee236c1f885dd1b4e0dfc059820d003a28b430884210e12095c75b401d8002161c24c83f101c6016c059802114420834516835f15f230244288859039a075446c888b0dca12ec29084e90e660e843818206800700045668983000a29e44d6805b0eda35b44ab809508860024552884d0272000c1f7822517d22ecc42c885710161f742fb8025051d000e5668095004228842268017000610dc21c845d0a6e02142cd82f30d761b3a003c00700170064568400787721ec400082790eee1db450c835d1306001453c8a610a82001c04980e310a2216456e8aef101622ac4868009154a04e40688b450bfa11a4008846d08ea11bc02181d70d8e10b4448400784f215041a987770eda28641ae89830166001453c8a6112ae0254221800707de0024552884d027229ac428885910ae2bbc43488ab109217f400e8a2d084e2e1c0058d5107820bec0898165003e1f2c40c8073015a08c41eb82d8803b0004535885910162144577835d08860b4c20b844b0c3632c448a80a11c56045c12e401794420b1a008c1d51ab1001e0268537003a0eb4173844d08ba001a005c0010eda27b41ae898314c2255c00b876b1812)) (q (ReplayFast.packedGroup 3 0x1c566800f15a20fc450c835d0406001453c8a6112ae0eb40108a2113863a8c0048a2d03ba02444dd8417086610d429b8c670b36217c2528ad7057a0dc410c82ee801300041f8877706ba366c213885f15ae21ac02483590df618f41e080ed01ba22fc10e830702ba05840d687870932181a003c01915a21ec400381d9000200645688a19000a35b444a8223064621445778c67082e0b4c6cd8a2c800f0004566801915a228641ae8203075a0084510844d002e270c0a1841718ce217c56b886b06e2086417b82ef010a0a8c048829e8007002c3d880011306001453c8007135a016c3b68d6d06fe29844ab8095159a) (q (ReplayFast.packedGroup 2 0x600080950eda000c0038a1906ba080c09d80b3000a29e4530895708862b340078ad10eee0fc400483ad13863a8c12c8895044608946d2832b064a214442c8add006a012c0298aef0fbe2434558804f18ce1664087842f02ae1f4c0f387d701aa20042d48125018e03240c488f70b9e18ec44140098002) (ReplayFast.packedGroup 0 0x8bc00d800d00060e7400080191d0d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h92 h122
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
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
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z802,Z4034,Z802,Z802⟩,Z1535,(R u63 Z2388 63)⟩,⟨⟨Z284,Z3647,Z284,Z284⟩,⟨Z977,Z4116,Z977,Z977⟩,Z1735,Z2660⟩,⟨⟨Z483,Z3861,Z483,Z483⟩,(R u7 Z1139 7),(R u101 Z1935 101),Z2805⟩,⟨⟨Z657,Z3956,Z657,Z657⟩,Z1358,Z2225,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z869,Z4056,Z869,Z869⟩,(R u63 Z1563 63),Z2465⟩,⟨⟨Z334,Z3706,Z334,Z334⟩,⟨Z1019,Z4135,Z1019,Z1019⟩,Z1799,Z2689⟩,⟨⟨Z512,Z3895,Z512,Z512⟩,Z1177,Z2011,Z2886⟩,⟨⟨Z702,(R Z3977 u60 60),Z702,Z702⟩,(R u92 Z1428 92),Z2261,(R u64 (R u63 Z3213 63) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3521,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z4073,Z903,Z903⟩,(R Z1605 u127 127),Z2541⟩,⟨⟨(R u71 Z370 71),Z3754,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1064,Z4154,Z1064,Z1064⟩,Z1851,Z2754⟩,⟨⟨(R Z570 u28 28),Z3921,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1215,(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z745 71),Z3995,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1470,(R u101 Z2311 101),(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z180,Z3575,Z180,Z180⟩,⟨Z943,(R Z4097 u60 60),Z943,Z943⟩,(R u37 (R u1 Z1666 1) 37),Z2619⟩,⟨⟨Z450,Z3791,Z450,Z450⟩,Z1106,(R u101 Z1899 101),Z2783⟩,⟨⟨Z609,Z3940,Z609,Z609⟩,(R u57 Z1244 57),Z2170,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z777,Z4017,Z777,Z777⟩,Z1508,Z2351,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4039,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1539,Z2409⟩,⟨⟨Z290,Z3656,Z290,Z290⟩,⟨(R Z992 u28 28),Z4120,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1753,Z2674⟩,⟨⟨Z490,Z3874,Z490,Z490⟩,(R u7 Z1146 7),(R u101 Z1939 101),(R u63 Z2824 63)⟩,⟨⟨Z675,Z3962,Z675,Z675⟩,(R Z1364 u28 28),Z2234,Z3158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3477,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z877,Z4060,Z877,Z877⟩,(R u63 Z1568 63),(R Z2482 u128 128)⟩,⟨⟨(R u7 Z340 7),Z3712,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1028,Z4140,Z1028,Z1028⟩,Z1818,Z2697⟩,⟨⟨Z523,Z3900,Z523,Z523⟩,Z1193,Z2049,Z2895⟩,⟨⟨(R u7 Z710 7),Z3982,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u92 Z1432 92),Z2267,(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3531,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z912,Z4077,Z912,Z912⟩,(R u64 Z1615 64),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z402 1),Z3769,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1075 u69 69),(R Z4159 u60 60),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1866,Z2764⟩,⟨⟨(R u92 Z578 92),Z3925,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1221,Z2117,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z751 71),Z4000,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1494 u89 89),Z2330,Z3319⟩⟩,⟨⟨⟨Z186,Z3589,Z186,Z186⟩,⟨Z950,Z4103,Z950,Z950⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z455,Z3813,Z455,Z455⟩,Z1115,(R u37 Z1906 37),Z2790⟩,⟨⟨Z628,Z3944,Z628,Z628⟩,(R u57 Z1251 57),Z2194,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z787,Z4021,Z787,Z787⟩,Z1512,Z2359,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4043,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1546,(R Z2432 u127 127)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3663,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u92 Z998 92),Z4125,(R u92 Z998 92),(R u92 Z998 92)⟩,Z1761,Z2679⟩,⟨⟨Z494,Z3879,Z494,Z494⟩,(R u71 Z1163 71),(R u37 (R u7 Z1962 7) 37),Z2839⟩,⟨⟨Z682,Z3967,Z682,Z682⟩,(R u92 Z1373 92),Z2250,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z881,Z4065,Z881,Z881⟩,Z1580,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z362 71),Z3718,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1049 u5 5),(R Z4144 u60 60),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1834,(R u37 Z2710 37)⟩,⟨⟨Z535,Z3904,Z535,Z535⟩,Z1199,Z2054,(R Z2907 u128 128)⟩,⟨⟨(R u7 Z722 7),Z3987,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u92 Z1439 92),Z2273,(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨⟨Z156,Z3563,Z156,Z156⟩,⟨Z919,Z4088,Z919,Z919⟩,(R Z1627 u28 28),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z424 65),Z3778,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1091,(R Z4165 u60 60),Z1091,Z1091⟩,Z1870,Z2770⟩,⟨⟨(R u92 Z588 92),Z3930,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1225,Z2128,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z764,Z4008,Z764,Z764⟩,(R (R Z1498 u89 89) u125 125),Z2340,Z3324⟩⟩,⟨⟨⟨Z247,Z3615,Z247,Z247⟩,⟨Z961,Z4107,Z961,Z961⟩,Z1724,Z2647⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,Z1125,(R u37 Z1911 37),Z2794⟩,⟨⟨Z635,Z3948,Z635,Z635⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2217 u105 105) u123 123),(R u122 (R u92 Z3093 92) 122)⟩,⟨⟨Z794,Z4025,Z794,Z794⟩,Z1519,Z2369,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3449,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z4047 u60 60),Z864,Z864⟩,Z1554,Z2439⟩,⟨⟨(R u71 Z327 71),Z3670,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u92 Z1010 92),Z4129,(R u92 Z1010 92),(R u92 Z1010 92)⟩,Z1773,Z2683⟩,⟨⟨Z500,Z3883,Z500,Z500⟩,(R u71 Z1171 71),(R u101 (R u71 Z1988 71) 101),(R Z2858 u127 127)⟩,⟨⟨Z696,Z3973,Z696,Z696⟩,(R u92 Z1423 92),Z2256,(R u122 Z3201 122)⟩⟩,⟨⟨⟨Z88,Z3512,Z88,Z88⟩,⟨Z894,Z4069,Z894,Z894⟩,Z1585,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z366 71),Z3724,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1054,Z4149,Z1054,Z1054⟩,Z1842,(R u101 Z2736 101)⟩,⟨⟨Z544,Z3909,Z544,Z544⟩,Z1209,Z2059,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z736 71),Z3991,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u92 Z1444 92),(R u37 Z2285 37),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨⟨Z160,Z3569,Z160,Z160⟩,⟨Z926,Z4092,Z926,Z926⟩,(R u92 Z1643 92),Z2610⟩,⟨⟨Z443,Z3784,Z443,Z443⟩,Z1102,(R u101 Z1892 101),Z2776⟩,⟨⟨Z599,(R Z3934 u60 60),Z599,Z599⟩,Z1229,(R Z2141 u58 58),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z771,Z4012,Z771,Z771⟩,Z1504,Z2346,Z3333⟩⟩,⟨⟨⟨Z265,Z3635,Z265,Z265⟩,⟨Z970,(R Z4111 u60 60),Z970,Z970⟩,Z1729,Z2653⟩,⟨⟨Z473,Z3835,Z473,Z473⟩,Z1129,Z1931,Z2800⟩,⟨⟨Z644,Z3952,Z644,Z644⟩,(R (R Z1314 u28 28) u58 58),(R Z2221 u123 123),(R u57 Z3110 57)⟩,⟨⟨Z798,Z4029,Z798,Z798⟩,Z1529,Z2376,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z803,Z4035,Z803,Z803⟩,Z1536,(R u63 Z2394 63)⟩,⟨⟨Z285,Z3651,Z285,Z285⟩,⟨Z980,Z4117,Z980,Z980⟩,Z1749,Z2663⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,(R u7 Z1141 7),(R u101 Z1936 101),Z2806⟩,⟨⟨Z661,(R Z3957 u60 60),Z661,Z661⟩,Z1361,Z2227,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨Z61,Z3463,Z61,Z61⟩,⟨Z873,Z4057,Z873,Z873⟩,Z1564,Z2472⟩,⟨⟨(R u7 Z336 7),Z3707,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1023,Z4136,Z1023,Z1023⟩,Z1813,Z2690⟩,⟨⟨Z514,Z3896,Z514,Z514⟩,Z1182,Z2030,Z2888⟩,⟨⟨Z703,Z3978,Z703,Z703⟩,(R u92 Z1429 92),Z2262,(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3524,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z906,Z4074,Z906,Z906⟩,Z1606,Z2544⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,⟨Z1067,(R Z4155 u60 60),Z1067,Z1067⟩,Z1854,Z2758⟩,⟨⟨(R Z571 u28 28),Z3922,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1217,(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z746 71),(R Z3996 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1472,(R u101 Z2317 101),(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z182,Z3577,Z182,Z182⟩,⟨Z944,(R Z4098 u60 60),Z944,Z944⟩,(R u37 (R u1 Z1672 1) 37),Z2620⟩,⟨⟨Z452,Z3792,Z452,Z452⟩,Z1107,(R u101 Z1901 101),Z2784⟩,⟨⟨Z612,Z3941,Z612,Z612⟩,(R u57 Z1245 57),Z2183,(R u122 Z2998 122)⟩,⟨⟨Z780,Z4018,Z780,Z780⟩,Z1509,Z2353,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4040,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1540,Z2412⟩,⟨⟨Z293,Z3658,Z293,Z293⟩,⟨(R Z994 u28 28),Z4121,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1754,Z2676⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,(R u7 Z1149 7),(R u101 Z1940 101),Z2829⟩,⟨⟨Z678,Z3963,Z678,Z678⟩,(R Z1365 u28 28),Z2236,(R u64 Z3161 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3483,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z878,Z4061,Z878,Z878⟩,(R u63 Z1569 63),Z2483⟩,⟨⟨(R u7 Z341 7),Z3713,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1032,Z4141,Z1032,Z1032⟩,Z1822,Z2699⟩,⟨⟨Z526,Z3901,Z526,Z526⟩,Z1194,Z2050,Z2897⟩,⟨⟨(R u7 Z713 7),Z3983,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u92 Z1433 92),Z2268,(R u63 Z3225 63)⟩⟩,⟨⟨⟨Z141,Z3534,Z141,Z141⟩,⟨Z914,Z4080,Z914,Z914⟩,(R u64 Z1616 64),(R Z2563 u58 58)⟩,⟨⟨Z410,Z3771,Z410,Z410⟩,⟨Z1076,Z4160,Z1076,Z1076⟩,Z1867,Z2765⟩,⟨⟨Z583,Z3926,Z583,Z583⟩,Z1222,Z2118,(R u57 Z2928 57)⟩,⟨⟨Z758,Z4002,Z758,Z758⟩,(R (R Z1495 u89 89) u125 125),Z2335,Z3321⟩⟩,⟨⟨⟨Z187,Z3591,Z187,Z187⟩,⟨Z952,Z4104,Z952,Z952⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z456,Z3816,Z456,Z456⟩,Z1121,(R u37 Z1907 37),Z2791⟩,⟨⟨Z629,Z3945,Z629,Z629⟩,(R u57 Z1253 57),Z2195,(R u57 Z3013 57)⟩,⟨⟨Z788,Z4022,Z788,Z788⟩,Z1513,Z2365,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4044,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1547,(R Z2433 u127 127)⟩,⟨⟨(R u71 Z319 71),Z3665,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 Z1001 92),(R Z4126 u60 60),(R u92 Z1001 92),(R u92 Z1001 92)⟩,Z1762,Z2680⟩,⟨⟨Z496,Z3880,Z496,Z496⟩,(R u71 Z1165 71),(R u37 (R u7 Z1971 7) 37),(R Z2853 u127 127)⟩,⟨⟨Z683,Z3968,Z683,Z683⟩,(R u92 Z1375 92),Z2251,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,Z4066,Z882,Z882⟩,Z1581,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z363 71),Z3719,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1050,Z4145,Z1050,Z1050⟩,Z1839,(R u37 Z2716 37)⟩,⟨⟨Z538,Z3905,Z538,Z538⟩,Z1200,Z2055,(R Z2909 u128 128)⟩,⟨⟨(R u7 Z723 7),Z3988,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u92 Z1440 92),Z2275,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨Z157,Z3564,Z157,Z157⟩,⟨Z921,Z4089,Z921,Z921⟩,(R u92 Z1633 92),(R Z2590 u113 113)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3780,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1097,(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨(R u92 Z589 92),Z3931,(R u92 Z589 92),(R u92 Z589 92)⟩,Z1226,Z2132,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z765,Z4009,Z765,Z765⟩,(R (R Z1499 u89 89) u125 125),Z2341,Z3325⟩⟩,⟨⟨⟨Z259,Z3616,Z259,Z259⟩,⟨Z964,Z4108,Z964,Z964⟩,Z1726,Z2648⟩,⟨⟨Z460,Z3828,Z460,Z460⟩,Z1126,(R u37 Z1913 37),Z2795⟩,⟨⟨Z637,Z3949,Z637,Z637⟩,(R (R Z1311 u28 28) u58 58),(R Z2218 u105 105),(R u122 (R u92 Z3094 92) 122)⟩,⟨⟨Z795,Z4026,Z795,Z795⟩,Z1520,Z2370,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3451,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z865,Z4048,Z865,Z865⟩,(R u63 Z1557 63),Z2450⟩,⟨⟨(R u71 Z328 71),Z3679,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1011 92),Z4132,(R u92 Z1011 92),(R u92 Z1011 92)⟩,Z1787,Z2684⟩,⟨⟨Z503,Z3886,Z503,Z503⟩,(R u71 Z1172 71),(R u101 (R u71 Z1997 71) 101),Z2859⟩,⟨⟨Z699,Z3974,Z699,Z699⟩,(R u92 Z1425 92),Z2257,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3514,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z4070,Z895,Z895⟩,Z1590,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z367 71),Z3733,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1056,(R Z4150 u60 60),Z1056,Z1056⟩,Z1843,(R u101 Z2742 101)⟩,⟨⟨Z546,Z3910,Z546,Z546⟩,Z1210,Z2060,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z739 71),Z3992,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u92 Z1446 92),(R u37 Z2291 37),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨Z161,Z3570,Z161,Z161⟩,⟨Z932,Z4094,Z932,Z932⟩,(R u92 Z1644 92),Z2615⟩,⟨⟨Z444,Z3786,Z444,Z444⟩,Z1103,(R u101 Z1895 101),Z2777⟩,⟨⟨Z600,Z3935,Z600,Z600⟩,Z1233,(R Z2142 u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z772,Z4013,Z772,Z772⟩,Z1505,Z2347,Z3334⟩⟩,⟨⟨⟨Z267,Z3642,Z267,Z267⟩,⟨Z973,Z4112,Z973,Z973⟩,Z1731,Z2654⟩,⟨⟨Z477,Z3840,Z477,Z477⟩,(R u7 Z1132 7),(R u101 Z1932 101),Z2801⟩,⟨⟨(R Z647 u69 69),Z3953,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u122 (R u92 Z1327 92) 122),(R (R Z2222 u105 105) u123 123),(R u57 Z3111 57)⟩,⟨⟨Z799,Z4030,Z799,Z799⟩,Z1530,Z2377,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,Z4037,Z804,Z804⟩,Z1537,(R u63 Z2401 63)⟩,⟨⟨Z287,Z3652,Z287,Z287⟩,⟨Z989,Z4118,Z989,Z989⟩,Z1750,Z2666⟩,⟨⟨Z487,Z3868,Z487,Z487⟩,(R u7 Z1143 7),(R u101 Z1937 101),(R u63 Z2811 63)⟩,⟨⟨Z667,Z3958,Z667,Z667⟩,(R Z1362 u28 28),Z2230,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z875,Z4058,Z875,Z875⟩,Z1565,Z2474⟩,⟨⟨(R u7 Z337 7),Z3708,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1025,(R Z4137 u60 60),Z1025,Z1025⟩,Z1814,Z2691⟩,⟨⟨Z515,Z3898,Z515,Z515⟩,Z1183,Z2035,Z2889⟩,⟨⟨Z704,Z3980,Z704,Z704⟩,(R u92 Z1430 92),Z2263,(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3525,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z4075,Z907,Z907⟩,Z1608,Z2548⟩,⟨⟨(R u1 Z389 1),Z3763,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1070 u69 69),Z4156,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1864,Z2760⟩,⟨⟨(R Z572 u28 28),Z3923,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1219,(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z748 71),Z3997,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1473,(R (R Z2325 u105 105) u125 125),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨⟨Z183,Z3578,Z183,Z183⟩,⟨Z947,Z4099,Z947,Z947⟩,(R u37 (R u1 Z1677 1) 37),Z2626⟩,⟨⟨Z453,Z3794,Z453,Z453⟩,Z1109,(R u101 (R Z1904 u69 69) 101),Z2786⟩,⟨⟨(R Z621 u5 5),Z3942,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1248 57),Z2191,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z782,Z4019,Z782,Z782⟩,Z1510,Z2356,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z4041,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1541,Z2415⟩,⟨⟨(R Z295 u69 69),Z3660,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z995 u28 28),Z4123,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1758,Z2677⟩,⟨⟨Z492,Z3876,Z492,Z492⟩,(R u71 Z1158 71),(R u101 Z1941 101),Z2833⟩,⟨⟨Z679,Z3964,Z679,Z679⟩,(R Z1366 u28 28),Z2238,Z3167⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z879,(R Z4062 u60 60),Z879,Z879⟩,(R u63 Z1571 63),(R Z2484 u128 128)⟩,⟨⟨(R u7 Z342 7),Z3715,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1034,Z4142,Z1034,Z1034⟩,Z1825,Z2700⟩,⟨⟨Z529,Z3902,Z529,Z529⟩,Z1195,Z2051,Z2901⟩,⟨⟨(R u7 Z714 7),Z3984,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u92 Z1437 92),Z2269,(R u63 Z3226 63)⟩⟩,⟨⟨⟨Z153,Z3545,Z153,Z153⟩,⟨Z916,Z4085,Z916,Z916⟩,(R u64 Z1621 64),(R Z2565 u58 58)⟩,⟨⟨(R u65 Z415 65),Z3775,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1080,(R Z4162 u60 60),Z1080,Z1080⟩,Z1868,Z2766⟩,⟨⟨(R u92 Z584 92),Z3927,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1223,Z2119,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z759,Z4005,Z759,Z759⟩,(R (R Z1496 u89 89) u125 125),Z2336,Z3322⟩⟩,⟨⟨⟨Z188,Z3593,Z188,Z188⟩,⟨Z956,Z4105,Z956,Z956⟩,Z1712,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z457,Z3820,Z457,Z457⟩,Z1123,(R u37 Z1908 37),Z2792⟩,⟨⟨Z631,Z3946,Z631,Z631⟩,Z1288,Z2201,(R u57 Z3014 57)⟩,⟨⟨Z790,Z4023,Z790,Z790⟩,Z1517,Z2366,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),Z4045,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1551,(R Z2434 u127 127)⟩,⟨⟨(R u71 Z320 71),Z3666,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1004 92),(R Z4127 u60 60),(R u92 Z1004 92),(R u92 Z1004 92)⟩,Z1763,Z2681⟩,⟨⟨Z497,Z3881,Z497,Z497⟩,(R u71 Z1167 71),(R u37 (R u7 Z1973 7) 37),(R Z2856 u127 127)⟩,⟨⟨Z687,Z3970,Z687,Z687⟩,(R (R Z1393 u89 89) u123 123),Z2254,Z3178⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,Z4067,Z884,Z884⟩,Z1582,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z364 71),Z3721,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1051,Z4147,Z1051,Z1051⟩,Z1840,(R u37 Z2719 37)⟩,⟨⟨Z540,Z3906,Z540,Z540⟩,Z1205,Z2056,(R Z2910 u128 128)⟩,⟨⟨(R u7 Z725 7),Z3989,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u92 Z1441 92),Z2276,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨Z158,Z3566,Z158,Z158⟩,⟨Z922,Z4090,Z922,Z922⟩,(R u92 Z1637 92),Z2594⟩,⟨⟨Z440,Z3782,Z440,Z440⟩,Z1098,(R u101 Z1889 101),Z2772⟩,⟨⟨(R u92 Z592 92),Z3932,(R u92 Z592 92),(R u92 Z592 92)⟩,Z1227,(R Z2138 u58 58),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z769,Z4010,Z769,Z769⟩,Z1500,Z2342,Z3327⟩⟩,⟨⟨⟨Z261,Z3620,Z261,Z261⟩,⟨Z966,Z4109,Z966,Z966⟩,Z1727,Z2650⟩,⟨⟨Z467,Z3830,Z467,Z467⟩,Z1127,(R u37 Z1914 37),Z2798⟩,⟨⟨Z638,Z3950,Z638,Z638⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2219 u105 105) u123 123),(R u92 Z3098 92)⟩,⟨⟨Z796,Z4027,Z796,Z796⟩,Z1527,Z2371,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3456,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z866,Z4050,Z866,Z866⟩,(R u63 Z1560 63),Z2462⟩,⟨⟨(R u71 Z330 71),Z3689,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 Z1013 92),Z4133,(R u92 Z1013 92),(R u92 Z1013 92)⟩,Z1788,Z2685⟩,⟨⟨Z505,Z3888,Z505,Z505⟩,(R u71 Z1174 71),(R u101 (R u71 Z1999 71) 101),Z2863⟩,⟨⟨Z700,Z3975,Z700,Z700⟩,(R u92 Z1426 92),Z2258,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3515,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4071,Z897,Z897⟩,Z1591,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z368 71),Z3746,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1058,Z4151,Z1058,Z1058⟩,Z1844,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z567 u28 28),Z3916,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1212,(R u57 Z2067 57),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z740 71),Z3993,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1447,Z2299,(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z163,Z3572,Z163,Z163⟩,⟨Z935,Z4095,Z935,Z935⟩,(R u92 Z1649 92),Z2616⟩,⟨⟨Z446,Z3787,Z446,Z446⟩,Z1104,(R u101 Z1896 101),Z2780⟩,⟨⟨Z602,Z3936,Z602,Z602⟩,(R u57 Z1239 57),(R Z2143 u58 58),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z775,(R Z4014 u60 60),Z775,Z775⟩,Z1506,Z2348,Z3335⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3644,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z974,Z4114,Z974,Z974⟩,Z1732,Z2657⟩,⟨⟨Z478,Z3841,Z478,Z478⟩,(R u7 Z1135 7),(R u101 Z1933 101),Z2802⟩,⟨⟨(R Z651 u69 69),Z3954,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1328 92),Z2223,(R u57 Z3112 57)⟩,⟨⟨Z800,(R Z4031 u60 60),Z800,Z800⟩,Z1531,Z2380,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z805,Z4038,Z805,Z805⟩,Z1538,Z2404⟩,⟨⟨Z288,Z3653,Z288,Z288⟩,⟨(R Z991 u28 28),Z4119,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1751,(R Z2668 u60 60)⟩,⟨⟨Z489,Z3873,Z489,Z489⟩,(R u7 Z1145 7),(R u101 Z1938 101),(R u63 Z2817 63)⟩,⟨⟨Z673,Z3960,Z673,Z673⟩,(R Z1363 u28 28),Z2232,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3472,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z876,Z4059,Z876,Z876⟩,(R u63 Z1566 63),Z2476⟩,⟨⟨(R u7 Z339 7),Z3710,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1027,Z4138,Z1027,Z1027⟩,Z1817,Z2692⟩,⟨⟨Z519,Z3899,Z519,Z519⟩,Z1184,Z2048,Z2891⟩,⟨⟨Z705,Z3981,Z705,Z705⟩,(R u92 Z1431 92),Z2266,(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3530,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,(R Z4076 u60 60),Z911,Z911⟩,(R u64 Z1610 64),Z2553⟩,⟨⟨(R u1 Z398 1),Z3767,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1072 u69 69),Z4158,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1865,Z2762⟩,⟨⟨(R u92 Z575 92),Z3924,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1220,Z2086,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z749 71),Z3999,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1487,Z2329,Z3318⟩⟩,⟨⟨⟨Z185,Z3579,Z185,Z185⟩,⟨Z948,Z4100,Z948,Z948⟩,(R u37 (R u1 Z1678 1) 37),Z2639⟩,⟨⟨Z454,Z3811,Z454,Z454⟩,Z1112,Z1905,Z2788⟩,⟨⟨Z626,Z3943,Z626,Z626⟩,(R u57 Z1250 57),Z2193,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z783,Z4020,Z783,Z783⟩,Z1511,Z2358,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z833,Z4042,Z833,Z833⟩,Z1542,Z2421⟩,⟨⟨(R Z296 u69 69),Z3661,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z996 u28 28),Z4124,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1760,Z2678⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,(R u71 Z1161 71),Z1957,Z2836⟩,⟨⟨Z680,Z3965,Z680,Z680⟩,(R u92 Z1372 92),Z2241,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z880,Z4063,Z880,Z880⟩,(R u63 Z1572 63),(R Z2485 u128 128)⟩,⟨⟨(R u7 Z343 7),Z3716,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1046 u5 5),Z4143,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1832,(R u37 Z2703 37)⟩,⟨⟨Z532,Z3903,Z532,Z532⟩,Z1196,Z2053,(R Z2906 u128 128)⟩,⟨⟨(R u7 Z716 7),Z3986,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u92 Z1438 92),Z2272,(R u63 Z3237 63)⟩⟩,⟨⟨⟨Z155,Z3550,Z155,Z155⟩,⟨Z917,Z4086,Z917,Z917⟩,(R u64 Z1626 64),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z418 65),Z3776,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1086,Z4163,Z1086,Z1086⟩,Z1869,Z2769⟩,⟨⟨(R u92 Z586 92),Z3928,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1224,Z2126,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z761,Z4007,Z761,Z761⟩,(R Z1497 u125 125),Z2339,Z3323⟩⟩,⟨⟨⟨Z189,Z3613,Z189,Z189⟩,⟨Z958,Z4106,Z958,Z958⟩,Z1723,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z458,Z3823,Z458,Z458⟩,Z1124,(R u37 Z1910 37),Z2793⟩,⟨⟨Z632,Z3947,Z632,Z632⟩,(R Z1309 u28 28),Z2214,(R u57 Z3015 57)⟩,⟨⟨Z791,Z4024,Z791,Z791⟩,Z1518,Z2368,Z3382⟩⟩⟩,⟨⟨⟨⟨Z35,Z3447,Z35,Z35⟩,⟨(R (R Z859 u89 89) u113 113),Z4046,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1553,Z2435⟩,⟨⟨(R u71 Z321 71),Z3668,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1005 92),Z4128,(R u92 Z1005 92),(R u92 Z1005 92)⟩,Z1765,Z2682⟩,⟨⟨Z499,Z3882,Z499,Z499⟩,(R u71 Z1169 71),(R u37 (R u7 Z1974 7) 37),(R Z2857 u127 127)⟩,⟨⟨Z693,Z3971,Z693,Z693⟩,(R u92 Z1421 92),Z2255,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z87,Z3509,Z87,Z87⟩,⟨Z891,Z4068,Z891,Z891⟩,Z1584,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z365 71),Z3722,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1053,Z4148,Z1053,Z1053⟩,Z1841,(R u101 Z2729 101)⟩,⟨⟨Z541,Z3908,Z541,Z541⟩,Z1206,Z2057,(R Z2911 u128 128)⟩,⟨⟨Z728,Z3990,Z728,Z728⟩,(R u92 Z1443 92),(R u37 Z2278 37),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨⟨Z159,Z3568,Z159,Z159⟩,⟨Z924,Z4091,Z924,Z924⟩,(R u92 Z1638 92),Z2597⟩,⟨⟨Z441,Z3783,Z441,Z441⟩,Z1101,(R u101 Z1891 101),Z2773⟩,⟨⟨Z594,(R Z3933 u60 60),Z594,Z594⟩,Z1228,(R Z2140 u58 58),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z770,Z4011,Z770,Z770⟩,Z1501,Z2345,Z3328⟩⟩,⟨⟨⟨Z264,Z3632,Z264,Z264⟩,⟨Z969,Z4110,Z969,Z969⟩,Z1728,Z2651⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,Z1128,(R u37 Z1915 37),Z2799⟩,⟨⟨Z641,Z3951,Z641,Z641⟩,(R Z1313 u58 58),(R (R Z2220 u105 105) u123 123),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z797,Z4028,Z797,Z797⟩,Z1528,Z2375,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3458,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z868,Z4053,Z868,Z868⟩,(R u63 Z1562 63),Z2463⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3701,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u92 Z1014 92),Z4134,(R u92 Z1014 92),(R u92 Z1014 92)⟩,Z1791,Z2686⟩,⟨⟨Z509,Z3890,Z509,Z509⟩,(R u71 Z1175 71),(R u101 (R u71 Z2000 71) 101),Z2882⟩,⟨⟨Z701,Z3976,Z701,Z701⟩,(R u92 Z1427 92),Z2260,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z4072,Z902,Z902⟩,(R Z1604 u127 127),Z2511⟩,⟨⟨(R u71 Z369 71),Z3753,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1060,Z4153,Z1060,Z1060⟩,Z1850,Z2753⟩,⟨⟨(R Z569 u28 28),Z3919,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1213,(R u57 Z2070 57),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z742 71),Z3994,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1469,(R u101 Z2304 101),(R u64 Z3279 64)⟩⟩,⟨⟨⟨Z164,Z3574,Z164,Z164⟩,⟨Z940,Z4096,Z940,Z940⟩,(R Z1656 u128 128),Z2618⟩,⟨⟨Z447,Z3789,Z447,Z447⟩,Z1105,(R u101 Z1898 101),Z2781⟩,⟨⟨Z605,Z3939,Z605,Z605⟩,(R u57 Z1242 57),(R Z2165 u105 105),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z776,Z4015,Z776,Z776⟩,Z1507,Z2349,Z3337⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3645,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z976,Z4115,Z976,Z976⟩,Z1734,Z2659⟩,⟨⟨Z479,Z3854,Z479,Z479⟩,(R u7 Z1137 7),(R u101 Z1934 101),Z2804⟩,⟨⟨Z652,Z3955,Z652,Z652⟩,Z1341,Z2224,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z801,Z4032,Z801,Z801⟩,Z1534,Z2382,Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
