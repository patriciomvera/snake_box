import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2281647 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 835656) (lf 548883) (lf 548883)) (lf 10994736874783114616866) (lf 53331750395977) (lf 3178761)) (node (lf 927837191354318982) (lf 103915996881045) (lf 6376087579) (lf 3318163)) (node (lf 7896026205551489900678) (lf 139100906021045) (lf 9445746397716005191840) (lf 14362402902)) (node (lf 53328528793629) (lf 1153027620231151792) (lf 2023639) (lf 12080242740))) (node (node (node (lf 4630618117) (lf 123159530176596) (lf 4630618117) (lf 4630618117)) (lf 130303739076749) (lf 6241820693) (lf 3522841)) (node (lf 10403094675) (lf 105015642742935) (lf 139103322218715) (lf 3539303)) (node (lf 720660063086346376) (lf 1564735) (lf 16040943843) (lf 10201137176)) (node (lf 123705863905425) (lf 55530236715013) (lf 16846119099) (lf 117659958689846))) (node (node (node (lf 1630343) (lf 17046683748) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 122610110881943) (lf 3473719)) (node (lf 99516339626131) (lf 1414164371814563866) (lf 9298167940976408625308) (lf 3391869)) (node (lf 981886983952629915) (lf 106115691405495) (lf 130307833036972) (lf 13087506460)) (node (lf 1351717) (lf 876623) (lf 210015244632126) (lf 139650460008506))) (node (node (lf 95118293049477) (lf 106114751766673) (lf 53332287332377) (lf 3424585)) (node (lf 47830433718291) (lf 68723570860061) (lf 9371954918371161129118) (lf 12080021511)) (node (lf 8117414157133615939724) (lf 7084410014100092207262) (lf 2056439) (lf 13087637548)) (node (lf 11745419427) (lf 14832771277) (lf 17249067201) (lf 14227767363)))) (node (node (node (node (lf 1204357) (lf 14228774996) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 53331750363153) (lf 3162383)) (node (lf 2214731785) (lf 846776247694688404) (lf 14832853147) (lf 3440993)) (node (lf 31338296188949) (lf 106115557138605) (lf 128658095751330) (lf 1106022)) (node (lf 53328528744465) (lf 1153027620096835744) (lf 16577650871) (lf 123157382692916))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (lf 8707655931444491223180) (lf 990910679573217476) (lf 3391773)) (node (lf 7748434236364146507923) (lf 1107989974220161174) (lf 139103322218709) (lf 3375473)) (node (lf 972865490711117960) (lf 69823350956091) (lf 9224444023324234498218) (lf 117657945423896)) (node (lf 8265006124671624773784) (lf 1630279) (lf 141304224768221) (lf 138550679928886))) (node (node (lf 9740205138888510980100) (lf 16040583343) (lf 9076798002144061571222) (lf 3522875)) (node (lf 117108525703317) (lf 9224227824150620029082) (lf 69825498701911) (lf 3359103)) (node (lf 51129237069845) (lf 106115691372719) (lf 8523735143) (lf 116558702215196)) (node (lf 55528357404677) (lf 1925325) (lf 141304358985951) (lf 12885549120))) (node (node (lf 918828892453707908) (lf 12148170915) (lf 14564384981) (lf 3244363)) (node (lf 84023517546408279781031942) (lf 35738221912093) (lf 12986944728738600517664) (lf 12483354682)) (node (lf 6375596059) (lf 1581121) (lf 2056403) (lf 117659287601196)) (node (lf 11208532105) (lf 13758931085) (lf 141304224555201) (lf 819267)))) (node (node (node (node (lf 1335431) (lf 819279) (lf 1335431) (lf 1335431)) (lf 90671650296583557193433100) (lf 114912791199888) (lf 3293455)) (node (lf 10805715085) (lf 31339772698647) (lf 1810525) (lf 3375461)) (node (lf 84628054252200188107210772) (lf 139101174472877) (lf 196819964190758) (lf 85772107743256)) (node (lf 106113677910173) (lf 1614019) (lf 17114833147) (lf 139650057355316))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 990910679573102740) (lf 3309863)) (node (lf 29139004497941) (lf 35737953558581) (lf 139103053717709) (lf 3482023)) (node (lf 50031738724379) (lf 69823350956079) (lf 8389501029) (lf 138548666662936)) (node (lf 1306066984232058915) (lf 44535120453701) (lf 141304224522429) (lf 12482838586))) (node (node (lf 684626317392527492) (lf 4362477613) (lf 1777753) (lf 3440961)) (node (lf 99516339626117) (lf 35738222026805) (lf 69825364418591) (lf 3506559)) (node (lf 88521223397517) (lf 140200686117023) (lf 69826438291503) (lf 10469818396)) (node (lf 12148121765) (lf 1053962173398220994) (lf 9445881521099733975230) (lf 123158187999296))) (node (node (lf 9961593105864873607174) (lf 12282388627) (lf 14564384921) (lf 3473749)) (node (lf 118208171548823) (lf 68723570810925) (lf 141302345490653) (lf 1105987)) (node (lf 12819112095) (lf 11806208975238779568176) (lf 1126035161941164210) (lf 138550008840236)) (node (lf 1368201) (lf 663631) (lf 3227907) (lf 16913031292)))) (node (node (node (node (lf 873787397950718084) (lf 16913129596) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390292621) (lf 14698602707) (lf 3375385)) (node (lf 1204243) (lf 11437260579666835849238) (lf 53332555767837) (lf 3408231)) (node (lf 119307280507029) (lf 139100905971869) (lf 1630363545496281130) (lf 102264782405656)) (node (lf 106113677893785) (lf 1613893) (lf 17114816747) (lf 12214403126))) (node (node (node (lf 581639) (lf 138553498501216) (lf 581639) (lf 581639)) (lf 11879702695) (lf 1540279456911376406) (lf 3391797)) (node (lf 46732801187861) (lf 1531963) (lf 9298167940976811344076) (lf 3449251)) (node (lf 102814874558611) (lf 69823216705583) (lf 68726792429613) (lf 100066027552796)) (node (lf 11476983971) (lf 12101460473106039095304) (lf 1139548160517701820) (lf 123157785346106))) (node (node (lf 42334217805837) (lf 106114751783085) (lf 53332287348809) (lf 3547567)) (node (lf 7822122132367603810436) (lf 33539064504349) (lf 140202833862871) (lf 10469212167)) (node (lf 121508719763613) (lf 140200551866543) (lf 202317522370608) (lf 100067101294636)) (node (lf 1368103) (lf 5436448781) (lf 17249067261) (lf 139650862661696))) (node (node (lf 1302663) (lf 1482805) (lf 15101272217) (lf 3490135)) (node (lf 118209782210711) (lf 106115557187757) (lf 141302345474265) (lf 1105999)) (node (lf 12819095703) (lf 11806208974138999439392) (lf 827477) (lf 105565196386356)) (node (lf 1400875) (lf 1712335) (lf 3449251) (lf 14227767368))))) (node (node (node (node (node (lf 548899) (lf 16912449608) (lf 548899) (lf 548899)) (lf 102816082665643) (lf 5436448841) (lf 3227913)) (node (lf 1187857) (lf 103366241173668) (lf 1558297154291458074) (lf 3342687)) (node (lf 7896026205551422750854) (lf 103916399599773) (lf 9445746397715736690848) (lf 15033491552)) (node (lf 35736342732825) (lf 1153027620231151776) (lf 2023607) (lf 13893009460))) (node (node (node (lf 10000343173) (lf 14227898452) (lf 10000343173) (lf 10000343173)) (lf 130304812884109) (lf 12544200349672429617172) (lf 3195163)) (node (lf 14161191059) (lf 135802505322647) (lf 139103053766869) (lf 3457387)) (node (lf 972865490711134356) (lf 35738356244535) (lf 16846282987) (lf 10201194520)) (node (lf 123708011454617) (lf 97926681115943859833552900) (lf 9372081034554964132026) (lf 123157516910646))) (node (node (node (lf 1122313) (lf 16912449638) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 119311441649815) (lf 3506487)) (node (lf 117110136283283) (lf 138001528610971) (lf 1826911) (lf 3416479)) (node (lf 981886983952621714) (lf 106115691405487) (lf 1957999) (lf 10469572636)) (node (lf 29140078338083) (lf 12175328519692063703106) (lf 210015244501054) (lf 12885450816))) (node (node (lf 112711552966797) (lf 12953460881) (lf 48933972287513) (lf 3457353)) (node (lf 30238650343447) (lf 35738221977645) (lf 1843297) (lf 12080701492)) (node (lf 8117414157133615890572) (lf 9371810785588751483038) (lf 2023651) (lf 11543314476)) (node (lf 12282290339) (lf 15906513101) (lf 141304358772929) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 14362001487) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 5436416017) (lf 3211535)) (node (lf 3288473609) (lf 103366241058964) (lf 14967070931) (lf 3490145)) (node (lf 31337759285257) (lf 106115557138589) (lf 59930162274341) (lf 16912449543)) (node (lf 53330676293657) (lf 1597507) (lf 2023641) (lf 12080414772))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488486540) (lf 990910679573217428) (lf 3440927)) (node (lf 1220629) (lf 1107986125593821334) (lf 123709890928797) (lf 3408241)) (node (lf 1269787) (lf 35738356211759) (lf 1941613) (lf 123155503644696)) (node (lf 8265006124671624773776) (lf 56630687899719) (lf 141304224768189) (lf 139650191573046))) (node (node (lf 9731907717) (lf 1450033) (lf 9076770979996205891734) (lf 3350935)) (node (lf 99516071190661) (lf 9224227824150619963546) (lf 53332690001951) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 106115691372703) (lf 7449927727) (lf 117658213859356)) (node (lf 11611185315) (lf 1794243) (lf 141304358756543) (lf 13893107776))) (node (node (lf 647185) (lf 12148170899) (lf 119311441764505) (lf 3342667)) (node (lf 100615582834835) (lf 68723839311917) (lf 12986944728738332016672) (lf 12885426183)) (node (lf 86441664369572614550798358) (lf 35738356260913) (lf 2056371) (lf 123156845821996)) (node (lf 1368229) (lf 15906611405) (lf 17248821441) (lf 1597540)))) (node (node (node (node (lf 1335443) (lf 1695844) (lf 1335443) (lf 1335443)) (lf 90673421238059478307651620) (lf 14430150867) (lf 3326223)) (node (lf 10805715081) (lf 1396149973103861798) (lf 53332555817045) (lf 3391845)) (node (lf 84628054252200188107210760) (lf 139101174472861) (lf 196819494158374) (lf 94568200896536)) (node (lf 106113677910169) (lf 1630403) (lf 16980599019) (lf 102266795671606))) (node (node (node (lf 73735) (lf 139652339056726) (lf 73735) (lf 73735)) (lf 3154468903) (lf 1761367) (lf 3309867)) (node (lf 46731190542357) (lf 31339772813337) (lf 121510330736797) (lf 3506545)) (node (lf 10404368998033204142098) (lf 34638576148527) (lf 7315693645) (lf 139648178307096)) (node (lf 11208532131) (lf 44535120453641) (lf 1153060609606910172) (lf 13893058618))) (node (node (lf 24740152582149) (lf 3288702993) (lf 53332287348821) (lf 3473729)) (node (lf 117110136348821) (lf 35738222026797) (lf 105784551419033653416149022) (lf 3539327)) (node (lf 121506572230805) (lf 105015911309487) (lf 131407344681134) (lf 138548935098396)) (node (lf 11611185285) (lf 1679437) (lf 9445881521099197104318) (lf 12885721152))) (node (node (lf 1187975) (lf 12550824099) (lf 15101272277) (lf 3359063)) (node (lf 118209782161559) (lf 68723570810909) (lf 123710025212065) (lf 1597575)) (node (lf 14966595743) (lf 11806208975238779568160) (lf 1024101) (lf 139649520484396)) (node (lf 1450149) (lf 647239) (lf 3252619) (lf 17047249022)))) (node (node (node (node (lf 872488965) (lf 17046683727) (lf 872488965) (lf 872488965)) (lf 130303739125925) (lf 14430134419) (lf 3408153)) (node (lf 1812127763) (lf 1396149973036613654) (lf 68725987057741) (lf 3424615)) (node (lf 88520954929289) (lf 139100905906333) (lf 16040960235) (lf 105563317338136)) (node (lf 106113677893777) (lf 46734412161093) (lf 17114816731) (lf 12214460470))) (node (node (node (lf 1122439) (lf 139653010145376) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 12617996333166656798742) (lf 3522869)) (node (lf 86321931657363) (lf 34638576050203) (lf 8265136760400524181660) (lf 3187075)) (node (lf 120409073885339) (lf 69823216705567) (lf 59930162339885) (lf 102265050841116)) (node (lf 15235080355) (lf 12101460473106039078920) (lf 1153060608667254972) (lf 12483067962))) (node (node (lf 9887797112474236461060) (lf 12953460911) (lf 53332287348761) (lf 3227973)) (node (lf 7822230220957683957892) (lf 68723570860085) (lf 140202833862815) (lf 10470088732)) (node (lf 6936696433977169445004) (lf 140200551866527) (lf 1657385143260282928) (lf 102266124582956)) (node (lf 56628540137507) (lf 5167947789) (lf 141304359002337) (lf 589891))) (node (node (lf 1433735) (lf 11363464596172608667668) (lf 1008925627905638552) (lf 3539287)) (node (lf 6715326495144419672198) (lf 139101174472891) (lf 123709890961569) (lf 1695879)) (node (lf 14966579351) (lf 106115691421873) (lf 827445) (lf 12080144436)) (node (lf 32438747504683) (lf 1695943) (lf 3482023) (lf 14362001480))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683720) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 6510223437) (lf 3178765)) (node (lf 1140957193) (lf 103366241173652) (lf 14967087323) (lf 3375457)) (node (lf 1253401) (lf 139100906021037) (lf 9445746396616225063072) (lf 819207)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 17114783959) (lf 116560312827956))) (node (node (node (lf 13221568645) (lf 14227914836) (lf 13221568645) (lf 13221568645)) (lf 6936768500368374268044) (lf 119311307530389) (lf 3277083)) (node (lf 10403111059) (lf 855784546461073558) (lf 121510733455517) (lf 3539307)) (node (lf 972861642219094152) (lf 35738356244527) (lf 16040943787) (lf 13892780056)) (node (lf 123708011454609) (lf 117111747289221) (lf 2072701) (lf 12214632502))) (node (node (node (lf 40133852209157) (lf 17046683750) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 9076798002144061571270) (lf 3522871)) (node (lf 86321931657349) (lf 7010609527555859234970) (lf 53332690034775) (lf 3473789)) (node (lf 1286173) (lf 106115691405471) (lf 7449960551) (lf 10469629980)) (node (lf 55528357404707) (lf 1679555) (lf 1720444884026638398) (lf 13087801408))) (node (node (lf 918820095555379332) (lf 12282405043) (lf 53332287234073) (lf 3490121)) (node (lf 47830836387863) (lf 35738221977629) (lf 12986944728738600517712) (lf 12214255623)) (node (lf 1302559) (lf 9371810785588483047582) (lf 2023635) (lf 11543371820)) (node (lf 12282355879) (lf 14832738501) (lf 17249050849) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 14362992726) (lf 1597573) (lf 1597573)) (lf 1053944579064422562) (lf 6510223377) (lf 3244303)) (node (lf 5435957257) (lf 1499191) (lf 16846151899) (lf 3514795)) (node (lf 31338296188937) (lf 139101174472885) (lf 1603340847750348836) (lf 16912539772)) (node (lf 53330676293649) (lf 565315) (lf 2105561) (lf 12080431156))) (node (node (node (lf 13221666949) (lf 14362116182) (lf 13221666949) (lf 13221666949)) (lf 8707709974640019669132) (lf 972894631594852500) (lf 3391779)) (node (lf 15944596496403) (lf 1107989974220062870) (lf 139103322218701) (lf 3441009)) (node (lf 32437673631771) (lf 35738356211743) (lf 7315742821) (lf 10201366552)) (node (lf 8265006124671490523280) (lf 98531217821735768159698950) (lf 139105067180221) (lf 105565599039546))) (node (node (lf 10268778629) (lf 3288719405) (lf 9076798002144061472918) (lf 3375425)) (node (lf 117108257235077) (lf 9224218816401005428890) (lf 69825498701855) (lf 3441023)) (node (lf 85837127663781805736230924) (lf 140200686117047) (lf 8523735087) (lf 123155772080156)) (node (lf 12148056227) (lf 1925315) (lf 9445881521099734106334) (lf 116561118134336))) (node (node (lf 647199) (lf 12550856883) (lf 15101272279) (lf 3457357)) (node (lf 118207768879251) (lf 68723839311901) (lf 12986944727638820388896) (lf 12886007872)) (node (lf 10805829787) (lf 35738356260897) (lf 1859795) (lf 11543543852)) (node (lf 11879637129) (lf 14832738445) (lf 1157564759124213952) (lf 1597542)))) (node (node (node (node (lf 1597587) (lf 1695846) (lf 1597587) (lf 1597587)) (lf 90673421238059478307602444) (lf 14698586323) (lf 3522835)) (node (lf 11879587985) (lf 1396149973103861782) (lf 68725987057755) (lf 3539301)) (node (lf 84628054252200188107194376) (lf 103915996946589) (lf 1612349146650951718) (lf 98966247473176)) (node (lf 123708011454623) (lf 1728707) (lf 16980599003) (lf 105565330604086))) (node (node (node (lf 188423) (lf 15033204832) (lf 188423) (lf 188423)) (lf 7449468967) (lf 1540282755513507910) (lf 3391789)) (node (lf 29138736029701) (lf 35737953558553) (lf 139103053717661) (lf 3539313)) (node (lf 10404369013426501148690) (lf 34638576148511) (lf 7315693613) (lf 94568469331996)) (node (lf 11476967587) (lf 12101460473106039095364) (lf 1153060609606910140) (lf 116560715481146))) (node (node (lf 24740957921293) (lf 4362477585) (lf 48934106603593) (lf 3506497)) (node (lf 117110136283269) (lf 35738222026781) (lf 105785658223678075989245982) (lf 10200743943)) (node (lf 103914654638229) (lf 105015911309471) (lf 7449976881) (lf 139648446742556)) (node (lf 12148056197) (lf 5436448837) (lf 9445881518900173848766) (lf 12885737536))) (node (node (lf 1302673) (lf 12550824083) (lf 123709622493337) (lf 3424599)) (node (lf 100615985488019) (lf 68723570745373) (lf 123710025179345) (lf 589831)) (node (lf 10671579287) (lf 11806208975238779502624) (lf 1024085) (lf 100067638165556)) (node (lf 1351817) (lf 778319) (lf 3350935) (lf 647240)))) (node (node (node (node (lf 2483101701) (lf 17047347326) (lf 2483101701) (lf 2483101701)) (lf 130304007577765) (lf 8043744303020015894674) (lf 3424537)) (node (lf 1234000593027235859) (lf 105015642841255) (lf 53332555702301) (lf 3457383)) (node (lf 119307817394327) (lf 9298023808194401632412) (lf 15906726115) (lf 10201096216)) (node (lf 123708011454621) (lf 55530505183301) (lf 17114816699) (lf 13893025846))) (node (node (node (lf 1237127) (lf 835684) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 122610110882003) (lf 3359031)) (node (lf 99516071190675) (lf 1414164371881812010) (lf 9298167940976811344028) (lf 3219847)) (node (lf 120409073868947) (lf 69823216672815) (lf 139104127639725) (lf 105563585773596)) (node (lf 15235113123) (lf 647245) (lf 2089087) (lf 12483084346))) (node (node (lf 9887797121270329483268) (lf 12953460909) (lf 48934106505241) (lf 3342663)) (node (lf 1237015) (lf 33539064438813) (lf 140202699612375) (lf 11543085063)) (node (lf 8117288054694580748428) (lf 140200551833775) (lf 202317522141232) (lf 105564659515436)) (node (lf 56628540203047) (lf 100344827939109294114897932) (lf 141304359002305) (lf 1597512))) (node (node (lf 1433759) (lf 103915996995749) (lf 6376104027) (lf 3539291)) (node (lf 7895918115861830975622) (lf 103916399665325) (lf 141302345474209) (lf 14227767303)) (node (lf 14966841503) (lf 141300197744817) (lf 696373) (lf 13087703092)) (node (lf 32438613270563) (lf 1827023) (lf 3547567) (lf 15033172040))))) (node (node (node (node (node (lf 1106053) (lf 14227767375) (lf 1106053) (lf 1106053)) (lf 129205167038635) (lf 6510223433) (lf 3195149)) (node (lf 5435957261) (lf 99517749035156) (lf 16846135515) (lf 3408225)) (node (lf 31337759301641) (lf 139100906021021) (lf 15772442787) (lf 1106020)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 17114783927) (lf 117659824472116))) (node (node (node (lf 10000375941) (lf 138552693194836) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488486564) (lf 121510599237781) (lf 3326235)) (node (lf 14161207443) (lf 1107989974220161190) (lf 139103053766813) (lf 3285391)) (node (lf 972865490711134344) (lf 35738356244511) (lf 15772442795) (lf 116558433779736)) (node (lf 8264866511433774596240) (lf 112163408068740) (lf 1711436585126035516) (lf 12214648886))) (node (node (node (lf 40133852274697) (lf 139654889193596) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 8191327264458147414166) (lf 3359035)) (node (lf 99516339658901) (lf 9224227824150620029098) (lf 69825498701915) (lf 3506557)) (node (lf 15944730714125) (lf 140200686117051) (lf 8523735147) (lf 13892812828)) (node (lf 55528894341157) (lf 1794253) (lf 1720444884026638398) (lf 12885491776))) (node (node (lf 918828891648401540) (lf 12550840499) (lf 123709622509781) (lf 3195211)) (node (lf 47832447000599) (lf 68723839311925) (lf 106389051217826615441096736) (lf 12214919222)) (node (lf 4228112411) (lf 9371806279240076607646) (lf 2023603) (lf 116559775957036)) (node (lf 819750800901554310) (lf 15906480325) (lf 17249050817) (lf 15033983072)))) (node (node (node (node (lf 1204359) (lf 15034081376) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 123159329751244) (lf 3260687)) (node (lf 5436219409) (lf 34638441930791) (lf 14967070875) (lf 3539297)) (node (lf 84628054144109948558278664) (lf 106115557073053) (lf 196819964190790) (lf 17046757502)) (node (lf 88521357631641) (lf 581699) (lf 17181884632) (lf 138550545711156))) (node (node (node (lf 13221798021) (lf 14362132566) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 990909030104334484) (lf 3260711)) (node (lf 46730922074131) (lf 9076653868811560468630) (lf 139103322218653) (lf 3457393)) (node (lf 32437539397651) (lf 69823350956087) (lf 7315742765) (lf 10201382936)) (node (lf 2886000675) (lf 113263053914246) (lf 139105067049149) (lf 13087752250))) (node (node (lf 10268844169) (lf 4362477615) (lf 9076798001593970114710) (lf 3408193)) (node (lf 117110136316053) (lf 1548349) (lf 69825364451415) (lf 3473791)) (node (lf 88521223397525) (lf 140200686117039) (lf 69826438324327) (lf 10469802012)) (node (lf 99517413499043) (lf 1925339) (lf 9445881521099734106302) (lf 117660629778496))) (node (node (lf 647215) (lf 12282388643) (lf 123709622509721) (lf 3391829)) (node (lf 100615985504407) (lf 33538661785629) (lf 123710025212121) (lf 1597447)) (node (lf 10805829783) (lf 96716463925156082222497824) (lf 1728691) (lf 11543560236)) (node (lf 1450151) (lf 15906480269) (lf 3195139) (lf 16912449603)))) (node (node (node (node (lf 1597603) (lf 16912449615) (lf 1597603) (lf 1597603)) (lf 97318390292645) (lf 14295916691) (lf 3211543)) (node (lf 7674638256168252833928) (lf 1396146674501730326) (lf 53332555767885) (lf 3359079)) (node (lf 88520954929301) (lf 139100905971885) (lf 7449960491) (lf 100065759117336)) (node (lf 88521223381137) (lf 1859779) (lf 16980598971) (lf 13087719478))) (node (node (node (lf 319495) (lf 15033221216) (lf 319495) (lf 319495)) (lf 11879702699) (lf 1540282755513507862) (lf 3522861)) (node (lf 46730922074117) (lf 35737953542169) (lf 139103053652125) (lf 3252619)) (node (lf 102815008792731) (lf 69823216705591) (lf 8389500973) (lf 98966515908636)) (node (lf 15235063971) (lf 12101460469257547055112) (lf 1153060609606779068) (lf 117660227125306))) (node (node (lf 24740957888517) (lf 11879702701) (lf 48934106603545) (lf 3522881)) (node (lf 6641530511650192507012) (lf 68723839311931) (lf 123710025195735) (lf 10201653272)) (node (lf 121506840682645) (lf 140200551866551) (lf 202317522370640) (lf 98967589650476)) (node (lf 99517413499013) (lf 6241787981) (lf 9408965512754617893054) (lf 138551351017536))) (node (node (lf 1433745) (lf 6863008549520194945170) (lf 14564368537) (lf 3473751)) (node (lf 118209782145171) (lf 106115557187765) (lf 123710025179297) (lf 1105992)) (node (lf 12819095707) (lf 11806208975238511067168) (lf 1024053) (lf 102266661453876)) (node (lf 96768164659336) (lf 909391) (lf 3416479) (lf 1695816)))) (node (node (node (node (lf 4630585349) (lf 117661971955796) (lf 4630585349) (lf 4630585349)) (lf 130304812916909) (lf 1744981) (lf 3473689)) (node (lf 10134659219) (lf 100617327796375) (lf 68725987057693) (lf 3506535)) (node (lf 88520954912905) (lf 9298010295745849426076) (lf 15906726059) (lf 13087473688)) (node (lf 106113677861009) (lf 55531042054213) (lf 16846250171) (lf 116560447045686))) (node (node (node (lf 1368199) (lf 16912449636) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 119311441748119) (lf 3424567)) (node (lf 117108257235091) (lf 1414164371881811994) (lf 9298167940976811278492) (lf 3375485)) (node (lf 981871590655615122) (lf 69823216672799) (lf 139104127393965) (lf 10469531676)) (node (lf 8338730055520019054755) (lf 745551) (lf 210015244632158) (lf 138550948364346))) (node (node (lf 95118293082253) (lf 11879686289) (lf 53332287332425) (lf 3375433)) (node (lf 30238247673875) (lf 68723570860077) (lf 8265145767599913156766) (lf 11543830572)) (node (lf 8117414157133615939732) (lf 140200551833759) (lf 202317387923504) (lf 11543273516)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 17249067233) (lf 1597519))) (node (node (lf 1695903) (lf 103915996995733) (lf 6241869851) (lf 3293535)) (node (lf 7896026202252887867526) (lf 103916399665309) (lf 9445746397716005191888) (lf 14228185172)) (node (lf 1318945) (lf 869299194305052832) (lf 2089207) (lf 12080185396)) (node (lf 58827831877675) (lf 1958095) (lf 3383707) (lf 819272))))))
set_option maxRecDepth 524288 in
private def p2281647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22e045808906ed245e19b829486ab245c040813706aa0b2248bc203122d247e2a48556923b1624154491b8bba16ba333c6670785246617e82c8922f0d4c16349158bb216da31cc63906f1244e16987be86b30d641ad80809223176c487c4d90b0a1742486c2050599242e2cb859d108d23561a188d4921313242e148e782da0b24166817111cd241e12b8080920b0c1c2db490386ae0aa2480c32106e923fe2c9859507a123f625a83130b6d23ee17182d10eb523e61a7835101011096212869691ef0d0415448f583ca0202478c47711e123ce173873091e3032409248ef85c60b9c3b848ed91ba23ae3c288e98af21e2a473c241010123960e788e08c531b0c31448e387ce0f942d948e1862e0a0a46fc5910b6523762bd88db8afa208a46cc1e304de0aaa46bc34d0b0e173a032c225044e0fbc03248d5868a0202465c1e511960d24469c5670559234633784e6919f08ec466c1710101232e1a482a49193096c04046938d861a4a463c1cd050517e62fc86888893161422446178c2e188e35e8622918b193c31ac6c30c69230e1868284918309ac05e8284915313b4337c8a90cdd225e12e81d103ed18e613d86390c9d21c64388628912317fc34b850e8fc71f8c00c48838dfe2024040487f882e02a23d7c7af0dd2006242ac7790bce1e3a317c8210bbe20a22fbc6a70c5d17be2c1858e828f051c441427f91461a120ddc58108d2163a0a3c1bb028e1bdc3ee827f01aa0064134889c84ff06ec0a386f70fba215414541bb8bee033c06987210e8606ec2bf85810b0620143fd879901ce17bc3e3818304fd109636586a884ff0b3c19782b5117906ee3ee81470dee17dc06a801901a61d0c067872104fe02ac448858f08a211cc23484250ffa1fec0c2887f10060c3418087c70f62225c40285910ae206ec45d87990646039c15a88b9852a044431ec63d0d96186244bc8910b1e114444b486b80e20f0c30586bd0ccd17de2fb81470dee1f74435879904ca22e245dc2a7055605e407e486b828e224437b87dd10d60ad4390885510da22d62b3828690d70b3c44888bb0ace15bc435858f10da11a439087fb116a22fe07388bd852a18f42ff864d06e522ee0a386f70fba22e642a8286916f195c1bc48b58306062c3a187fd08e622ce255842a914311cc45846f5896a16da2d7c5910b69051e43e85af0ec6051c2fbc7c70bdf0c3445745af862e22ba0a3c0c3082e00243ee887f100622d425484b10ffa051c2bf880511421c8423b83a70859051e43f8803116a21f42d787dd0fee218424880c3082e0c643a188b306021ec4135828703820b3c44887f50fb61bd42b887ff0a42094429a814706420ca42e78804828f0dd4326864f0bfe17dc32386290c6a0afc15e821503fa07ec0a380550bdd22d6061841710fe200c43e83010f6209ac00488910fba10bc215845108e611dc23487fd0e421fec1d383e70b6615842c88805112f0ca426488969167060c0c387210ffa11dc458c4a90855224644888af90fe200a456c4e911571954345c68d0d151b0636088a98d861a1a453c4130895229645186a890fb09ac06182848d9321f4364469b8d721a6a435c26504ce21ac3cc46458bfa191244dc499030e13a2448c7ff0af615e43bf87f90bb217942f388050ffa1f1c44885650ad215bc20984170ff6132444d872108ee033c14282870b620c5c18081c108621d8c3d883990a6a0ca428685c30d22228e36586c891371fec26486f7020a116c4468799112e0c8419482a90f6203f418081750591225e44687990b861b342fc8675086e037444d82aa91231ffc2f387c70bca1ff42ec88050af21fe42bd877f0fba225c3908891114316042c188010ff61e642a4845b0992039c197888b9116170244bc477019e10ac21685b109620e9c017828a91231ffc2f387c70bca1ff42ec88050af21fe42bd877f0dee1f740c588970f320cbc15a88910bfe19341b98377059e094444e876304d609a40e88019113f03541454891856a0cbc31e8891052a11a407387fa912f1ffc2f387c70bca1ff40c585d9100a15e43fc857b0efe1bdc3ee8265112e227416783170ec609441ba864d0bfe1b242e085491001227614182850186215244dc1d91002152428885c111331a6c35c86cc912f09943ee832106520a9c3d881e30b2e0c0416385710a4e142244ac2650551224e2cb857091231b2431e832f052a170c06e80e7098611243fd488f899213a2446c2b5065e039c2e182950c7f1b3435c863e911710dc444c6cd110f1ae433a4885882a15c2441c7f9110315e43ff487f8ae61ffa43ec6cb0c9918ee2fe863a90f7104c22240bf817e105c215487986460a52300c0710092182435d86008cbb034c14446138cba17d603885f50c2521de0ca81a5010121d623887fa90e708bc11581b5041921c6361864e90df1b0c360486d88ee163a435c3230f6121a6365869690cf1934432c6cb0c79218e0db85088be71ae432845ef829a052c02b812f025a001600280710bde1af430545f1800a17cc2f846578bfa195a430c4a309620f4242fc6c30cdd217600283c30be21adc334485b895216ca42cc30d0b6918e6361863890af07441414855839a075400c4853836a082c1e6c3cd00312146073845b0871213e25384b707a121360ee854b0a21212e202849d09d9212615882b50e29) (ReplayFast.packedGroup 6 0x1e5e32186138cca10e21c7c3f30c260e3a3bec2510abd1d863b0873505a61cea3b0c2d505d21d6a3a0c5f302291c7e0ba80a502051c3e181805f04491a0e2b4842a8beb17d434143af87160ebc00246ff84da08140e581e3037e158c15582a701de0d4c040804f04be07da37cc25d06fd1bce10289a3002d1a9e13a86a700291bc61d684468ddf09d413983ca891312244cc822b07d210ba244c3eb07ce10ba025c04b012d096617c825904c223540408137058904f624485a1027a1b7e13982cc8db715bc217413d8b420f2c09e8275059904f609e83ca8d87005434e46bd872210ba35dc0150d490d56181835480ff01e403f40198e06006235cc70d0d751ac636b86b88d5f1b9c35846a58dda1aba351c6e30d491a7637f87e28d1b1c0435146818e121a7233fc6db0d1919f638386808cf31c3c33f466d8dbe19f2325c6f70cf10f4637d83d0875f1be433640318062192a1c9c04107250e2e378838a875b0fec1d7438f87e60e3c1d643d18de60f4200bc01707a1003600683d0802b00541e840198fce006235dc7f100311ae638f80188d631e5c00c46af8f8a0062352c77d00311a8e3f280188d3b1fb400c468d8e820062340c7eb003119fe3f980188cfb1d8400c46798fba0062336c7df0031192e377801887970f2c00c4393872600621c5c38b00310e561ca8018878b0f1400c4391872200621cbc3970031189e325862680e31a0403846678d0219fa32cc6bd0ccd181e35e86068c131aec304409d8cb2027231bc6590c6d198635c866083631b0c0d846658d1a19e2331c68d0cc91846358861087bb1ac41ee462d8d621aba315c6b10d39185635886628a331a9428c46118d461462241c67d09050f7633683dc836318b40d8416b8c5605aa04ec615013901c630880708c131824038460d8c1a01c21aac26d06a901fe03f88e68c0300cc30046cb88ae1b2a0efc03703bd13561fa84d489a70fd426943a3871a0e8a024c03300910eb601c83ac81d300d407449658076259244ac583112908f61ff823c925f0ff449748e584d22392208c3f90821103e1fc840e81fb00f407e4103807a040a07dc03d01f5040601e81008aa70ffc2a941e7807e079a270c3fd09c110761ca841c874f0e441d34863872e218a284c3970a11137e1fe84de875f0e4c1d740ff807a03fa121c24312f916ae2c885aa80a300ec028493782a624da4d3c5490a21178e1a685e3070d1b2e073843685970b2c038420d841a0892324c6590c91191e3658646919f025446749a5840a0b1a4d1c59f058d26862df899f898611124cec58901f20aa24cdc56b0ba1121e24384850ba126661f583ed0455265e01e803f0e1e161c1574995930617440f2856b054d264e0798446932309b418186a6931f09b4353c59f040e0b1a307c59f0a36147c2e78567058d134612e8388899f1344267886a86cf01dc03a8366889b150c2ae4447888e159422642cb8d4e183a162c2cb0ad60b124c6c48709120b224c5c7b90f8213243db48f585520a9c07788f493130794153498786960d24040498584c623224c1c5870a47174c2e883ff0a46154a4c0c35d06be02022eac04f012d174e2ea85610ba525fe13180808983101c2af44bd89820f1c25e497d8a4a082a35bc1cb040a089232dc6b70cb5180e35b860292f70eac33ac3b5086a24ec32f45f98bf219d24bcc44b089a1064270411f84ba0e02028c0930046047c0284977908e25d62ba88288ce71864335c6cb0ce610e21e1c66b078525ce13382fd051125c608985f306f125be25a842a92db10241dc48cd85560aa412288cc92d70a940f4828692d30a1c2b7842c92cb009402848ff856a0c8c1b7886710c122ee236858e913b078c45d486181ce0a52427c3ab0a251a5e130825901011886232895c8bff158423985eb0b1d16ae2b5870f0fe6050c4b185ff0b562274414461d8d7218722ffc591109e1e422fec5fd0c41050e2c881431076258c41485610bf711cc2c74143828616444b188290b2e1f0438787f30ad620144208845080e213c3c881bb113a20cc167830d062e0eac3ec87730a6a09442af86a90d5e17fc2fd86970ca6144c1ba81d912c9213e2c8860b8af62102282c60b00e10fbe1d5850e828716444b1882902861ccc2b0886c87bf034c14241438b22164c2ca85970fe6207447f8963105221840a1883b02fe0f7a0a1c17f103a1fcc0c2818b0eaa1f64427831307060fbc0b0817702c602840a143df88e615a428283df0851259e031822c92cb15ac2b0832106460a9c3d549638b2225862bc884092bf179441d495d880e13b24adc2d512b519a633483c292b7060c1b948a9915225424acc57d0f21255e079844a92ab11840c58110817302e44a9c49912a3117c1cf8422909f213c18985ba929f11c42c7494d88f2163a4a5c3110bce16ea4a4c0f30551046e08d81f6928f14fc2dd494583c60a9a4a1c2ab054e0374190811106de17ce2f9861c928303cc155493f90ce0dc2495c4a3125524f62a484c90aba10d4354893b8d9619ca49cc26d06820b2249bc0a1091204fa49ac19f04c60e1a499c2f71263099c141492f82e624b604a8080925710542174929861a246a493c30d0b6d135e26b8419088924960bf837292470cbc1b84921869a173a11ec095047a0202206c549099217120d6c40d0abd06a60d480750359)) (q (ReplayFast.packedGroup 6 0x15624dbc595094616da3f3c7e70eb51096212850e93430d3c2a9493d8a1e1a7c33284349193119420388a98166061424c88a8866b1ef419a8987032223241c047bd83361ec613183888f5f09242a946e98932101c22f8187127910be21b89b702210ece134889c8403080437487bd0f761ec41d685730af615e43df87770f6a034c06780c301aa1cec38c842f0f5e09a447282830eb60b3c18685350f5a060c12883b31342114423484730f6e1ee41d584070abe1aa435a86ad1276195c330843906f2041c1dc49a18b1e17642f287c10f72152423284070aae288435487b71146104c4d043b3840202ac2bf85830b021f043c987b70a920ad4197845d07660dd2517c57f0b2215c2509c1850221080610087b50af21eea4d9c3210d0a262e451890892f7199434f492b8bb2173a446c4a90bca16da3d9c51b0b6908063dd857b0eee08042b78417050e10be0ea81cd0f5d08063dd857b0eee15cc3df87b30dd225ec495842f0962080444687ad11860c341358269051607541e6488d8f7615ec3bb85730f7e22843dc897b085e12d439d842d08ee1c640c287b3125612c410087b109221144374888d04d609a41e681d505160c5c3ad84070a6a094449ec4ed116f26cc2af488d911a1e4c4bd842d08ee1c6415a87bb0af61ddc2b987bf085e22843dc84b50e76061423487b70f620a1c14281d1059e1ef43ad83ab10a2094445b867a911b1eec2bd8777111a15cc3df87b312f610bc258842d08d21edc3d884b508ee114445087b90dd2099450388c303aa07443d681a900d21d6c3de83ab03d607d40f9840f054e025c2038251130224f43e0488d92f610b423487b708ee1c643dd85730f7e22842bd87770ace15fc2c188c30f82262c3c9888d0f5926be2ec858e92f71ec43dd85730f7e22843dc86e90f7a0eb45098a2f0f6e11641d5897b0b221f044c58549135d28be450858108d21114225817b09c217640dd497b8f621eec1cc87b90ae61efc219845912f5284e3d887bb073215cc3df88a109461654215845108d225ee3db83ab0f72101c4bd83b50986262c32f857f0bb221a450985cc945b15bc2154a2b85ce0b5c3bb49ed85ae27b2514c2510a6e289e1ba89cf8abe1d063168652848f273c168878e847f1604234887a816b091412385ce803b02d431c8379003a1d020dcc23f0371289651186b9134b09cc4d24a2384ea04e41644a0f90c2283c36541b98372082a510c3ab0992143c275868b0d3d287e2bc883e943b074413382fd0505286e0e889b087671934328865310d21874316850f022a0ecc2ae48f780560362303c265054d059e13688f680bb052c0a6816700ba181c2824a19869a265250bc16f01f519063158640942b00b41d340e584ca0aaa002c0e501c200122dfc5bf114a155a4f7c61d0d1127b616782e705d60bb43bb875b0e7627b40eb81cf0f5e27bc13582849427150c2874a118b02113c22280fb0b1a05e41c1426186120982507c6650c85283639a87f10cd9275e3a880d113ad282e39c80d10d5d2826068864a940f099414346718c2a19c2502c337121227de31f8860866b261c1c14333866a0ccc30649d78ea20304340426187060e2413088f88cb30344060869c81c7038c4fb433d8cb20cf44eb886a93db0a0c145826b04d227b2501c26b0d61280616b82db0ef127fe3a680c101a200624fec26b0d5d27ee40887e90e0a21aa4fcc4190ae127de19a829493eb206400b800d002a1ae24f9c18b06e51b0e40486c28fd716542c98725001a1faa4f8c1d90a211aee2c985950f050cfe35d875c867b0cfc19e850493df03044f6c0d10f5d1fae39285930b2a1faa4f5c2d513d3061c1b949e78182034435849e5892613a24f1c0350066044a4f0c30d06321cf21ebc26505090f561eb83d50845277e18b83190e6927761ca83970ae1276e1f883f509d527661fb83f50b7d0cee266833a86730ce44ebc54d0b8122ee2c088ba93ab245c31e895493730344312c1d7051517de07384c9137106be19183730c9a219432388a3122e0a4c15e82bf13a6170c2e080df01c608d40d784810266077c2fb862493a70ca416042cb830a126420382ca939f099416782d305aa26c414287710ea6075c0e789ce93a30a140d9802b139f030435c49cd8a9216fa19dc33b0b85272e45285588d87003436149c98652256a4e3c5430b9d25f618c85b68f971f2c4be47e3801a1f8a4e2c57f0b061eaa4dac9b5089526a619489088f071e0c4d449c38a36154a4e0c2a7055605e44dfc09f01f926f63b1874311ca030432549bb8316060c3a6479d8f3a005c00680150d5d26e62308955086e26de49d8618936b03e4270844485970b2c2ae49b38d161aca4d8c265050526be2df8889911210d21e1c493092e0f0a3f2c3290d930dc4319c6c905810b2e359868b09d90b062a485c0840300343f2407180e20b2c3198625040204cc16049ad898e133443549ab8bce17643ec49a9802e005400686a292fb005c00a800d0d491aee2db85950b7614fc29e87cb0fda005c35d47e78f661f9a473c269039e0a0a30fc6150c3d1f9e3f687e68fe700643f8c26b01820a123f6c5b70b76164c2ca853f00191fae00b80150d611f9e2db85bb0b26165429f87e5802e00543d747e3802e005433f46c3802e1b0a3efc321098617423eec5e70bca1f423e2c1fb0009) (q (ReplayFast.packedGroup 6 0xab42d9826d03d608a418f4725880e2c2a2aac041075902e657c87210e5a1cbc05c8b270e560b3c58e87310b2216dc2da852b0aa902e657c872f0afe163c3968721163a1cc42c88b25017216dc2da852b0aaa1cac27785d1146e17322aac5910afe138c20385790e4e06ec251872907562ca42a18b2081731c6c2c8872d0afe163c2288721164e1cac20387250a5614d42d9871309220c5c18d87150e22061c27686850d1e1a1c434865710be02e439381bb0e520eac28785430aaa24042e747258e421cac203871b0b221cb42bf858f08a21c9436b85790e4e06ec39483ab1652150c2e785cd02fa130c26f83c7079e128c20785b30a820c5c18d821f0446212438881a90e2e061c4c08a49012e2bcc3444b29884a155a593c57f164e163a592c72d0e4a1b5c592891a964f11cc4d0c5790e4d246e2c8857f0b1e148c48d85b707120e041f584fb02e20d1c47c834d0f7a2c9c4d08541151e09da593c3eb0afe0f3c28d84bb0b9a06ec26f4b25861a2c8e2bd87149643173c2e6817d09bd2be62ec8af9163f1cc458ec5730e592c6e20b8b170ade0a1a58bc1cd03aa0e52360c49f030e1b0257cc5e10bb22be45668ab4962b10b421583e5074d2ad655a878e95f315fc58a826515f22bfe01e803f05552be657c8a070b1a17642bf83ad15fe2c5c58cca1f104d2c5e06180d5162e1ae257fc3ad140e15fc2b985751046030c06a8b170cf92bf6203846516152be613285df0bc217642bf85bd03d607340ea81d105560a9c190835715f2027c14282cf15fe2bf258bc9450766172c43d4b158bc21764583cb0716052c4e170873c96230a2c587c8c714152c3613580c1050d2c2e0c2849f0d8313b436085a6960f2c1c584c5730fa52b061678ac0960f0ad4582c5730f492c0e3d482b50fad2c063e382b50f312bfe0a385730fa620d43b6840714512bf656887d7100620e441f860515f7062c1ba84070a6a273a57cc6b90ae619f257bc1e506ba0a9a57ac7c7056e1dfa579c6610086294a578c5210ae12276137889c928b09bc4a241758f120adc3e840a5814a05d255dcabb0f092bbe3c682b70fa927c619086a9054e21a44f84aed8f160adc3e94551866215442e04a0385160a140e681d514052bae43e8ae9839a075433c48c784d2231a573c0d115b12b962a083cf09752b8e248849913c216da570c2ff05092b7e41b86338c660dd256ec67d01821d3a56dc59704ce0c041644ad78e720c643f88ad704d21abc5058ad983aa0a2a56bc7390fe20a0c14281cd14152b56248849912fa1ce2569c3b30d712b46302825113561f5a302c7710bb21dca21bc4c9086e15240ec8604959f1f3412887668a231f4c128876c886f152428884370d36037436682a906421032566c577159715cc3c54ac98f9a179c4134ac7885610a4061839095470ad45514ac58fb20ad43d54ac38a4e09041054ac184d60bd414280c10e792afe3cf82b30f092af63c482b30f452aee15b87cc9573212438b4ab7893229ea55ac2b70fad2ace3e782b70f0d2ac63d082b30f0d2a9e13586a4954b2a945538794954b0adc55246a38d460adc3524aaf87fe0ff42e64aad810223e41c381730ba12aae0d38386886f13242a48511086e1a7a554caa91556208422d881e9557118422b882a95531c9c39584530e512a9e3bc82b30e352a964248774954709443ac417582ea03f2458c46711612a860918023024d2466137839291a70bcc17287d68fc7099c48c47478e8e1f8a152c8d3054924f61d58459099224f2496c16d12592a7e2cb85a113e92a763e082e10ea92a6e1208245037d27e62cd858513f109de00b8015001a0f4413b89dc8cbb0c5432e4a9984c6096c4c3808101de0ab254bc0ef024d2a56094816f02492a4e0cd819101012a461a6858707060e044cd823c9343121424389a10b990226046808909d52a3e2f0825d04c20744184828305160e041348051069e079c0fb4a8d882611a42154a8b83160de2544c5df1175148e131825b0afe178447c8383125e148a44cc89907dd2a1e0dd85e1075a29e2542c4510b1d2a0e1cc8428950317ac45d429781ce11741d58297087119063208512852f19ec322829694ff136422284470ad2106c07d81790ba129f6322886094f7170c13f84e894f3104c2348581047e229c523817b085612142704a7781ce2992459c0d31165272e4e585c094eb0b042a489ca94e703242184a71833203240914a558a922952537c56510d929b62bf85e110d929ae2bf8a698bc2163a533c4cb098a21aa532c3ab087128a64f6818b1451298e2c1886c94c30f3c2a948858a12221252fc5990b36137c2a985d2933705bc0b9899a94bb1104154454d8a9a151c4354a5b880e247a52cc8a3058119c633883ba94af0e6c1da4a558582226428a4a5387560ee2528c0f312ae111c2b785cb0551293e2a4850e87df15241f74a4d898621ea4b4c0cf12d1266e4cd82a8949725ec21d4a49880e13aa523c44b088a05ec04f80fa948b190c21bc665086d290e45584ea9117111c22589790ade05f44ce460983a22382302c2a705560c8406e888a80b71824302805a94830c641424a3f876a143c434865e947b104c2144a3b84fe13aa066c0cd085a00940924a39927610da51bc51b0f5d28d6212855c946717342e784c3064213ac45583769463130c2e64a218a6a) (ReplayFast.packedGroup 6 0x80419b81090a6a29d415646ed958a2c0415a88490bda17fc56b810910d62a8c3ac853505d2050437683290d5e080443bc301118d21ae47289fd0c1121262f28b068f7b15cc58146ed856a2b1427181410bda0ca456b82010dd20c0443e84f68daf1ce415a873c8ce3004c44e464190de169a20dc41b01ee113a2fcc409031a13b22f1c5f908750eee37686e7056a1b5a0bac2ab02f20a9a086caa515721c6a084c7d3056a1e9207ec85f12a502e605c857f15f2163c07e817507762bb43e982b50f4a0434084443d8e9e034456e410984ca1ffc2bf8835080e042423d843d140e07ac0e882a70eda0c841ab8a28887b1c1c06180d5076619f21ddc57301f90ab63ea82b50f4d05d607e8af901720ab40ba428f8f320acc3bf41c58f1a0acc3d341758afe163c2b981748363076c0fe81c50a2606c434c417588a21ffc38388130f4a0acc3c58a8f0eda14dc0ba852307120e041a7834710ee2a4c10088350e9e0b7c392417588a20b3c185874f0e4a20d4086c4730201042623481018aea208a07ec0b915f204043838813107e03f4156891b0f4a0c34159878a81fb15fc57c8101107e163c05c8aed0fa60ad43d280fd08da11a421e84f4820315fc57c858f017204041478175154a2c04084810b021a1e541dd87d108e6152e2bc84f687771f541d5859108a2138c23d83bb0bc617342a1850f0d3e152c3ea45e38986137c3d9817d138d0436084810b0b2215fc2c782b50f4e0eac2bc879f08e617fc203810d0a86173c2e6817d09be0eee1e383cf094616dc2d983170a8104365948a350a562a8c18b85b482171f3c15a87a0821316442bf858f08a211b423484f5098613dc2ff810915aa0ad45714109880e0424085810d11a22542084c407073e178c1dd81090cc21a2427345ff8f460ad43e845e3873e101c338895089ef1e7c15a87cc89eb16442e885cd049213da0bac59115f215fc2c780b902ea13d413280fd15ee11b4234843d0b9a13de2a983c9079e146c2d985b5063212ea21ec57f0b1e11a423682650b22110426e843d055615c40f181eb0a1226c41e4851d063212ec2d944f58afe163c559846911d905d62bf8af90b1e114405c843301fa2bd457783ab09ee130c27a843502ea101c2618677127618543428a53021a292227bc0b915f210cc07e8af515de0eac2bf85910b1e11442e685430a1e1a7c3318665087211440838a530af2101c55d847302e913d62398579157507c601281f681fb15fc2c88aaf0b1e099430481f1050a0a1c18c81eb03e607340ea81f5054e0aac1af803d01fa260405385710a120f241e7852100d2173427a84de83e315fc1328af70b222abc2c785e306be26fc155803f03c607c40f789810bfe277406a802708f613d42e68553079e148420e857089eb13dc27a80968bff164406180a308f615c428485210a3a173427785b28bc715fc1328af7112a260c0bd89be851f040457c857f0b1e02e44018ab50fae2c0c1328af7051e2254153898303d611042f18a06851f15fc19083570402091c4bf82650bfe0a1c0e8828f0ee117fe21985e38e1a15e441380c301aa2b4a147c2510a6a050441c847302cb15e441341418316101c51341018afe2be42c7845101720ab40b28321069e0d441a3828f0e1a206440188430f5223e415982630f1e178c50f8827037611cc41888390756039c2ff87bd00860a6c08081d9028207da14dc64105351ef620383ab14a6197c49d8850828315fc0e681d5050209f435c887f02820f3c2cd88848bff098c1c488c710fa024c0f386b903aa07da2f1c30b0f790a3e2bf858f0b222abc147891b0b6e16d401d803f00e61b9c1f582b30dc6225c2a083cf0a36173427784df08d20c7e2bc8882851f15fc2c78311061a0a3c18f82b30efe0acc55e878d0b2215fc2bc878503762ac41d5854b0d3e143c2a185cd09be0f1c1e784a30a8216ca2a5c3ab0cca214223fc54314610c7e2bd8774851f11cc2bc8abe82cb2be4156857f0b1e02e40b2825b07020e1c14785910626174427b8900851f2be412d83810afe163c05c87a905661e3c185890108e62c620b2c57f0b1e11442de831f0286242c2cc859b0e16205c3f7880310861ea4100855313ea174c1e984c30bc620c41d580e70f6610ec2a2854b0cf619dc49d86490c2a18ac34285790a26209c14785ff1072137c203816502e60ee41c18047021a0b3c43584e708fe0afa2f1c57f1092163a18fc57f063e163c22885d10b9e130c2a1855307920f3c28d85e31006210c3d487b312ff20c4424c46916311ece1d580e71496143a2f1c57f155e163c48d85b306260c4418684ef09762af40dd84df156201d4556824b0f660acc3cc87a70bc61d623d9c77f0f1a1d5c2f1c407075614d4212855a863f01ec373870d0566164437185cf061a1ecc2a942ad8afe0d3418f803d007e0ab218fc34d0afe163c4bf898307fa178c18f8a9310920e1a4bfc34d00fa232c57b856b04e2174422080fc8bc715fc2c788bb0bc601f44658af7124309c407e45e3869a260c1fe84f709b625fc2f1431f869a24044c183fd063d240603b807d04b62aaa18fc34d13060c7c424c26303de02040bd82a4863f0d344c1857f0b1e0e1c4cd808101220c7c2b58a5d14bd0c7e2bf834d070e266c1c089830b1e24842a983c9079e146c29284df08d2110425d88950552)))) (q (q (ReplayFast.packedGroup 6 0x54a124c24906ed0d5610280110016243418181610dbe12cc00b424983160dc4479871484430814008800b121a0c0c139806300be005c46a83590a0e1b7c2cf817706aa0d9454d8249044214a2387c2050022002c486830304e6072c35b870f00c6005c28386df153605dc0404ab98fa21f1c3ec854b0fa9259e008800b121a0c0c2cb84b50b72197629f853d002d0b0e2b2858b02a508ae0e7865c836f08ec12c836482a72ae41028011001624341818b15036e10a425981530dbe005a0dbc205060609cc008800b074e0f9c1f283e912ce08ac0db88cf047609640b082c302ee15c42c1857f06c92ae610280110016243418186f3096610a41f381cb12cd18e605881830c712ad62ec8591156716d41f585b695631f642ef87d0955f0cdc1494aad84ce0a12555c4a309621e72486c30302761684377890c86870d0c1624aa7895e258c2db4aa58aaa113a4fec26913f91b7e2cf86de9547080c1124a9f8b4204ec16449a38a3e268a541c841065e1e9253bc175054e06fc12083628b4727741e683cb0b45299e0638ae094bf17ac23985ee8c7b18f414a4a5d8fe2231c57386b8948f073c0eb86b885330c8419185d10b3a0802089c1130c7a0a6207dc41310f6291c0bd8b15001203ea525c143094616ca4ecc04f024110de2298436835f0ad40d74409808e10221d9c01107651bfe00886fe9337161c4cd48b1882622c219ec9d906790b2e23182ca8813119420447b388ba1eca2a6c3f70a9922e615988b894770fd45334005806a001200ec2b70039133e1fa84ce93ab0ad44ea43af80620eba4d6c3f5135928de1758ac09153118c45446c185da1b021d9c013076509862f08260944b0c0c51245f7856a17da4dac58913691bce13986f2919b2bfc4664671802219c2514c45514ed266e1af899a92af161c57b4107820a041a1c7c58912ad091e16b8246807300e41c7407f80ea01fa20dc58908351966069865893cf031c4f34a278b3e2a7a509c30302c6057c03081390cf1225e40e800d112d283e18587c285df15fc17789c792c220a24e2c1d90a25187e06581d5050d102620481890772187c08942ef8afe21041778900819b013406688b5952a040a177c9c505de035445a49c585de07542bf897f9202210248dc2070599242e4d585b685df15fc17788411216034c480490b8aca162c58a48d18a7a16d2177c57f05de242c3c8489d81ce116c5094725875611641dac40707690bbe44e857f0eaa0bbc48d883b0b0220cc4e28725108e0c5c18683010ee61f643e081870b16094447f8733019e159458a47258afe16044198755123620ec177889d11a21dcc4bf87250e6615944cec477162925fe06787330e4b116c40285370e4923462bf8581106627142b3830905fa1f643e081870646074414380ab019e1ccc073845b056a256c2f98110913b231c46842ef8afe0b3c177879112fe2272177c2cf0afe158417282f305de211c3b989ab0b6e16d429e84a30962225a4bfc2cf0afe15842b382850506073c0da877305ea0ba416e88470fb208044d585b7059a0b1c1a28936923711cc2bf85610aca21042b988470bca12a42d9842907ce0e9a485c57f0c1524062bd879091a315fc44ec87d0cf1190629b86408ce70eac22e86730221225e40e8017002a19e2442c77f0a961e1a43fc7ff1093152c41647c38fe2231c57386788df70d0c16681b504151bae2648a0e89ef0eac33543ad8b1202920e2c8490dd613dc0e2858309c616f43e188dd08d20eb401e86fb008201e44bc486b8a6e20fa424c84909ee071427185bd0e122bbc1d68825107a2054384840708ca15d44548843066a1d42424c6eb09ee1f0c2bd883c8f87152c3dec57b10591bb64c3899d01011bae0e284f70dd61b8c27185bd075a23b21a9c26d03ca0d4c15346eb8f0e152c3c646d78d162922331c313096e16ea308c56f088913de1dd877e866b179c1898334877715ec3ff411f8622047a1d6c583082611a41d6823f136a0ede1e38485051f2a3450a8428838b0a3c0e282b3055b15ec3d241c5838a152c5588105021a138c3718a8711d9042e1c0838304b62a4a083c0b9021a2c0456283bb055a042408385ff08ca101c2a5810b037613dc2b988a916062b5c36b82b50632231c3f886eb0d49041e45d810b07de1a7c33186650af213dc1db84730b1e041c2b28a82876f12a43de4107875611741db81070871152e2a4893c8777042408686110a960eec10046eb95ae0ad436b89e115cd152e0ea826705060c043de43bb855a0eec1d68b0101722b14086854b0f2a274c36886cf0d1618ac2b983ef0f52042c2f28ad70bfe29e40c28465080e13dc24c84ec8a9702e456282ad07760eb458082b5066e0b04367862b07de042c2b987d70bca29e42a54611960e02e408686ed158a2c043ee887f0eba21241268253110a1a94463830113c208040848795066e061423287c90dd61f0c29a886b109629244d6854703fe170430886ce90d71a14451886a910b2c043ee840708ca02e45628795021a042444285b1060227841008185066e15e427b80c3151a042c2648a3b1211221643e854a90ff2394553860890932c0405c810d0dda1f742038ac50f2a2124352826b021214d42af86a90d56228c42f886b04020c043f8828510fa1b5c055895309ed21ae3ca833705820ab2424c8c70602) (ReplayFast.packedGroup 6 0x16245814b4385aa2d0a4f2c30105051a0e25a831b0d0616e2458c4ff0e91097e26389e484af15bc458838e8233046423b89c68397072c0fb825704be020208cc47702322b0654c8820957315f43c44a678d52156208ccb4f16ba2ae4264847708a204645038ac1039a0754412868114ce03ac3a88895030e12641908a7a8233160c23b8451017a031c0658119112a2364190869d156e19fa560c477086f2d64132843694cf2b045338b5f904615cc4134b5d8b0611c45ae80bd0196046446c868c96bb11c42c18a07169603ac0f580e4886f160c21b4b5b886e2d662a587f896af15f434e4b558afa1e1a5a9c2d505a21cda5a8c78705ca1d2a5a7c47711d91b7e36f882c967307340ea8018832f065c59c4b4d839a075434e4b4b839a07543464b499146170a59cc18f01011af61ca86bc832f013c0cb812095ef2ac457b82a48aa317042a8854f1359299e1328a67040226a42ba86d11086200c33283ab16712ade0c38ab6964b165c5924b4788ee207a5a2c4b7112d2d0e16c877696830ba439b4b3f85ca1cd259ec1d700312cee18d86f49673132421a48ef91de1e3c175875691f723ec3bb82d30ead28ae515873b0f1d2cde2cb85b4966b15d450f4b338176031435c4b31817603143464b2f850e075458a4b2d818603544ee4b2b89621a9e00680171655064e1e886a680bb067c0c980808043008402e4b2b802a1ac2593c00d002a005c33e4b25860a16d2495c591125529ce25a8a7296432bfc48388f48baf137c2eb4b0b809a2a8409288cf005607da583c555071d2c0e07985551115234e2c885db0b991cee13c88d285b30b6417282d10e752c062ee859115212be625384b70f39119e258846695ef07940404919860e0b22481c4a70b6d23f625884a3112d22c6138891889b3003400a80170d19119e00a800d002e0062224c5dd11f90556136890281af176c2c884d90826119c25488b1089200b42db8501013e055406b444b807a01042254a919522235a558c03d007e0a9237ac1430de92a662bc8834952716dc29e84a70d852a3e5228ab094fb21042ef8834948b17ac2f0883a92bf29144af8846948b17642ef8838948702941644a15905217644134a0184a22a2a4c7c4a90c2d0fe60c58a4306e503ee20980fb0895002e1fc800a930b0fe44c2465d87f21972139c3f904e504361fc810c925b0fe4496498787f22a62085c3f902150cd61fc833484ef0fe413b46ed87f21bb24c0c3f9151d148e1fc852291170fe4445497987f22a4a130c3f904c100361fc800c802b0fe400a47ed87f21fb234bc3f90d2d09661fc8258802f0fe400b490d87f2261a467c3f9119d241e1fc898091f30fe447c48f587f223d2466c3f91199238e1fc897891ab0fe446a408187f20202469c20105a228043eb42f18ee60bc4423416380c608944cc802b02c5206647787d705e21d7240ac8d30ea60b9c39e481387f2263400a800d07a22772407c5b7156616d447984a10e8e14f439a42d98e7a0b6410046a787f2263c353800d13b9054e1838152805b10a4016842a8c2f10a421588e31429118e23084630ff91236246857081d3026c099861701d12026546882c89ff12d425184b10e8d0ff64188a8d104d0fee13682aa87f3204c40c83f907fa0fec40785e5120e202423984fe8fef28a453e867a87f70fec40a43ff899229121fdc3fb0fee0ffa406c5e511750fee40683fb07fa08fc4864af58bce0bec2da4af38bca163a40ec255049e14b429989ac87ff204c40c881d0b220ffa560c31915812bbe0c6825506f12b8e30485408df3066437c4ae183aa2a6a409c57310252b4e1d584348df71bec16443ad854e0eb41524ac1818e0f5a55fc41707292af613383de9537032c14549498b1225224f4c2e513d129fe1808284944f074414548f7861a26c447b83d6933f161453f44ff895213fa4b3c18311fd253e2c0894e92a31de42bd87d2928319bc4a8490d9012241e2bc88128fef152c3fb48f38bca12bc2db487f8af21d9a387c5790f091bfe2bc88248de713e424486df8dbe15ec3c446df8af6221235bc7690a961d8a27cc83d10fe20d21ffc2ef07fe0ff440e85d90b9912262bd878c875315ec3c743718f1e0d662bd883e845b14d441f42218aea06de2b988228017002c1818011040a08841b886b7119e072c0db822d026e0d621b8c303040a08841b882c480170c0c008800b121a081411080170dbe0dc609b81b686ab13bc27c85cc84e70c0c11086b706060044102822106aa09cc0db8137058a0b344678a2706b30fac0b043558606081411081cb04590b0e43488a3149e27341d4899e8493160c4a042218022002c486830300c6088437941b780221adc12f890682a7165c37a410d840a0c0c1398011021a11cc0a9856d0ad20b1c166822102ee072c35b825f15360202086c273040a0c0c086847702a615a416382cd02ee0884102830300221adc37f825f06b206da086c3030022002c48683550de62694139822b05860dc410282c5014a15a409b8489021a16744b385290e1e0aa42838249159a211a124c24915060cbc2b987a88493092432688a312122b34418410d85520432387c35506060044005890d0de6018c12586b68a532ae43e744898d2e12240a7837e86ab0044110870f119e08ec1aa817704be0202283c8390ae620d21b8c41308d2)) (q (ReplayFast.packedGroup 6 0x237403a87150e56145c05586830e221c840c3849902ee1a1c42f89530e59145e28b872b0d06280c3888721059e0c5c0c3849908be2e2438946df8b2e0802341c31904ea280a28bc321065e0ca438b82010b06099444a82a7060229fc141809f036600ac35842758632231c4f341338266145c13a46238b2e2412282c6230a0914a62e085290b85182e2bd88228adb16dc559898d0975064e2cb81e10016160c1368991123204ec0c94405892e10142764529899a153225bc1770e410b9e25b84a70d4d0ac62bc872c83c312dc08cc53f0b7103362bd872c80eb01d406682ef03c2033403a8976819b046403a87ab0fb220ec2d280cd0f220bbc158882908ee033c341886d16fa1f043aa832305aa21040c382e7062e16c43b98ad1086210ac29a8375073215bc32782870d260f0e0e0850c85cf033c14582850ade2c0a158c18d059e0c6418b83010eaa1dcc3e08251030e126419183750caa1a2c0bb8804831b231c4608ae9153619e2076c0bd019619e2066c60b00eb046403a8703031a0b9c1588789019e03b458d8477019a2cba19ec8a3058220da173c075031a20e42ba8820831b01d408c818d05621e2423b8627031e033638180cf163609ac13480cd00310ac603a8b70831b01d43e881190f460cbc41b82b10f12063418b883517221daa158c0750afa208213cc26b017a0a1a0c6c8c715c2230400c40a984a21f9203ac18d00ea02a40cb8528815301d4294818d08d6189a03ac18d00ea02a4067847703c208262b38565165d07862f6886c837f0b3c0af828b10fa231c0ea86b882bf0b3c55689ec81db033c2358413085a10ac07683e5037e056425f848502bd06fe209842d05160a1443e88c703aa159c2258390815301d40c6819716da063403a8197037e02a42bb847710621324158832f100611641e1833d16921d4c06e864d0192249409140a985620cbc23b82cf05ce205440c873b015220c406e833d08b2200a0dfc075023215dc3d441978bda06ea03ac18d00ea11dc3138b6d019e063c2b3856f10da10ac58185b10515063e0678abf16ee105c597415f82be063c2aa8610831f2afc5bb415f801e1bc2086c17309c103b60678129024600ec0268abf01da1d6a03ac18d023209e423b862716fe0cbc158810d00ea057c4f4864d1146242419782b113d2193445182c1105d057e5b086de80eb11dc064896f14e612d40cb84170e3e040c03a818f152a057c0ae804d14ad065e23b80c912de12d447881230ada15bc20b803b009a05fc0cb86bd06e607840fa81bf0c9a07e41048647057a0802086c47704f20b9417182d116d608040868b6116a1189e2aa84130b0208fc453817b09c20f1c251828e87870ac4197875e831b0f0c0c68b5e8787063459a42758c4e0f0a139c5750fad02a6386827316660494091804d032e1ae41018275027202a4166418d970606343e6832f104a23b45c58319062e0b3c3a48acf030e18ca3afc9e9131619320c6c18d081b15e43e9418d97060cbc206818d08be15f43bf83171001063620682cf17060cbc5b381870afa1d7c0c68ab7062e13243b4882f17270944319418d8f0e06343c6475f865e0b3c21988ed156e0c0418b84c7099a08043af880190021d8c3ff8b9184a22e3e29a8a748ebf12640c3832f17121d7c36e803896cf10345b38b8d8af21d3a5b3c31911d91df629a84070ef91036206845f0afa1dfc46388c115c2192a223c57d0efd10365c1832f11da231c4608ae10726103433f8ab70986132434684710b0218442238445050600f458b440d9182231c57385790cf90636206827f16cd023e0c68377011e13b25c5c8c711821a745a68a9a971309444ae88ab06e92e1e5a5828a970b0fdc1fa85c4970704643cf8b818af21e925bfc7a10f32152c3d346f181da1bc259ec18705d20dca588c73906321fc458849ff8e9a27fc3f88b3d05152df64b7856f06c9295e18d83e900cd1a0e0678b78827f0b1c09f82cc821b29cc2cb8307096a16e41f3896f082a043429e83d082b70f9c2a0410d92de1a0c086815b082a0e5429f853d00191d6e134839087ff1dc416b875a867b0ffc14a4039865e117c20381770d0a1a3c34486471146195c33082bd0582170419c83750a2e095419e803914ad05de22f895c827f05dc09f4b7b94fe0b1c14180bd019629060da86ae8c4b032c3124365818e29020adc597060e02ec13a813914460b34103820306ca056c0af8063094e005248dc2750272246c00a4b6789922d9a144c1d70511023604684ec8c23159c30844678946119a014c029074d2de61338a7e86cb05c41b2489384ce224a3c9c53d002a003432540a98ad202a221bc32f06521e4a08cc4370232222c5ba897e96072c54017842c9117271c21bc11916062dd42aa888b09f22b045bc84370dfd2de62bc881e96eb099455f8b7516ed2afe026803b019e0a1c0e68abf16292dde0678125050e187c01e81cd162e0e4421641ab8356049a5bac0bd01d60492581cb0316e71e245b8c57b10692c0e5b8811916062db25b8c119160615ec27c46df8dbe20ba4b7c0c912dd2dbe01e803f00f201ec55883fb06c52db6442878c96d71adc3b74b6985fa075c0e78b15082e168a5b3c45311352d9620387f896c70c143ab468381921a0a5b0c7510a961d0a445c58301e6222a5aec1f9037d2d6617e87709607) (q (ReplayFast.packedGroup 6 0x22e38c8731060226c202bc1d50cfd01261808b58803f07440e681d50cd9000e2c181eb054d00062de8369083e23740008789000601d4167872b0b7a0da402482510aea20e400f831913762b7a024c76b062e15d441c4003800216f41b4841f11ba1e2403a80490aea20e400181c106d21cac02b820f011a0ddc3b0820104a21f9441b4057936217fa024c5bd06d2107c46e80010f121dac0e880750e56231c50e89b113fe041c21b80e880030004021c41f11d900e63458176806b062c05984990295000619e857503be07041b485bd00ea0cec10080350072062c23080490116015c14189b10516159c2b7826b04d22c4405586eb13aa037400080d107261a3422784c30c96170c13f8a48800300d41b485bd00ea15d419e833b040200e402481df0382022c02b89b116220a2c055828304d2062c3a181af05a610f405480430926125c00040a9928205da02bc1df038215d419e833b040200d41b485bd00ea00e4045804900ad022e02487ef102e022c3d480a91006023c16789f304be193424988650c8e228c48b82bd057e170406f8132811f1d4c586828b118e023a045c753161a281c2c182470156023c4f988d90ca2037430e895480731cc4341871113d6061c24c810f0ca900d619d8201067a15d40ef81c106d200e40c58461020e09944d88a070156287c4708035011500e619d8201067a15d41b485bd00ea1b54398871d0a2e09d4388872105aa061c24c845f171229ec1ea87130992131c39d80390e2d023e0478752867715d419d81de867b15d419e81de86ef099c4f2433d8652080419dc26703820a0c1808a1e838b071438a4339865e1ea212fc32913e61934451818b08c2195434585c30fde1c2c27685f90802154442141f985fe29720efc5750b7a0da420f8003143d057e18a8283050a1fc401581cf0d71044e13382ff13a20a0a02dc2cf05d60bb40af805b13d9043e34584b68153038c31f833a811f034435c40038de223b4001808f0306007c05485ff04ca18243b5883704a20ba431940a981d20944174818306e61934451864710ca02a43d1810f0602044a087c2e903060dcc32786350c9a228c3238865021e044e3dc8aaf01c60af44b389d306720afc2e181fd0262077c26986670c61043e2cb826716f20a0c59c80a1106a0b3429a81f9042503a63b58a1d0f72272419e864c81531cec3b5883705d20944364401f86420cbc19487a3040209942cb830115b6007c163408f800623b43a68319011b231c57387f2800723b437884610316000c18b830104020ca404580b3006b126453d83f5098e00d43b1876f12ba09fc1604049893202cc194818b08c201244ad408b860208041948319059e062c4ef8b930ea1015e1808201059e277c18c80a90ea1000e378846111da01d4001810707ae26c4055802b0116051406c809f112a0c8455b84c307ea131c264808d0402023c01ac2d508c2062c24c83d504a22e241ba864d0c9e194432a88a30c52217c30e868b06720534211840500ae01541c685290c0200d4087408f8e761da42aa841a811b0f5c04f88950b0609941558245014602840098597059a224c2938a1d0415022e15a808b011e08041698329020e0f5c0c5825106ea193445189d30119023e5bc8267050600ac463857915b9022e4008ad680071bc40c588ed0006022c190832f0652080456d812b011e02cc24c82510295007e1eb80a1003d023e1338597058e2b6c5bc80a1003e2c3a045c18b08c2022c0598499167a012601880488117062c230808b04020b4c1b9864d0ca2195432388a30c3a1a2c19d890904be023c14683d70156044407482be811f062c16981af15ad022e5bc818b04a2022c1bb408d918e275a045c64d1146231c16089d680931954345818b0225000e476800306420cbc19482010b2e099c56d82c716f2028400f8a1d0eb1007e2c189b116de00ac0da89dc80071bc4476801f0006010e24c818b08c209541bb86510c3a108408a80471029000e37888ed003e124c24b84990092022c000c18b08c201c4021864d0ca2191c451861d170a0cec2e0833913c6151c2a680010005010e0c5846106ee092c40088c715ae00dc04685290da617f43228115155e010c0ec81f700560744506408d8e7e0304068838a81170804133849900e2016e4638a1d0fce0a0a024c5f711d9007e0c58461003e17dc018808b07f6023a018c6510caa1874345808d0229007e02d8201031611843af89c9003e1b7401b86d90dca0f5c47287f101a200c200fc18b0ebe0ddc2308a7b099a131c1fa85f710321a143478687114617f442f85c1022a108c118860d0c060e3400f854d0736012240cc05b0402062c3af89c908c213b4203881580e21d0c57389bc900301c446389b10e761f9e0158a0c8ebf195434581130bef02ac038c8c705160a140ea81d104d619b2001c00300e10fee4f7811487ab133453d405b80b6099c2cb83d5050a231c50e82830eb200ac2fb866d0ed20284051858115b60b34561889287ab099c2cb858307ae26c45b7802b118e18244ee809f0142028c1fd82cd1126149c0dc411388c213b412f864d0c9e1944451885f0c3a0f5201bc035006600dc08943d588c2278c21183d5071a14a202dc26701560a1200dc01b00b5052e174837910e2052a3adc5b70b2e1f9a39dc2650c111c0e45583728de3) (ReplayFast.packedGroup 6 0xc8419782af06720e6c0e28331096e26ec13e8597020a070c00282ad0b060f9a25bc4730c610f9e13682a9014a0b2418283a796d61daa002c25106f20074328861d0009070e3a58b610e9900160588517022a04440e381c3008e1fa4408800510590e6e3ba858316da1e242f285fa867323b4157c5a507360ce20dcc5e5131d064e2c1819304da165c25a8307096e16e416380a5134606e415741c5820a0da415b81970b060e6c0e287890bca17ec0008aba86c709b4341427d8c7a1ff431e845b0ff508a62c088a683972194430419786d2041a014c19706b200a20cbc5770051062626180f98aaa08fa014c5ff09fa041407c878f032e1b242c08469082620fc2de836904ca19740dd88b30ea6060c0e58b2f0aaa03540618843047e1ae42a484c309e2231c0e6894503c628f41908029074e17141f386d30d9e195c316837501d2092c3b88049031208a20e5c2cf05d226c443e8a470ee104264638108832f03e43c78831100620fc42183ab0a92293c434869b0d521b3407489d30ee22874100410990fa035435c40f98bfe13f408285bd06d215cc3c58707021211a42098581032e06ec2aa883d114e08fc31f80f909e2099451e86d90bee25140f181cb143a0d8c03b8964821313f42ff84f9105a04142de8369107a09f43d28a83021227dc160427d88e620f438385bd0b0609941d985f7143a09f406a80c30b4517de1b4876d0a2217da36ec26700b51b660168ac68d93155431f468784ce1a0e17f83de8ccf0c540384189837a062232ec555076d18fe234858101f50ede2348413047e0edc4da463d88ca1174415463983b2213a319c1d1062a189e145828304d219622ffc00116bd17e6017839089fb189c1b485bd0bf217fc03a863d09fa18cc41f44fd89fa17e4313857b0c7118c62f284a90c622bca31ec4fd0bf2189c2bb863986d216f42ff878b00ea15cc3c786338bca12a443686318aca158430b46278c4e0004305462789fa188e00087848bff11e403a45f989fa0336066871489fb17fc2fc85bd06d201d423b80cf0c4e21b40c7856f0856188c27e81288c4f11dc104c0cf0411188e0268b14886f151c2b288a0867310dc19c427d850a09f414345f9800217fc2fc83690f3e0cbc5c58823104a15cc41383170ece2b3c5c745ff8bf200042de87270e2e0cbc3978b1d0e62188c39580850bfd188e2f281bb0e42077c39445f98bf200041b486270c46160c2de88270a8e222a313c0010bf206dc311c47716e917e600085bd0e4e1c8458e87310bf21cac042872f0a961ca2301c0d501861ac22ffc7290a961c822fcc473071517de2a485370ab227c44e545c3923a16241418285118e2ac407b802b13b917062cb830104ce0b1c56d85c105060a144638ab1005602841e645c18e7606e41524551856a18f4001443786420cbc21b8adb04ce165c180837716f20b1c01580a114811536006801713b9151e23c8af28a5312640c38375115605da019c01f0515006e019801a8a2f0adc28b45278b0e2c82263c369098d11262c8844884fb09f45b4418984de29da018c1890061021623486268037021400d451d800e2c2a28bc2e50c7114560058a1289a716245284193860e064a0e5c0110395133616a896683c30c6c0f044c7828a2d0a054c303015112de2cb8918895f067c4ec449786d228aa233c4a908cd117e2bf892a884315fc4d741558b0e055220dc30d118d10161848a2687f7165c57a422b84d208aa014c3e900510d9613289fc84ff0c045b14003830602cc08840018af220f4021857900022cd42f280030b7a22ec41687ff04fe1cb41b287a515061fda1b2c3690b061cec1fd876d0a22080416987e484ff17942de836904fe25343d28a830ace296430483650c9a1db4288874f05d2248a1fdc26506ee29fc0f589c085232d8c14843d58a3a14221cdc2650b060c8419482a7040207ac1bb43938aea20fa1c5c58315e50cf63b1865d0f250ae61678761067a0e2c2db82b90b690e2e2c985950e8d0cf6256894686770b3c19d8b4105210b4616886df0bca0b3c17282e3101d0ae629e84a10e8d0a463ab82b90b2e2c943ad8ab30a7a0a4219dc4af0c450a46250878284ff160c4a640df83ae25ca054c91b0b3e0052001c00306d202a42bc8aec8153051c1b48003020e000459a85e50b062bcc22888bb04ca02a45038b7903d6080415580dd04be0ca416086d10cca29940a540a986d2000c0838583020a000459a85e5117609944e081d903d60ddc100825f065229541d5814a8007000c06f8043028e02a40a581df04bf15e441e41df91320b02054c581015200020a5c579105904ce2ba883081bf037c00180010e2e1cbc390814b03be160439484550265077e57981af8aea1cc20a5c72108a211b4394813387560b0452a86d10522184a087c04f025103a61288a2081bf0ac40008583015311e45798b348117224c1bb8b79014600ac1ca4003865e000c045857d0ee9022e2ba832904020c84136808b0002160c23c82a9054e2bcc06e80f303b220c442185490152200a045c0010e62160c2f282a9054e1c8445d80dd03b21cbc39485490151000e19783210aea000c21b87170f52099c180859716f5000e190808b04ca000a045c57506520c8404582650402160c44a89b1140e0c0415380eb0196078c35c40a988aa0eac21c897b0a29))))) (q (q (q (ReplayFast.packedGroup 6 0x5342ec80f70b6d053604d80af8642000459a896300060b3c2ec8903016e117a04dc003015e026c1338265025704ac100409b80062cd404d83210002258c1678587026b176405a409b815e000c04d812b85aa0c8c39c409b815e0004190857500062cd4095800112c6107c10085d9013502be0008321166a258c09a8323015e0994010c5d90042117a057c00112c60c840a68587015d053600089630f42161405741358afe08040008321166a258c13380af8bb202ba095c9630bb6244400d841d0e960b543db41138ea60ba450e8770809317d426a403188f61082001c0310006012447440b78bb22ad42da851b0f0502d62e785b7090e029655980a50b6902be18c85cf12fa2acc2da84a7014b146c01a409b860215b2024c00112c610cc190841f020a03d42ec857f0002258c19085d10b9e01241008323170101261338adb06020b1c2478ab30a4a00d61e8809a80430c644be85b50a362be200dc319154d000e2ba878f102e1c2c018845708660c8401a889501ba01242cd859907fe27d419283d3014a062c00d87530166000c24c861b0c3a18a442f8651029a108c5008aef0041006e0c58327064a0c8444a80dd04ca15d43f788170e16115c0a2815f0ee22804128864f0ca2195c4b886350c3a006c4aa80ab015e02dc50381c1042207fc15d81fd10ba124c2628482814b15d4190843300020bbc13282a7020a20e444a82650485012608285750642225405280dd04ca000417782a7102e1c2c024818b016a1efc192812b0aea0c8400081050092138c14680a6816b15d419081130fc61d4c3b880030be62802024c26505de0a9c44a883912be02d201ac00105de15d440b870b08ae1ea419580e7006a257c0c5804902571d4c05980030932186c30e862910be1944344814d08462804577884b004101262ba832303f21efa01ac57506461efc13383ff01ce115c2198321083e174426186cb0cf617f4001875305fe06f41448a24806315d41908001083e0414018832300921144230812b12c600d4554838b0f4100d648887a3006a1e22095c831151220e2024c03106460c84000841f020a2cd44b180490f0e1e8407ac2650b0e176444a839b054e02d605a80f480932cd401888e906420c8c02440f79222161455984870975026e00a854c809300044b180350002258c48885850f46062c2ec845f0ba22b5426184dd09d21a3c32b8a010eb20c5c55a85b50a361e7201ac5850bb20ce2018c5750642107c08283ff006211841008049006a1e1c4888788806b012401a841d155100d618082670b0a00d2024c831065220e2018c57507fe00c43c38777064215d43c789110f1216142ec85d109861374024830704fe1cdc50088ab113501262ec8ab50b6a183c3c14031840215d41908105006201244188adb014a1702024c4f104ce15d41ff832100920c042e140498aea0c8441c818b0136012417f8a010ea61944059861d0222037444a409b84ce0b1c44a83d7136203dc01581b50d7100c6133857507fe0c84018883106020b1c2ec845f156a16dc292898d09b100c6133857507fe0c842c28031060200d62ec84da806313c42ba83ff0e16205c3d4883906560cb40c5812b00920bfc50082510ea6194432a80b3093200d430e868b12aa00c4274809b0902141409a412b8aea20e41338321059204ac0fc8a1d0ea61dc4128803489e315d41ff83210652107613388310bb60c0455985b50b6e0b1c28f841c89b70b1c2e885cf156616dc26e8525002e204a20ec4a109b10ffe2c8859d0f7d0fe608280b887cf01dc4ab892115ed0e9e236899e8487255c07ac5df130607ac26d89bf140d029e44a826505de251412180a701ea15c428483cf0a42175a1cdc47b0bdd090e0a28265132e0bbc4a289dd04860dae0ea8a06867322542e884410bdd0a26068828884870344505899713b906f62ce8a9f1446173c163841d048606f42b843298bbe243a172c1fd05790b362cf82cc810b0ffc17589128053116c4474005951623141094001805216f40008005101a021213dc40707f1001600286f3000212dc0144005800200a42de84b7010a00120efc30116f206ce21385b6800b00a400084b7000a13f41b481b30402077c3fd87fd1352062c369865704f61cec3b182d304a20dd213dc107140a1e620efc4b704f60c5c0e888e510fa0a2c06a868d03be1a0213dc4f9074e0b4c29a8251171e050441b41b3896e09f408285bd06d2165c1808267143a21dc55e8377036621f40ea810716722d2c02b866d0c96132420382e907f1000600284fd05ca09ec00088230dfa1f84410818b08ca0ca4412433186320cbe57387f1118e1a72194c4070a920b0436886cf0d1618b45248a5b103a1572172c0050052179445d827b0002207c0ef882485a3165c180826706ee2de42db8ab30b6a2d3425080a1002a0b3628f82cc855f23743c2427b80021fe20e3c4a30f0506ce2c189b107ae2dbc4e081b31659001601484fd0652001410041938c7609ea002c5970b7a0abc002819308d2104c0dc8084838b155407d41c384a2071c28b419391ba188a002c2af065e00040c980050775064e1cd8784800b0abc2cb832f0642041419c839b000a0b3c1b5836d05ca0b4413e81c3096a064c2dc87a10f46101c29584c9116e13aa002c321065e0abc19c839b020a00140c982ac800b) (ReplayFast.packedGroup 6 0x7f43fd805315f620b2116c099030617642de82ef00060da4082879f159e207c0fe822d0f0a02c40da845d0ff106d607381b4845b176421082d108f502662ec8003020a1b243b382e90113000c3fc88bb104605a4410401d82be17642de82ef000a000c08287490e8a1cd439c809904a2062c364874b01ce116c0fe81df02261cdc5008971117a007432a832b065a0a6434584c31492022430041df8bb216440ef842083fb08043b088fe83f302c40738183036b03dc08882990c32130c51c415f800a0ce40a3815f0ee20ba40da415f85da127c095876315fa14c43b641478ea61cd4175853704a22804329862d09821d0a04cc74905721d32029c82108d220aa021c5cf01d21742002c003008600142c885d9065216442ec82bb11f6161c001842108a2014c3b3876f0ec612d415c81bb0b661dac3b4852b080e0eac59485430107117c2e683210485014e2ec859111da12d415c85b30a5609445b98a010662194c316855f080e0eea002c1f9000a14dc116400580b6020c2b585690b3a0804042832506e2062c0698b2f050e11440e081cd03aa094450080050c9e1944329865503fe07f40fd863510de1874316868b042a278c0af89db067615cc2d381470fd219f424d84951492026442e80531475020e19c808311de0dc61b18a010ca618b4128857706d90d8e3bf878b02d32804053c7410ef9020e021805b0672062c15c8587051a16f41b18265015e034c58d8b2f04020214143845108d207040538321120e0dcc041864d0c9e194c323886f0c5a09440af80050b4e07fc0fd8573028e0afc24d849513f605a413d436d8982200a198c77f01af101c12889cf1401010e00180430b22176419480d70eae0b8e2bd876c82a7062c45f40d78006010c2c885d9065216f40a980d70521054e16782e30dea1e1206bc0430bb20cc40a9820101ae0c8c2c885d9096a0db43de80e710c2190c332857b0ffe20f422e8a6481af000c2c885d9065212d419180d70f12062c1b6878704a223fa1b6c4690826185a06bc10501ae1dfc3c3878d01ce218422e83ab0f2d0cc600180430b2217641948003055d0ca64be84b50661010e194833900862b341b843558ae620b20e5c1cb0f0d04ae0958a008087010c0fcc7710ae61db2021c0030086062c1aa882703f2034c1008085100609442328b8911fe12441fe43558006010c0c582eb06e61934327886510de06dc06988610a6e0cee2d384910ae62022021c3230086080219cc50700060ce415c882686730ae41104329960a1ea2193c7bd0f0d0c9628382b98b7a0bbc2ef85fa85230ab43ba421186420a642e780e98986150c3d9409b84a203a44358558811f2b2c3c7405b80062d7a021c2ff04ce1fc431383df1699000e047800112b20004047800300b61f0416b884705aa010c3aa405b811e000402d87550136000a02dc001011e010c047800104ce000c02d8846811f0fe4047411382262cfc3ab411385d20b8c39b40b7890a13d2047c57d011e1764001841f020a02dc089821104020b5415c80308423176400082ef12c6000c20f8105064a083c50e829104210c9616785d90b6a16dc55a84210a8211ec28d8354822700044b18003059e17642da8ab505de107c08982010ec22d4c16a853d05721d1c26e84f482271764000896300060b3c2da85b7156a107c089833b04231e243bf8737037b23243c54113918e099c45d83d513f212ea05bc08f0002258c00182cf0bb216dc25385b5156a02dc29e8579164d02de0478003059e00044b188f308c60bbc08985d90b6e129c4798789016e1dfc3ab818b080e094451941138af2084207bc0e71171023e0de80f700060b3c089808504020b540e8808e8227000c0fc811281ef000c16b82010dba000a021c3190f85000e001800112c100e62be878a8007041405c80028037060c3d48831113a17cc1b940038072010c00d8ab9088e12640c180030e0605da01cc04300020bbc00d81830006107c23180390aea287c27a84c315321264059c8ad06e500e6021801b0306000c2ec83730aea02cc41c8655093200e2059c5751005010e00082ef0bbe2a1402180f700360c942ba8a1f04ca0004177873b028e15e4059818300060da4288883d06de250c1d5864d03b221a428943259512052a07bc10501ee006c0a583251701022e180887701160f542da43258006039c2a8401b87f2006a15dc587060e0a261ab826d0169006e2be801a84ff150c519401b91d22cd400d827f0bb2000c3a689bb166a0dcc32986550c5a1a2c14489df0e861df43a7428980021d3423089bb12c616dc248895d0e8509fe59a801b0bb22cd400082ef0632000c20f808d118e2b9c3f8846109ea192c121c4c304f508464638ae70fe219f200dc001166a176c00d8b8c837b15d42be878e836b2804329862d02bf200c3be883e829b19341b7412b8c82193a07bc5df0aaa0e9a057c26515fd000e000800312c1026e1748a1d0ee50126256853f11bd008652480470091000e2be810501720c84000800306da2cd44b1809b08ae00840578b530e6e1ddc05980f70ace09b43ba80e7085e130c2ec85d0815f02bc010c00301ee099c132812b01ee09941338b350002258c19082010646008209ac7b906461e8a07bcb350002258c00182cf06420bbc09a409b80022cd44b18003059e0c8420f809b0f0e)) (q (ReplayFast.packedGroup 6 0x1bdc2a58708852b15e4383429185221b8c008800f000e2d5a072c8a301c9020e0088007001e1a940008011000e003c33c803f0b22001c008800f0dce020c14a86e2853319d423f8a3e852b15ec38342938cf20d3455840e5858208ca01fc70d0dce00fc01e80e50aee1b8a148c6e7000e0d9457f428985f604b41c1826311a909fe1a0826d058d09f618888d084f701f41f3411d80ba0474465414f829e05a212ac59705f6179c2db4233907a08cc2444247882611ac215423384f6091c1198255061a09ee42185731079095641e82550dfd097e1338b7906ee0d1449b82cd0df5095643e88c70d0208de0ea889e842f130c552420b842e08dc10540a185ee24cc1eb8a1b03aa0284429424f87120e0c1a58984848f097c41242338faa000442281350465090e181816902c108ce397822d8172001203ac419088a135c26e8074836b127c0da412d87120e040cf88d4804b0afc15e812d025e1f12004cb15085a002401242118b2224520fec26b01862cba0fcc59915e2173a07fc09f01fd005e08b809f142d00561e88017001a00541c883950851078629d821507b614320efc003000a20a40dd8832839715242128558838f0c8414a416b899604b421d888702d50716073866a83871e540838a04837306e400e4025804a02220dcc40d0f9a033c09a843700e906d629b82f50b4d06ce17d8b368327128c59541898a8a143a0b4c30312f2080c1a14153830e0ba41bc414d800220a40018732829315cc3eb413588ee1082098c1eb055504962d5890a822b15842a3859100e9044e1e383cf0a8103d62cb85b6815f1f742da4089916a0492042c0850fae1d7416f87ac8107099457f89dc809302e400d8b1e803b2c243eb4005803617642de82ef000a0da40448b3b015e007415c81bb137609f402482d90f7a2dc404780b101ea12442bd85d90b7a0bbc41e87ff0756020c4ae854311221a1207ac5d911be15ec2ec85bd05de20f43ff8673010603744e1807700fa0d7457b408f8af61d3a024c591060a0a2200ec01b000a02242de85d9167602bc08286c906d2023c16c80b70092007410082ef0f7a03d422d81f9055903d64dd80210e7101262ec85910b7a0bbc239804910b614f40dc841504ed023e2de85d9167616441778305164a223455a85b70a7a26ec2518aab09fe119c04784d8815f022405b85bd0bb22cec17780af0dc21dec39b84c703060ae40dd878b0f1a1e243bf827d0f0e0eac04184070a862ca451a850f0a6614b412782550d3e28ec36b40b78bb216440e88317084206cc14540af8bb216441828a1d164a2ad42db853d038d023e058845b0369022600188ed0bb216442de82ef062e2ad42da85b70a7a1b0c25080b680b70c6c0f08a930b6900de2b988108043039c044401d8e9a02c44dd85bd05de00743d1882b04fa06d200dc021003500c6177858e804315dc1ac401d8aee257a00dc05b0b7a0bbc0028003020a006c15c80210ce200741008247011e044c31980d501861ae400c867f0c96051c33e401d820a2874057878f0f12007439b40218b7a0bbc23484130376112c2aa823f0b92172c4a28031011d006e02d8005003600841008169006e125c15c8152806f02ac0018633037e0ae401b87a90ea620c419180f4806f09f44dd803703260c8c1b9864d0caa2194323868b10c20afc3a587fb02922572071c469038900860028a1d011d0076176814c8037016c2de80050006006c0108005143a2b3200dc5bd05de000c38687a90f1e074450e86330572007410087531072200c16a84650036062413d4021840227b40b482b902a618cc13e89bb13da008401bc7a3026a22fc415402183260c8c01b83730c9a194432a88650c8e1874345886101c60a4c15f82bd022a276c3a587fb046604c401041938e721e640a387a482a71dd43c487870646054a0b4c1050d91057e1078666829b1e2c0a3877e8227074450340f590c2219c4ad40af8b3a09b41ab81550606290a04cc5311045022619188bc803b0c8419182010b3a0bf41338973134a2cb2002c005003a177c2ec80f5029a17642de809900a7257c2b98a7c806309945968b2e803b0224018801d0b0e001408282b90ce209f40af8591015e044c02987350ed21dbc3b6876b0ec61d5c1d584070162020c2a18b29147e143c28581930d41020e2c8808280a726ec2c3825102d22dcc50083630ca6070c31680530ffd05a63a7874d02d21d0a057c5910b0e0ae42de8265015e2cb45038b1b03d615c40ba83d510c6292c29084df0b9905363b8876d0ed61d8c17681478a622bf204cc2e904a22804329862d013220fc29a836c81330ba404c40f5828e1d32044c1bb0063000c002801d0112207c412874903061d9c1748587020a016c2c880310842114412887f911da0eac13280f506420dbc326893b10d2213c28781d90a860aac46980dd098610ea044c00500061d243b382e900b617640444099893e04aa029c40708ca1134519401d800a057c00e8183013208b40298113052202640c185d90b7a0bbc0a687690eae02c40da845d0ec505361938251030617642de82ef0b22053405881b508ba0eea0a6c77f0f1a08440e5814c80a717642de82ef0b2212dc0ef842108a2014c3ac87990f421e9c3d182510756101c13f8a3480a71d84100832300a622fc3b4405384020c8c3b0800304a2) (q (ReplayFast.packedGroup 6 0xbd41778afd06e70dc42c7434b908220141b4853506960fc43be86ab0d2615e441482e5019e11dc2d8842b086215bc1cc83c3050d0d2e420857312bd0d2618587f0868b0c34145433b8cb60cea041c591010500de000862f05de00da002c00104a200143b943438756184a01bc38b0b1d009601b8024866700dc199433b806e19a2176c0370c190bae00087ca851f122c246407385d6031c03980c101a20a3c35242eb818e01cc063800301a20304358828f862a231a039c71300061d72035c30d0bba24a41c0838304b601cc4e185d2806f01ac01b8816816f033c23b80091606281a037c413051d01b62c083730b1d01ae119806d0f9201ac2c085e70b1e06ec3fa881108a20d2a036c06b0002206c2ec822d129e1c8a035c80b046601ac408833b0d3e1994036880710d21aa41a2878107ea0fdc3fa854b103616442ec80b7026a1d94391877d0f661f243cd830d05d901b61fa83f308a610d2035c2eb04660f041df83bd00de01b4035834308a20dc43fa8807069227ea1a1c3450f021f241b1858f0ac2249c1c888110af2201a175c00105de0dbc2c7838b06e20d0a0c0c3910b6d009616e802482d706040b5412b85d604aa00dc197003505be232816e84f70d7413d422d820a08b21f8c4e30bd9069e27181a687cf138c25f43df89c612ea1edc4e309710f4e271847a87a3138c20741a989c606a21e6c4e309c10f2e27184de878b138c25e40198a0600621ddc501003106860d08018834b069400c4195832a00621dbc4a100310ece27d80188347068c00c43af88de00621d3c4f300310e7e2568018873712ac00c439789de00621cac47500310e462548018871711e400c437d8bd600621b9c46d00310dc62398018833b067400c436f8bca00621b6c5df00310d8e2f4801886870d0c391434b900e0d261fb83f307e20e7c51f43458af620421a1c003100d0cee1f983f70a1d0ce62a582328387160c2c081c30f9d037e06a80de84531174529422585f208a4112429585f2064414a829115450cd62f0834d070d079e12281e6823701740f2811b1195067e18d842a821f067c087433184ce063a196c265119612bc02e81db12d6048210cc2290522086409b824285cb23040678477050a0a2c2b78269064a10b2086c04d025102362c183b2803320d42b980190fa200044af82ef10762b04436822d0e550066086808d16e21e2441c830d0bce0b942c785670ac216d4559841b0c12006457242e59582043421382e4821b02345b8878910720c342f382110b6e15ac2b485610b2a230c141832d021a21f459c410d8056179c2c780d9013e07cc23d800f021a2a92196c83916e21e2418685e70b6e20d42b0858f08ee15e4410408d96e21e2441c830d01190b965b8878910720c34142828b04d62ce200cc87d00322ce444f42cd84b60b32012c2e500490bee0278126859315942b7805d033e0d2403d404380860b22096c2fb02590cae0ed838686530df416c832781de0a9215bc0ef00810a660738916849f0adc00242478ef22a043c4423988d208fc540813f14d605ec1db84e105321214067824682df011c4b6413f8b0211a42aa88a6812b0e0c11c816f012a0102009c013040a002c09f4007800e093a144c00705110476003811c829f001c0a740a1800e0282121c007048505a60038168864b001c2fc412d800e04b2045c00701150c7e00386d88637001c58d4305800e1af2181c00716010176003805c85db001c54842df800e2cb216cc00713090b4600385a2859b001c49642c7800e261a085c00702150afe00383348573001c58b42ad800e1bb2155c00713010a660038a86852f001c2914295800e25e2130c00704c10a4e00386ee8523001c34b4259800e0f2a11ec007079904f6003813c8453001c12c41dd800e0f120edc0071219071600388ce81eb001c4834081800e23e203dc00711e901e6003823c80e7001c4974043800e2352020c0070101009616e8024807f095c0798aa0807b11c4269858e807700ec00080050cf100ee003803b0d720da41ca8397056a1a8c1b28001145e19e201dc105000219e405c85a50002006c33c4011860203d2007c30d0711001e0078007002200ec35882b90d4a00fc01e867905de29a201fc011001e001c01d82950032192c33e8233007e0a3403d807900e6010402185bd0a961a3453c831e8087162c2c68011001e001c01d86b105721a9414a80190c9611942038233007e19e405c82ad052608a434680e7052e0eac1558043081207740ed81c50d720c841a386190cbe11241008a530cfe01140c2889d02d602b41d7403b8022001c00782950032192c20382330cfa01ec03c80730076114423884770b1a162c34688830a960eac1cf8291053219e201dc011000e003c14a807b00f201cc01e867914d6108401d86b90aea220a01ec011000e003c3258233052a006403c8041007a16f42a582bf0d1908a6020803d08d208a215fc58111c50a5615f807300f601e4239829511050afe0088007001e19f41498631035715cc35c403b80f201cc01d803d08ee23c40d542b98022001c00780010cf200fc146819700090ab62c8870d055715cc38342938022003c00382950d390a464b185750e19020e2ee8926807f1b9c2c186e70022001c0078083052600fc14880830dce0044003800f0bce297c0dd80190e02) (ReplayFast.packedGroup 6 0x2a209dc37d0b1a03c40ec81e5007e01740628137099208cc2a589cd0d9e18ac0544139952e0b6209bc5e706aa20c2062c0f305f60312091c05d021e0adc09140f1865207dc03dc04f03b600fc2c1807a8177269c41940a9934e201204bc485079500fe01f809703ee046c14f829d070e163409340978ace07bc163403f8ace00fc0f682c6807f013c0ed811b070e09c4137804d007e0cd433c403f84e209bc026864b0466025c3468471007d025e2a4893d06f901d63c58577107d018e0fb811b009e0caa030c25b00b9010e473804280bf0d8c05d404390fa19fc0eb889e8047229c43d807501e1002e00289008013169416d82f305e21f043aa800b00120f241e78207015219e403081d30449002617c8009043205440a78023112e168409d824300be018414980428047002c0318161027204dc33c802b02c6008c117820307c6025c02041518012002c28a816902a204e414a81d30cf10026004884712ea12cc252889682871f644d5814304fa23f42db40839182189447386788013129c5a24005908200243998083000620a40028167140e2ba418d82330142211c39d877302da0b3c13282ef100a07f4128853508d20dc4260814110661aa419083ab031b21a44e282a682cf001405088470e761dcc00487330106000c414816d059e0354061803b05de02344a2880503760c8412885350282257a050c5731081020e3ec8a0f0fb200140c6884701060bdc050856112660f5c0b3809f15d10286002826506820bdc004893904fe0eb40f280a0831b1f640c689c681770ef415540838eaa1f6454e80bb151e020c088c575001d03162c481db13120ab205dc00501761dcc0e88309136102ee00481110e650016004873312c220a405d80c5000a1f64507816d0eaa0b3c1848773151e044629b8afd100900160048733032e067c4b088290f5607040b68833059e00843e0868704ce28743aa8773022200141bc411180121ccc3d589611052070441980e7100a11740b682cf033e0314327865110de187408880ab06362cbc1b8849f108214e42d3419f92c220a40048733038a1d540698a0f0fb2062c1cd8371033d071605d80090e66060c0c2837d0fb1031642380090e662584414818d158a1f643d5816d018a0c643e087550646256c326886510c220cc0e0c2ef01c50636186816d90fa231c574889f0cf103161808aeb06ed02ee4b088290f56002439982ef037608cc2c78805106611441b8884101ce020c3ec8ac50686190c359877d0ee6287443c87c081070bbc2c78083108e050c186892710fa109c57483448107283c3aa82ef1082163c1b8880500121ccc17a81470ee6287454e4009938e033c18d800903aa2672004c0cf050e159c0c68009108e0c5c18687730fb20d2c4364009819e0a1c2d2831b04f209a433c804d0ace281c2aa800910da02dc11c83f080130e54215800902520e9c3084055817a03ac1964037818a02ec33c4027872216ca012c26f04e219e2007c0370f9a0884413830d001e1ed40b6807e801f009c01b87cd0442209c1868823001e0092013c0370f9a0884413830d065e20a40e28a6b01060a5c1d98388804b08cc01387670a6a01541258381064200945b28086804b015412583810642009c3b38253065e1d2411985350dfa1f84036881f03821a4428687f907420fbc01286490d41070643483ef0ff1021e48f88a5058101561198549004e1d9c197874905ba14d437e87e1010e156c35486b50d56228c31b8693042608540f081ff03f601540e440878466009c3b38535010e1a54350850d149e0ec43fc4087846615240138767065e1d2416e85350dfa1f8431b8213042a07fc0fd83d9010e070445181c9839226b44e641c98dfa1f8403682ab103e0c8426785c68383152429a8a66801f00dc3e68221104e0c341978749104608cc01387670a6a1bf43f081c103920a0c2b3856b0b1e249c2da8ab30a821fe41e7851b07be01b415583b3072e207c190800f0b9a0eac1258829149e152435088690c921aa4012840b0ab500de00088290782208c01b800105de20a401387670b1e11441c587f90efa101c35a86b30cae1a2c11088270286082c10885b5156612442a084e50a3628c2105c0270ece1ed4169882904a20e640d9c369028a061c18e83751492050c3ef403780020bbc01387670a6a06cc18082ff104e1d2410587270b1e00dc2288b650d81082e000822d105106ce0008829045a2e2c393416d804e209c2cb81b304be249a03fc26707020e0c16c807f02da167c1628933118e082a1dec1db034a001a155c3810706065416c41c59052009c0e28826844f0d4416c41c58286020c4948ab3012315041e783de810306540d2829101020e02013c1c5105200043e6825d038a20a400087cd0612009c1c0838903a20242106c30914360aaa0e2c02716be039618b85ae812308bc113809100b705c41de4027836e209c1e187270a7e14f436183170b2a16dc1db848511ca009c34e826b0c11009e472805b0e92061418b85b7092228743da81d713622384145879f0ace009c07288290ba2071411687cc838b09841a781c50419039619b87f90c42039434243c3904e0c5c47283c287e70c241e1c62511821a721e0c22d0e4d0efe0ca81a500810ef6120804087330c643a442eb876e0e7c17540f181e20f3217ac8050a6e)))) (q (q (ReplayFast.packedGroup 6 0x137411f401383a200543eb81b90e360fc42bf80130402016c39e806581a6057a02dc7c705c2011e0a387d28027099c17e897301be167416f8205027a004a01fc1470f8d00ce0dc871a803f0b9443e86b100761a9200ac20f0612239c019837d007e21f400f887d083e0a2c3138014807f0c2447383c5069226e40234033861200fc019805b078a0ecc2c7856710ad016e18488e7033a0d240ab828b03ae011a019c309041e107c43e8069061200fc019838110fa239c107810b01aa00540d2805b003e0192085c30910fa239c145828503ae159c0ee825907ce0dca019c309052206540c8887d11ce083c019801581aa109c00a404783ba09641ed403f8612134201bc3370579002e005878b159a00da005c03f0f22002c38a8233110a11c409b400b807e1e443bf840700021de4023873700161e3c42a83130466042c19080870a5616d433186ba8017002c2ba8784808f002c3c281bd0efd002e0238469001606ea023c03f16da1e4201fc03f0e2a04dc01f8b4f0e2900fe01f8a6b023900fe01f837111d500fe3bf878b0466011c12584510af21e1423487870756049c321869f0a1e150c3c3811d0bc2041405c803f0eea039c09c817f038e0e1a09cc0e70272130c0e385d28273178c524413382e60e1a01fc5e1066a266c01f41278f0e04742f081050afe03143ba827b14320cd44cd803f14c20f2a062c0e70685011e08e840708a21e2c02381270f1e03144764047823a17843c58233080e1dec37086a90d5a24ec43486610af21e140dd878714a60eac4278047076a06242878235073a28ec56940c588d20312093c531098103162f0857f0b7a1644093855b0a8603141e383cf0946292c2a08311042104761168778806f00dc1b8870e806f1e3c09c878b00160004119858f048e15942b08132801700dc3c5800b026e1c5409d87790bc2047209dc00b0b4a0da411683f0806f0df41b680370ef104ce09985730f1d04de3c58acd0f1e002c09b813988421e4209bc0010ef2253c00485650ac208cc099c78b110a02a4387400b8f1e176442a8001001504763c885310aea1e14119877f14b62214354858108260b0a02ec11d00ba0d3c12d8380811f015c1858ae70692231c33e81ab06162b9c463834903ba08f433e85e7011e249c2dd856b15c5023e18584b50af20cba02bc74f011e015c098c5730ea5015e3a783690bce106c4f08057025315e4007408f811e1cda093c52b0a6a16d4091c31100c504862bc874880af21f402b889f0cfd04761c182270711046e1818117800a25fa07ec38d06760e8a079c301030103c6276847d09d503be135823c81db094c0d640db9592003c157405580aa20b2062c5cd0b9e0d441e5406180c20a2205dc1810b7615a42c9815b0851025604a83808123104c20b856504ca0ae414380cf0ce20b7a034c01f0c4d018e3b680630ae61dc2031c06900c61db41718757061a106c038887f10fa0354336406380c61d7203dc25507f60fac04840698e261db403d877300d215cc302407b84661db42aa80010eba01ec43f837d07161db443685650ac215cc3b880a98722185a03dc5490ec6101c35b858108e200243b885310aea1d9c52685be80d315fc3b6886d10fd018e000822d0ee5013e2a781ff0a32192415e403f869a235c2e9859b079500f61d585491112171a017c02f03e100ae0158471005601ec01f804f005616240b880630aaa0e3c20c803d0799013e01f802b01e6049c550804f04ae09240f280a880c700fc01580f3075e018c12b824903ca01a4054c04102fa01ee2aa899280d3013c0d0812680c700ac1d7803f0b1203cc550851d03420a74466403f805611c44a4856f160d00de0008790805720b42bd85790f0e207c5a38b74804b0e2c1b6858e800f001c01287f914c6179c4574025800e2202004c5e70b1d001e00380f31196009402e8062800f00240778007023a08cc16c8335071611dc01f800702962d1a003c009000e08cc01b802b03460b2408b85ef160617842f3803f0266207a01fc0550af200fa02ac54b108100de0fa80068057002407782d9000e08cc094802b03b60dfc02a82810b060cd44a28037017500ae03d8129001203bc16c8233066a00ac06480c7057e271c05480748057002407782d9066a001c01580eb017607440e681dd00d102ee003802b001203ac11980db14c6179c03a80a90ae6211a054c54b0ae620c2034c3d100d2175200ac23d04b207741f3801480f7002402a82a306fa163a02ac37d01890026465805d004a049c012847700120e2a012c00703d2013c0ed82a48013232c02e8121000e232c02e80250466002440f803f8a9620a2012c1f306690026003802b0b062364004802502610026119854b001100de01b854b16610026003802b0d1a01545aa4007846602a4076800703b2078c004807b024e0484055803f10ea03c45988b470e960e2c05d882d01fa1a62078c00901da01ec031c471024d00fe076800900f6049c01f838a8013001c0f2800901e1001e00480ed000e018c16c837b064d03c607782a1126a010201fc0a9001200fc119858310da2d6c4e340ed80c2046a062c139070d02a6004803f0a4e0d3449a40098bc2163407881d903c60794091803f00ba031409b823306d204ec54789ab01da00dc42387910eaa2104004849f0a62169c35f8869109e) (q (ReplayFast.packedGroup 6 0x12140cf8486803f0034088801b803e003400d803303021764021801f003600cc0c085d9001a2d7c00f801b006606042ec8575007f004c06380ab00a21d4c24c8187107e200c0bb866f12a5006e01f801f001a037c2f38167008e05a4460801a808f0034021c1af0e4d00fe00f8013001a032c39380a7035d007e02480470006004c021801f01a200fa025c73d11921f1a024c04700061f4c2f38392808f00340098043003e03443a4812d00a2011c1b480df12622b2404c820105c22bf43fc4043801a09ac0218029008f04143e6822d02e5010e021810500ca09ac01440438006004c060803f80a215d401f840711521cf42f38752807f1f1c2f388028053049c01a401f820a004c00680d901ea059c32c80730bce006e2ba86b880270584009401580ca208a009c01500e2004c0358392802b004c00688228027004c000800d0af2003c1108a14802700343e6808100e1003600680df00261f1c009800d01be03d439e803300d61f5c167804700a1003603880c301aa004c00688c70d4900360b5800d002a01ac08e801f01aa04b4145400d802a004c035814305ca107c02885e702c6047443e81bb0036124425a84a3096222c40c9800d09b20614264845b00521a1401f842702c100fe2f786af01ce28e200dc015002601ac0a180510bce047443e81bb05ca05444938155060a04e42b585610096165434680d302a6132422d8043029e0cf40c283811366292200ac127016a107c0288201007e006c06f8015006a189c43e82e50516010c2b780d50c06061418f86790d720d942288469093e0cdc53d84c90d19006e100803f0026014401982010fb2070c0dc801b04ca06743ca8a0501c61f3a00dc03304021f640e1801b050d00fe009805104d2057c01a87d700661cf40c4803f00d100d606f82828027000400980048037035406182d08027000417780350ade09a4135804902ae004c03585d901ca084455a84a302960032009c013006a099400d4013806a09a4135800105de15bc024815701aa0144009858d1459012602880cf05ca21b423b806b015d00d600082ef00a200d408580130092033c23b8149017e04bc218404980020bbc01a804882170004177886d006a01440d080f50216163a0d0c07100020bbc43680d50186231c0ab410b88a208b439887110e5a042c390403580d616442ec80e504222ad4251814b0069006e00082ef10da006a0cfc7af0b99006e00d8b1e82af00ec3584149819e0a1a07fc1970f3200843fd40af802610aa040c06b04e50146040805106da15fc1b9858f001e0e2c2bc80648143003c0888a1e80cb01943e9408180a20db406f808102ad014605080af00a20582057c0a101fe067c3ec80af0291067e03480df02ce067c142828b04d604b433e419f8142014606f8127055604ec1c483bf00a209140fb41638b26058a07fc00105de0dcc2c7838b029902be035833f05d6164c0a580ae81430df41b780a101fe1f5a050c36f00020284423419d820e00ca0c4c2d7162506060008004825f04bc1924173829a1f3207fc37d015b15cc034401781fe005c221843f08822842031c0ad00c5005600a80628177083c05d4113841e044a0b6c20f0365020604080628287050c03140e581ca018a0b5c20d00c5046608c80628087010c03140838106018a0b4c3f300c5059e473806282c709f40314085841e02120b0c40500c5057e1158062823f047c031415b8c12018a0abc26100c505563f6806282a7238403141519296018a0a7c21d00c5052e29e8062827b083c2a0413b84ba018a033c20f00cd04e629f8062826f083c18e412f839e018a096c1d700c5049e0e8806281eb0c5403140df8612018a056c30f0df1027609780ad013a19ec21c40b9866605ac1764019871600641dd83e1082102d650e806280c3018409640b3801e1e1203dc30104ce004455985b5131a268c5934077926201ec1fd825503ae14fc10d813d07bd012e396807700c6012c38b85970e3216443998337019a14d41198087080e1c8203bc7eb0a7e09744a587eb0a7e0c442cb8593019a16a417383ed133221cc03b807d0482069c1c240a78bb2179c39980010e3501ae18b8062809704ec39985910bb202d41ae804b0b9a270c05385b4809704ec39980b506be03d419080cd0bb2037c396806b084216440598671012e0f2c1e982110b660f1c08983d5043e088c1e88b3b051e06a4138804b0d6102ce26180cd0e6602e42ec806b0e361084228859103761c9c2bd87150e7604e409387610e22061c05940df8b220d5c136815506a60aec09b8994814f033409d873301721cb4035871b0e420b3c2bd87150e7604e403180a701bd02d609d87330bb21cb405a8b2280d70d340358b2282770334000871b001208cc39687210a961ca423489a082730c6413a83d6816b099415489570b22033405a85d1063204de0bd85910ba2173c2a989c307920f3c0fc85b307be104c1e540cd819a1c6c00082ef06de0ac41b98726819b1cb40668371134103361b780cd026e16dc2b08008826f1cb41c889a0819b0c340664127892212644be8710823b2394031410b880e14c436040df84a228040a98710816f157c118855680d3210400087d28027004c031406580061cb202dc58105de00043e7401383a2004c1168065163e11dc06789690aaa0c6c1f280b707ce) (ReplayFast.packedGroup 6 0x28dc02587bb06461b244168251127e218206dc08506d201ac06d831b0c3e267206dc36900d6021411080c681af07540e6867c818f20fc06c8284818b016c2da408584d209ac33e836900d6075414580d9107e08841b4806b005a1cb4134826b0cfa11dc00fc1d50516007c0718a2c80d7031c01d801480bb029c04a80bc80671004019402d818a0014016805d0002014a02ec02d06d2000c033856706e500b602e80c504ce0da4042802d092209940cb806b032e04ac50086530c5a1df4401406b825620fa02ec0c504ce0804016826506d2000c03380df01b6017400081970f4a016c07d405d818a099c10083690006019c01680df0722099402e802f85aa065c50086530c5a1df407d8798805b0314132810504d209ac0ab83690006019c01282670ade00b4017800100b600141008369010a065c0018067151a0dc4035818b0a6e035a07dc08104a2133206dc005018900be0628005018a09a41b4800300ce0094082826b02ae099c132856f005a00bc0358537010a065c1008a8d06e2062c06bc0d701fd01ae1b480850006019c3df87a9107e200c191853504a205041b8402f820a0314134826b02ae0da40018067004a1b6c1d2826504ce15ac2b385b30b6e000403580db027a146c064817d06c208ec122802e81b715ac2b380bd0a3604f2062c061001502fe17b8108815f037c06d85b6815b0b3c0df806f918e0092020c0af015a010202cc095014e02fa019c53b093a01641ce83dc80630954018401d803a00c64a88031081a019c019836f0f8e08cc2a587cf08d201ba019c7c7006606e4018840d00ce08cc2aa80c50f9e152c1f7837100fe1a842f787ad0c8a1e540ce8298818b160423485ef01f500c6206806700620dc44d58007037616ac17787d3018a19c42bd800b00e2099416f8571050e0f5428481eb149614840ba80e987960322062c233081a019c003871b135606ec3e782ef0f8e11742d58795020e03a406283210c862182018c9ab006103a605f80e9017904361b7837280df103403387c70a961f3c07c813f02f6032c1e384a300dd042e06487af017d040e31c82a681eb051409b40f3828a069a072c14507bd005e0c8801681c7056400b40d181a2005a070c19b002d037e25a801681b70c1c00b40d98632005a069c313002d033e18580168183030400b40c7818e005a065c5bd079903262e68116817f174408b40bd8b9e045a05ac5d3022d02ce1ad8116815f0d4408b40ad869e045a055c347022d029e1a6811681430d5c08b409d8bba045a04cc5e1022d02562c381168123167408b401984a20062045c5970115023e070809c80430ad4010408986362cba041c41703f9020600081de80ff165c079407785ee01fa028c3b700a101ce06a836a80e315a40484007826a001a036c049159101a6536800680cf01243e6406388b22572030c001049e045a02ec00100b7176408b40578962046202ac2650c0e0254154405186c61654493404d82ee1ffa025c2ff002d012600088230c1602cc2b98a14808f079c0fb403f807e045c2f0805c8087030c06a868c8027004c3eb401b8036001a01fc5bd000d00ee06980168033045c16786b50d66195c345816c800f00642bc800680330064238803b071500660038575107e006403485e7129e00ee0238232803301a441f836f000e045c0d185ef129e08cc03082010ffe1e94416833708aa00f4261801906ce24d2011c8030a9620c2003c03b022e000406d803b022e000423b80070fae08cc2aa81150f8e00fc021854b00461f3a01fc47706de29bc0544007822e00ec003803f08ee002411985610aca179c4a780a90af6011e02a87fe807f045c01d8359000f11dc00081050016001401982e5007e011c18682010466001c3d4883f066e14d40438407100500ee08b803b08ee11c41c587f906722d1a01dc0ad007615dc023c37d001602cc104886c807700ec0db404380021f1c2a5805a8077045c000803b161100fe17b82e48077045c2b9803b007e14dc0028acc807f00fc2d382cf0aee0b94005403f84661b143168a5b0ffd00ee0038491093e00ec05f8017019206645388a8d021e0224081871f009a05e40ae806307d2019a01dc491093e10c40648016806b0bbc1b9402986fa01b2013c363004d009606780c301aa00ec301401f8196043200dc57f0049005e02b873d0002005c3a78755045a1c4409a8130802f04843a740138e62000c413400d8e42000c3fc4005800a003400d8128800b0014396801f002e004c13580df02ce032c33e4017800a007c06f8167002600d4096872d017a19f2002c01b003e037c002813b071100160028051001a007c02380df0026059c021803f00ee080400d800f0e86126401481050b1e0f4c230817f009223dc00b864b0f3204b419b803514f615bc10b4049808e09ac0ad4047803600340504043803e006c0218051001a003c464808e8053007c2b380288087003400d800f0ffe0144009801f01be059c21e8499030a00143108685114615d441f823305820c8408f4005803e05ac002403f8692282200fc00d0036003c00f805100661f4c00980730095007e000800d0036003c0098073003e010c01f806b0106004c05e80cb001a0144035811d156a084412c83de8087007c00082ef001a006c0078003029a1cc4072806b156a1644108814b0d4e))) (q (ReplayFast.packedGroup 6 0x8cc07c80f5004e20c2009c57900ce0b9423b833101e9001e0058003006a0ba40088187001216ac003853504a2003403382ef00b606ec2c7808b08a2080400a802500ba0c6c0098721005a03fc143857103d6218c0ba83cf0a4203a200ac20105de0234463802f0e42004e00c877c801b107c374800c800f014c00340038026007400580d9003e005400180670076017200ac0d91406231c00a401f81b2002417280468027007401a8011001214d4128800b00420bbc00f8013007602b42b987310f52200c016877d011205043548469064221a441881030465004e033857500250086005801d00120044024801f00760a3436480ad00ba012c10085730e6220c40c5802080bb280c0168284803f002c024803b063611dc4ce801f031d014e2bc80088017002c0044007800e019a026c5ab018900d60048005001500c655985b5009a16da00ac0c10061004601a801500120044186800a8023291400880410b5629141c18053016a0e9c2db405982c609da02acab304ed0056004803500a200540b2405387060e040ca8078801715ec00540518ae60022027c06f07ad00d602480530069012600480478af2019a01ec3710bdd00e60668730806303440ab402784da021406e84f6802b291401a4009802a002403a4015802a1f4c00080090f160184396805b05de00e44368822802b179c01382330092044c00a8039104606ec41680310b5a00f43d287ff0a96016402e83cb00fa270a01ec0090f1600c400a803d0e5a034c0c280b10072208c0dd882d04660acc07386730ffd00c601c8823037620b400a823300621e9408d854b0ffd00c601c8823037620b400a803d0e5a00243c582b300621eec0238a050b55011e00a803d0e5a00e441180270092044c2db8ab30922037c0238b268063005401e872d0072208c0dd882d08b6009c024811306d200243c580310b2e02bc1f580b1030a2c9c07b851f06420e0c1c082cd058900560248027001223b400a837106e616b42b280a88093009c0048123029604e459389b711d900f6004878b000e236a013c03d0b260f3c1e485b50b66034c013806901ca006a013c00911da1cb401e85930b6612442da80d3004e011e3ff818500121e2c0588593079e101c2328233037620b42a580470ce60acc3d28059098613dc34284e6808f20b406e80e70f4a029c02c82a5079607bc099403d807a2c9c01c8823096216cc2b085ab0ffe08cc08681bb109100e60048038807f1214085403d8b2a00243c585b30946236a015c0a7012a0152008c1a50f610026004883f00221f4c002803d00560b3c067803f00d20194396403d807a0014004883f0a6e00443e98029105a08cc3ff83ab039600443e9837d05de0dcc01f403d800a002441f853700221f4c3f48705049a094c01582cf05ee033c3dd803f00d21cb4032802906fa0dcc1b8882d046617bc3ff82ef0f4a117419b8087007a100c02784ce807f0024110883e8057002441f88c70056035c33e828b01aa0882015c009107e21f4080400980221f4c18685e70056012401f805f04960e041c4817101e6106c049804701ae09ac43e88c300a2028c04f85610b56165400480cb0aaa113c1e940479362011a02fc0110fa60c3420d805f10fa035c33e80d50689017e00887d30bce08cc01f872d009200ac00780510b56152416587fe80a3179c1868005124e16d4559804d8226039201fc0110fa60c3401f404980221f4c186804904d609a421e8ad90cf9012600887d3061a230c14180c101ad00ae00887d3005220b42f38005061a0054007801b0e5a01440248321009a08cc02f87ff0f4a28a444386cd00560b04092402b8bce0e7c59382c10b260bbc052802a809b00443e980490642179c18680510ace15ac00489270b6a2acc1d9852b164e0e2428d824b005629d41194049861a179c155402b8bce0bbc0648397001100561c88371017500460028251000201ac174802b00921cb40c1819706f2193c43780150022020200ac05b00a606d441f4011800201ac002825100921cb401587a5099a08040488433032e00b41b4801505de0134180807f00f600444db80b3012e0294064404d85d2060c12883790ca618b4326886505de026c2a180bd06422182024c02b0f4a0014128800100d60ba400d804d105a018c00385ab00b601243ff852906420c8c03d820080c7061c41f849f036a1b1c34580630ffd013600d8251129e016c41f8537036a1b1431684c10ffd00ae0358005009a20b4015800105d20da439680150376016c029883f00cb14dc57e87fe809b01ac00280650c9e1954437868b00e2006c0c381b5107e001c0248499009901c6219826500020bbc035800506d21cb400a8183011a01cc03887ff004a2c541b881b500c620fc24885ab00b616cc1ea857080cb10cc002825100d60ba41b480a10e5a0054032818306ea0c84046823300e601c444a87ff004a2c5406e845d07560dc427b84070cbe1a14354855f01e20ee4392884b0a5e011407e40a1800a094403582e90036061c1ba8321112a03ac132800105de187c4a2867c810b025405082a880d70da406d80150e5a0214035800501c60f5c06382cf0002025429b82510ffe02241b88469105a08cc1d584c102821aa4190818c81c70da4042806b050e035c06d872d032e1e941b48015010a01ac00280c7050a) (q (ReplayFast.packedGroup 4 0x36003854b00460c3420d887d00862e1a003c803061a106c43e82370c950016004857911da01b4007400380a2001c0028009001a0ea40038003013a16ac09189b700ae0bbc09185ab013a046c08f80ab00b1003658c80070006048c08d81230b56027409d838105de0134055814b0b6e00fc02a4007846600340058007000600440048099002a00940158013002e0b74177858f08a2007c00c8021028e1e62012c013002e0b3c17b820105de163c228801f003215cc010c2ef0f52287c41380a700e6251430386b903d6030c503401f8fde051c3ed40198af2003c0dd85730e16200c418840701ce0eac04781b110a219dc30a862b045205bc42680450be202e200bc5350e3a1b5439882ef0b1e06d424f84510d8a1b1c390862d0d16101c2ba803301da155c05b84e5001e151451d81bb0e51004e04c80cf0026098c16c8041002e0e0a00ac201015601da009c0cf07020e240708040801b16ac001800b061a0274559892710b2004420d800d006204f443e82ef0b1e08f42138ad8801b0c345598859027a0c3420d800d11862b64077400d8182034411e40078012000c005809900d204a2001c01d0016000c01a80110012001c009857304a214d4006806705d2061c398880308ca1df420386a90d6a1acc32b868b151613ac0cb84c3009e) (ReplayFast.packedGroup 2 0x6a00242b9800b0006000400e800d06fa00a400d8233007200141b88373000e00f404185630ace15942b080890152042406a80bf050220c43d482cf0d7208041f783ab01ce0cdc350829b0c9207645ae8036801b08cc0018001003a002c0028007001214d452d800d0d52104c23485810585))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2281647 : (runProg 6 (evenMask 217) (s2281647,get4 s2281647 0) p2281647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h64 h84 h92 h116 h124
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2281647 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4109 u100 100) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1046 u5 5),Z2022,Z3351⟩,⟨(R u71 (R Z333 u69 69) 71),Z1331,(R u37 Z2291 37),Z3756⟩,⟨Z544,Z1533,Z2484,Z3924⟩,⟨Z762,(R Z1654 u92 92),(R u124 (R u121 Z3028 121) 124),Z4023⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4133,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1121,(R u58 Z2136 58),Z3439⟩,⟨(R u65 Z418 65),Z1384,Z2358,Z3792⟩,⟨(R Z593 u92 92),Z1553,(R u101 Z2738 101),(R Z3948 u100 100)⟩,⟨Z802,Z1728,(R u121 Z3150 121),Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4157 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),Z2203,Z3577⟩,⟨Z472,(R (R Z1473 u25 25) u61 61),Z2381,Z3874⟩,⟨(R Z649 u69 69),Z1580,(R (R Z2802 u114 114) u120 120),Z3967⟩,⟨Z864,(R u37 Z1880 37),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4064⟩⟩,⟨⟨Z290,Z1222,Z2236,Z3654⟩,⟨Z497,Z1510,Z2432,Z3903⟩,⟨Z702,Z1600,(R u121 Z2935 121),Z4004⟩,⟨(R u84 Z944 84),(R u101 Z1933 101),(R u124 Z3297 124),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1060,Z2029,Z3382⟩,⟨(R u7 Z339 7),(R Z1339 u122 122),(R u101 Z2311 101),Z3760⟩,⟨Z558,Z1537,(R (R Z2537 u114 114) u115 115),(R Z3930 u115 115)⟩,⟨Z776,(R Z1658 u92 92),(R u121 Z3041 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1125,(R Z2164 u122 122),Z3452⟩,⟨Z436,(R Z1390 u92 92),Z2367,Z3826⟩,⟨(R Z598 u92 92),Z1557,Z2748,Z3952⟩,⟨Z807,Z1765,Z3187,Z4048⟩⟩,⟨⟨(R Z164 u20 20),(R u71 Z1175 71),Z2219,Z3596⟩,⟨Z479,Z1496,Z2388,Z3880⟩,⟨Z659,Z1584,(R u56 Z2811 56),Z3971⟩,⟨Z883,(R u101 Z1892 101),Z3240,Z4068⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1270 121),(R u124 Z2252 124),Z3665⟩,⟨Z519,Z1514,(R Z2458 u64 64),Z3908⟩,⟨(R u7 Z720 7),Z1606,(R u121 Z2940 121),Z4009⟩,⟨(R u84 Z999 84),(R u101 Z1938 101),Z3306,(R Z4091 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4120 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1097,(R (R Z2060 u100 100) u120 120),Z3388⟩,⟨(R u71 Z362 71),Z1349,Z2329,Z3775⟩,⟨Z569,Z1541,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3939⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),(R u121 Z3132 121),Z4033⟩⟩,⟨⟨⟨Z88,Z4145,Z88,Z88⟩,(R u7 Z1139 7),(R Z2169 u122 122),Z3505⟩,⟨Z452,Z1395,Z2372,Z3830⟩,⟨Z609,Z1562,(R u56 Z2764 56),Z3958⟩,⟨(R (R Z833 u25 25) u49 49),Z1819,Z3200,(R Z4053 u100 100)⟩⟩,⟨⟨(R Z189 u100 100),(R u56 Z1197 56),Z2223,Z3616⟩,⟨Z483,Z1501,Z2401,Z3885⟩,⟨Z680,Z1589,Z2824,(R Z3975 u115 115)⟩,⟨(R u84 Z901 84),(R u101 (R Z1904 u69 69) 101),Z3260,Z4072⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1277 121),(R u124 Z2259 124),Z3712⟩,⟨Z526,Z1518,Z2464,Z3913⟩,⟨(R u71 Z739 71),(R Z1628 u64 64),(R (R u121 Z2945 121) u122 122),Z4015⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u37 (R u7 Z1962 7) 37),Z3321,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4129,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1105,(R u121 Z2102 121),Z3432⟩,⟨Z387,(R Z1366 u59 59),Z2342,Z3786⟩,⟨Z576,Z1545,(R (R Z2722 u49 49) u61 61),Z3944⟩,⟨Z796,Z1712,(R u121 Z3142 121),(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4151,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),(R (R Z2194 u41 41) u59 59),Z3564⟩,⟨Z459,Z1447,Z2376,Z3861⟩,⟨Z631,Z1568,Z2771,Z3963⟩,⟨(R u65 Z849 65),(R Z1843 u52 52),(R Z3209 u122 122),Z4058⟩⟩,⟨⟨Z267,Z1210,Z2228,Z3620⟩,⟨Z488,Z1506,Z2414,Z3897⟩,⟨Z694,Z1594,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4000⟩,⟨Z917,(R u37 Z1909 37),(R u124 Z3291 124),Z4078⟩⟩,⟨⟨(R u71 Z327 71),Z1288,(R u124 Z2268 124),Z3722⟩,⟨Z538,Z1528,Z2473,Z3919⟩,⟨(R u71 Z748 71),(R Z1632 u64 64),(R u58 (R u57 Z2954 57) 58),Z4019⟩,⟨Z1023,(R u101 (R u71 Z1988 71) 101),Z3333,(R Z4105 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4112 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1051,(R u56 Z2023 56),Z3353⟩,⟨Z334,(R (R Z1336 u92 92) u122 122),(R (R Z2299 u41 41) u61 61),Z3757⟩,⟨Z545,Z1534,Z2486,Z3926⟩,⟨Z770,(R Z1655 u92 92),(R u124 (R u121 Z3029 121) 124),Z4024⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4134 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1122,(R Z2139 u41 41),Z3443⟩,⟨(R u65 Z422 65),Z1386,Z2361,Z3806⟩,⟨(R Z595 u92 92),Z1554,(R u101 Z2740 101),Z3949⟩,⟨Z803,Z1737,Z3155,Z4043⟩⟩,⟨⟨⟨Z141,(R Z4160 u115 115),Z141,Z141⟩,(R u71 Z1171 71),Z2205,Z3578⟩,⟨Z476,Z1489,Z2382,Z3875⟩,⟨(R Z651 u69 69),Z1581,Z2806,(R Z3968 u100 100)⟩,⟨Z869,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4065⟩⟩,⟨⟨Z293,(R u84 Z1225 84),Z2238,Z3656⟩,⟨Z499,Z1511,Z2435,Z3904⟩,⟨Z704,Z1603,(R u121 Z2936 121),(R Z4005 u100 100)⟩,⟨(R u84 Z945 84),(R u101 Z1934 101),Z3300,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u69 69),(R u56 Z2030 56),Z3384⟩,⟨(R u7 Z340 7),(R (R Z1340 u92 92) u122 122),(R u101 Z2313 101),Z3762⟩,⟨Z560,Z1538,Z2560,Z3935⟩,⟨Z777,Z1659,(R u124 (R u116 Z3086 116) 124),(R Z4028 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4140,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1126,(R Z2166 u122 122),Z3463⟩,⟨Z440,(R Z1391 u92 92),Z2368,Z3827⟩,⟨Z599,Z1558,Z2753,Z3953⟩,⟨Z808,Z1773,Z3188,Z4049⟩⟩,⟨⟨(R u84 Z179 84),Z1182,Z2220,Z3613⟩,⟨Z480,Z1497,Z2389,Z3881⟩,⟨Z675,Z1585,(R u56 Z2813 56),Z3972⟩,⟨(R u84 Z891 84),(R u101 Z1898 101),Z3247,Z4069⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1271 121),Z2253,Z3670⟩,⟨Z522,Z1515,(R Z2460 u64 64),Z3909⟩,⟨Z728,Z1608,(R u121 Z2941 121),Z4010⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u101 Z1939 101),(R u124 Z3309 124),(R Z4092 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4121 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1098,(R u121 Z2093 121),Z3390⟩,⟨(R u71 Z365 71),(R (R Z1363 u25 25) u59 59),Z2330,Z3776⟩,⟨Z571,Z1542,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3941⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),(R u121 Z3136 121),Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4146,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1141 7),Z2170,Z3524⟩,⟨Z453,Z1397,Z2373,Z3831⟩,⟨(R Z621 u5 5),Z1564,(R u56 Z2765 56),Z3959⟩,⟨(R u65 Z840 65),Z1825,(R Z3205 u122 122),Z4055⟩⟩,⟨⟨Z259,(R u56 Z1198 56),Z2224,Z3617⟩,⟨Z485,Z1502,Z2404,Z3886⟩,⟨Z685,Z1590,(R (R Z2855 u115 115) u120 120),Z3978⟩,⟨(R u84 Z902 84),Z1905,Z3261,(R Z4073 u114 114)⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z1279 121),(R u124 Z2261 124),Z3716⟩,⟨Z529,Z1519,Z2465,Z3914⟩,⟨(R u71 Z740 71),(R Z1629 u64 64),(R u58 (R u57 Z2951 57) 58),Z4016⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u37 (R u7 Z1971 7) 37),Z3322,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1109,(R u121 Z2106 121),Z3433⟩,⟨(R u1 Z398 1),(R (R Z1367 u25 25) u59 59),Z2343,Z3787⟩,⟨Z577,Z1546,(R u101 Z2729 101),Z3945⟩,⟨Z798,Z1723,(R u121 Z3143 121),Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4152,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),(R Z2195 u59 59),Z3570⟩,⟨Z467,Z1461,Z2377,Z3866⟩,⟨Z635,Z1569,Z2772,Z3964⟩,⟨(R u65 Z853 65),(R Z1844 u52 52),(R Z3210 u122 122),(R Z4059 u114 114)⟩⟩,⟨⟨(R Z269 u5 5),(R u84 Z1213 84),Z2230,Z3635⟩,⟨Z491,Z1507,Z2418,Z3898⟩,⟨Z699,Z1595,(R u56 (R Z2882 u52 52) 56),Z4001⟩,⟨Z932,(R u37 Z1912 37),Z3293,(R Z4079 u100 100)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1309 u25 25),(R Z2271 u100 100),Z3724⟩,⟨Z540,Z1530,Z2474,Z3920⟩,⟨(R u71 Z749 71),Z1634,(R u58 (R u57 Z2955 57) 58),Z4020⟩,⟨Z1025,(R u101 (R u71 Z1997 71) 101),Z3335,(R Z4106 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4113 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1054,(R u56 Z2025 56),Z3372⟩,⟨(R u7 Z335 7),(R (R Z1337 u92 92) u122 122),(R u101 Z2304 101),Z3758⟩,⟨Z546,Z1535,Z2487,(R Z3927 u114 114)⟩,⟨Z771,Z1656,(R u121 Z3037 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4135 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1123,Z2147,Z3446⟩,⟨(R u65 Z424 65),(R Z1388 u92 92),Z2362,Z3809⟩,⟨(R Z596 u92 92),Z1555,(R u101 Z2742 101),Z3950⟩,⟨Z804,Z1756,Z3158,(R Z4044 u114 114)⟩⟩,⟨⟨⟨Z156,(R Z4161 u115 115),Z156,Z156⟩,(R u71 Z1172 71),Z2217,Z3579⟩,⟨Z477,Z1494,Z2383,Z3877⟩,⟨Z652,Z1582,(R u56 Z2807 56),Z3969⟩,⟨Z871,(R u101 Z1890 101),(R (R Z3236 u59 59) u64 64),Z4066⟩⟩,⟨⟨(R Z295 u69 69),(R u121 Z1265 121),Z2241,Z3658⟩,⟨Z500,Z1512,(R Z2456 u64 64),Z3905⟩,⟨Z705,Z1604,(R u121 Z2937 121),Z4006⟩,⟨(R u84 Z948 84),(R u101 Z1936 101),(R u124 Z3302 124),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4117,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1075 u69 69),(R u56 Z2031 56),Z3385⟩,⟨(R u7 Z341 7),Z1341,(R u101 Z2316 101),Z3763⟩,⟨Z563,Z1539,(R (R Z2564 u49 49) u52 52),Z3936⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),(R u124 (R u116 Z3095 116) 124),(R Z4029 u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4141 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1127,(R Z2167 u122 122),Z3479⟩,⟨Z441,(R Z1392 u92 92),Z2369,Z3828⟩,⟨Z602,Z1559,(R u56 Z2754 56),(R Z3954 u114 114)⟩,⟨Z810,Z1791,Z3193,Z4050⟩⟩,⟨⟨(R u84 Z181 84),(R u56 Z1186 56),Z2221,Z3614⟩,⟨Z481,Z1498,Z2392,Z3883⟩,⟨Z678,Z1586,(R u56 Z2815 56),Z3973⟩,⟨(R u84 Z892 84),(R u101 Z1899 101),Z3258,Z4070⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1274 121),(R u124 Z2255 124),Z3675⟩,⟨Z523,Z1516,(R Z2461 u64 64),Z3910⟩,⟨(R u71 Z733 71),Z1609,(R u121 Z2942 121),(R Z4011 u114 114)⟩,⟨(R u84 Z1002 84),(R u101 Z1940 101),(R Z3314 u120 120),(R Z4094 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4123 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1102,(R u121 Z2096 121),Z3410⟩,⟨(R u71 Z368 71),(R (R Z1364 u25 25) u59 59),Z2332,Z3783⟩,⟨Z572,Z1543,(R (R Z2619 u52 52) u59 59),Z3942⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4147 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1148 7),(R (R Z2191 u41 41) u59 59),Z3528⟩,⟨Z454,Z1400,Z2374,Z3832⟩,⟨(R Z625 u5 5),Z1565,(R u56 Z2766 56),Z3961⟩,⟨(R u65 Z843 65),(R Z1839 u52 52),(R Z3206 u122 122),Z4056⟩⟩,⟨⟨Z261,(R u56 Z1202 56),Z2225,Z3618⟩,⟨Z486,Z1503,Z2408,Z3895⟩,⟨Z690,Z1591,(R u56 Z2863 56),Z3979⟩,⟨(R u84 Z904 84),(R u37 Z1906 37),Z3262,(R Z4074 u115 115)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1280 121),Z2262,Z3719⟩,⟨Z531,Z1520,Z2466,(R Z3915 u100 100)⟩,⟨(R u71 Z742 71),(R Z1630 u64 64),(R u58 (R u57 Z2952 57) 58),Z4017⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u37 (R u7 Z1973 7) 37),Z3328,(R Z4103 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1115,Z2112,Z3434⟩,⟨(R (R Z410 u25 25) u41 41),Z1378,Z2344,Z3789⟩,⟨Z579,Z1550,(R u101 Z2732 101),Z3946⟩,⟨Z800,Z1724,(R u121 Z3144 121),Z4040⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4153 u114 114) u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),Z2197,Z3572⟩,⟨Z469,(R (R Z1469 u25 25) u61 61),Z2378,Z3868⟩,⟨Z644,Z1571,Z2788,Z3965⟩,⟨(R u65 Z856 65),(R u37 Z1873 37),Z3211,(R Z4060 u115 115)⟩⟩,⟨⟨(R Z270 u5 5),(R u84 Z1219 84),Z2232,Z3651⟩,⟨Z493,Z1508,Z2420,Z3901⟩,⟨Z700,Z1597,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4002⟩,⟨Z935,Z1931,Z3294,(R Z4080 u100 100)⟩⟩,⟨⟨(R u71 Z330 71),Z1319,(R u37 Z2278 37),Z3741⟩,⟨Z541,Z1531,Z2477,Z3921⟩,⟨(R u71 Z751 71),Z1641,(R u58 (R u57 Z2956 57) 58),Z4021⟩,⟨Z1028,(R u101 (R u71 Z1999 71) 101),Z3339,(R Z4107 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1058,(R u56 Z2028 56),Z3373⟩,⟨(R u7 Z338 7),(R (R Z1338 u92 92) u122 122),(R u101 Z2310 101),Z3759⟩,⟨Z554,Z1536,(R u121 Z2532 121),(R Z3928 u114 114)⟩,⟨Z774,(R Z1657 u92 92),(R u121 Z3038 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4138,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1124,Z2156,Z3449⟩,⟨(R u65 Z428 65),(R Z1389 u92 92),Z2365,Z3823⟩,⟨(R Z597 u92 92),Z1556,(R u101 Z2745 101),Z3951⟩,⟨Z806,(R (R Z1761 u100 100) u114 114),(R (R Z3182 u61 61) u64 64),(R Z4045 u115 115)⟩⟩,⟨⟨⟨Z159,Z4167,Z159,Z159⟩,(R u71 Z1174 71),Z2218,Z3589⟩,⟨Z478,Z1495,Z2385,Z3878⟩,⟨Z657,Z1583,(R u56 Z2808 56),Z3970⟩,⟨Z882,(R u101 Z1891 101),(R (R Z3237 u59 59) u61 61),(R Z4067 u100 100)⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1268 121),Z2250,Z3663⟩,⟨Z503,Z1513,Z2457,Z3906⟩,⟨(R u7 Z719 7),Z1605,(R u121 Z2938 121),Z4008⟩,⟨(R Z969 u115 115),(R u101 Z1937 101),(R u124 Z3303 124),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R (R Z2058 u100 100) u120 120),Z3386⟩,⟨(R u7 Z344 7),Z1346,(R u101 Z2317 101),Z3764⟩,⟨Z568,Z1540,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3938⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),(R u124 (R (R Z3101 u92 92) u122 122) 124),Z4032⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4142 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R Z2168 u122 122),Z3503⟩,⟨Z444,Z1393,Z2371,Z3829⟩,⟨Z605,Z1560,(R u56 Z2757 56),(R Z3955 u115 115)⟩,⟨(R u1 Z823 1),(R (R Z1814 u100 100) u115 115),Z3194,Z4052⟩⟩,⟨⟨(R u84 Z184 84),(R u56 Z1191 56),Z2222,Z3615⟩,⟨Z482,Z1500,Z2394,Z3884⟩,⟨Z679,Z1588,Z2817,(R Z3974 u114 114)⟩,⟨Z895,(R u101 Z1901 101),Z3259,Z4071⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1276 121),Z2256,Z3708⟩,⟨Z525,Z1517,Z2462,Z3912⟩,⟨(R u71 Z736 71),Z1627,(R u121 Z2944 121),(R Z4012 u115 115)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u101 Z1941 101),Z3319,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1103,(R u121 Z2100 121),Z3424⟩,⟨Z386,(R (R Z1365 u25 25) u59 59),Z2340,Z3784⟩,⟨Z573,Z1544,(R u37 Z2716 37),Z3943⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4148 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),(R (R Z2193 u41 41) u59 59),Z3534⟩,⟨Z455,Z1406,Z2375,Z3854⟩,⟨Z628,Z1566,(R u56 Z2768 56),Z3962⟩,⟨(R u65 Z847 65),(R Z1842 u52 52),(R Z3207 u122 122),Z4057⟩⟩,⟨⟨Z264,(R u84 Z1209 84),Z2227,Z3619⟩,⟨Z487,Z1504,Z2409,Z3896⟩,⟨Z691,Z1592,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3999⟩,⟨Z907,(R u37 Z1907 37),Z3263,Z4077⟩⟩,⟨⟨(R u71 Z321 71),Z1282,(R u124 Z2265 124),Z3721⟩,⟨Z535,Z1527,Z2468,(R Z3916 u100 100)⟩,⟨(R u71 Z745 71),(R Z1631 u64 64),(R u58 (R u57 Z2953 57) 58),Z4018⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 (R u7 Z1974 7) 37),Z3331,(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1117,Z2117,Z3436⟩,⟨(R u65 Z415 65),Z1381,Z2345,Z3791⟩,⟨Z583,Z1551,(R u101 Z2736 101),Z3947⟩,⟨Z801,Z1726,(R u121 Z3149 121),Z4041⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4156 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2200,Z3575⟩,⟨Z470,(R (R Z1470 u25 25) u61 61),Z2379,Z3873⟩,⟨(R Z647 u69 69),Z1572,Z2799,Z3966⟩,⟨Z859,(R u37 Z1879 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4063⟩⟩,⟨⟨Z287,(R u84 Z1220 84),Z2234,Z3652⟩,⟨Z496,Z1509,Z2430,Z3902⟩,⟨Z701,Z1598,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4003⟩,⟨(R Z940 u20 20),(R u101 Z1932 101),(R u124 Z3296 124),Z4083⟩⟩,⟨⟨(R u71 Z331 71),Z1320,(R u37 Z2285 37),Z3755⟩,⟨Z543,Z1532,Z2482,Z3922⟩,⟨Z758,(R Z1653 u92 92),(R u124 (R u121 Z3026 121) 124),(R Z4022 u100 100)⟩,⟨Z1032,(R u101 (R u71 Z2000 71) 101),Z3341,(R (R Z4108 u100 100) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2281647 ok2281647)
