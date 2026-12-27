import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2481342 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12953559221) (lf 3522869) (lf 9518817198302440767492)) (node (lf 29138736029715) (lf 1925325) (lf 116559507521576) (lf 29138736029715)) (node (lf 11208532131) (lf 121510666338508) (lf 15301640271) (lf 11208532131)) (node (lf 106114751783085) (lf 679987) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 13221798021) (lf 140200551866551) (lf 3482023) (lf 13221798021)) (node (lf 17044108140563) (lf 14027432081) (lf 17047060524) (lf 17044108140563)) (node (lf 125906229469349) (lf 1876069) (lf 125906229469349) (lf 125906229469349)) (node (lf 12282405043) (lf 16577650871) (lf 12282405043) (lf 12282405043))) (node (node (lf 110512261177481) (lf 565315) (lf 1105999) (lf 110512261177481)) (node (lf 1261025489527685140) (lf 121510599237829) (lf 125356540198966) (lf 1261025489527685140)) (node (lf 127005875314855) (lf 598057) (lf 127005875314855) (lf 127005875314855)) (node (lf 846777897163571348) (lf 1148555359906676926) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 1187857) (lf 7896134315035445444742) (lf 13087473688) (lf 1187857)) (node (lf 2080595991) (lf 119311441666201) (lf 15436611686) (lf 2080595991)) (node (lf 32438747504683) (lf 15906676909) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115288719529) (lf 3244303) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 1597573) (lf 1564735) (lf 3178821) (lf 1597573)) (node (lf 5704687637) (lf 15906513101) (lf 17047027752) (lf 5704687637)) (node (lf 11476983971) (lf 140202699579551) (lf 2080975) (lf 11476983971)) (node (lf 106114751766697) (lf 2023603) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1237127) (lf 7084410014100092207262) (lf 3219847) (lf 1237127)) (node (lf 84023517546408279781031942) (lf 5839167571) (lf 109963242962996) (lf 84023517546408279781031942)) (node (lf 6641602578041397330052) (lf 129757741613220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12550856883) (lf 2056411) (lf 12550856883) (lf 12550856883))) (node (node (lf 3020005381) (lf 1859779) (lf 15301640199) (lf 3020005381)) (node (lf 7969714099905612644488) (lf 990909030104334484) (lf 12482895930) (lf 7969714099905612644488)) (node (lf 1384489) (lf 1941613) (lf 1384489) (lf 1384489)) (node (lf 1396149973036711974) (lf 3227907) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 14026940553) (lf 4899512329) (lf 117657945423896) (lf 14026940553)) (node (lf 14966595743) (lf 119311240331416) (lf 14228676692) (lf 14966595743)) (node (lf 1053937981860438178) (lf 17114718439) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 106115288703129) (lf 3408153) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 1597587) (lf 106115691405487) (lf 3375445) (lf 1597587)) (node (lf 99516071190661) (lf 663631) (lf 12886310956) (lf 99516071190661)) (node (lf 55528894341157) (lf 778273) (lf 17047388244) (lf 55528894341157)) (node (lf 106114751733905) (lf 1859795) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 22541666164741) (lf 106115691421857) (lf 11275395112) (lf 22541666164741)) (node (lf 118208171548823) (lf 14295916691) (lf 117659824472116) (lf 118208171548823)) (node (lf 1368103) (lf 1071983720075411622) (lf 1368103) (lf 1368103)) (node (lf 1482805) (lf 16846250171) (lf 1482805) (lf 1482805))) (node (node (lf 647185) (lf 125907840344261) (lf 2080775) (lf 647185)) (node (lf 7969822190145161560200) (lf 122610110881991) (lf 1572931) (lf 7969822190145161560200)) (node (lf 97318121824393) (lf 130307900350637) (lf 97318121824393) (lf 97318121824393)) (node (lf 7010591510958326464662) (lf 3514795) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 7674638256168252833928) (lf 936859236700815496) (lf 94569274638376) (lf 7674638256168252833928)) (node (lf 14966579351) (lf 16846135515) (lf 15436636262) (lf 14966579351)) (node (lf 8707655931444491223180) (lf 9372022478413690945710) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9224218816401005428890) (lf 3490077) (lf 9224218816401005428890) (lf 9224218816401005428890)))) (node (node (node (lf 4630585349) (lf 106115691372703) (lf 3359063) (lf 4630585349)) (node (lf 954862087250813074) (lf 1827023) (lf 116559775957036) (lf 954862087250813074)) (node (lf 125906229436579) (lf 15369789603) (lf 126459138850916) (lf 125906229436579)) (node (lf 1466419) (lf 17114783959) (lf 1466419) (lf 1466419))) (node (node (lf 92919001325701) (lf 869299194305118368) (lf 1572871) (lf 92919001325701)) (node (lf 6715326495144419672198) (lf 1531274456545771540) (lf 102266795671606) (lf 6715326495144419672198)) (node (lf 100616656707747) (lf 843849) (lf 100616656707747) (lf 100616656707747)) (node (lf 11363464594523139899412) (lf 15839494332) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 1302673) (lf 125908377247941) (lf 98966247473176) (lf 1302673)) (node (lf 102815008776339) (lf 9076798002144061571222) (lf 1695936) (lf 102815008776339)) (node (lf 792726454291169416) (lf 15906676909) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9076653869361651826838) (lf 3211529) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 10403094675) (lf 647245) (lf 13087604776) (lf 10403094675)) (node (lf 106113677910169) (lf 1810525) (lf 117661166649416) (lf 106113677910169)) (node (lf 11745452199) (lf 130857723101360) (lf 11745452199) (lf 11745452199)) (node (lf 4094074925) (lf 3375413) (lf 4094074925) (lf 4094074925))))) (node (node (node (node (lf 1106053) (lf 12953559213) (lf 3359031) (lf 1106053)) (node (lf 3556974613) (lf 1053962173398220994) (lf 117659019165736) (lf 3556974613)) (node (lf 11476967587) (lf 1826911) (lf 15302516836) (lf 11476967587)) (node (lf 106114751783081) (lf 1666398938913718322) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 73735) (lf 140200551866543) (lf 3359091) (lf 73735)) (node (lf 30238247673875) (lf 14027399313) (lf 100067638165556) (lf 30238247673875)) (node (lf 125905424130181) (lf 6778806341) (lf 125905424130181) (lf 125905424130181)) (node (lf 12550840499) (lf 2056315) (lf 12550840499) (lf 12550840499))) (node (node (lf 110512261243017) (lf 1614019) (lf 1695879) (lf 110512261243017)) (node (lf 1261025489527668744) (lf 990910679573217476) (lf 126456051843126) (lf 1261025489527668744)) (node (lf 6715398561535624495238) (lf 15906726115) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 828761849185206420) (lf 1148553160883421374) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 1140957193) (lf 8486430125394151096454) (lf 109961363914776) (lf 1140957193)) (node (lf 10805829787) (lf 119311307448473) (lf 2080960) (lf 10805829787)) (node (lf 32438613270563) (lf 130307497500845) (lf 32438613270563) (lf 32438613270563)) (node (lf 106115288719513) (lf 3326223) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 1204359) (lf 34638576148527) (lf 3195211) (lf 1204359)) (node (lf 99516071190675) (lf 14832738501) (lf 98967589650476) (lf 99516071190675)) (node (lf 12013854883) (lf 1004422578034032798) (lf 117661971955796) (lf 12013854883)) (node (lf 97318390276241) (lf 2056419) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 1368199) (lf 9371806279240076607646) (lf 3416479) (lf 1368199)) (node (lf 100615582834835) (lf 5704933395) (lf 12080242740) (lf 100615582834835)) (node (lf 8412526040113757855906) (lf 1892455) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12282388643) (lf 2056379) (lf 12282388643) (lf 12282388643))) (node (node (lf 5167751181) (lf 1613893) (lf 15301927012) (lf 5167751181)) (node (lf 7969822190145161576596) (lf 990910679573102740) (lf 125356808634426) (lf 7969822190145161576596)) (node (lf 2751782921) (lf 15906726117) (lf 2751782921) (lf 2751782921)) (node (lf 1396149973036711958) (lf 3252619) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 11879587985) (lf 114912455614661) (lf 125354526933016) (lf 11879587985)) (node (lf 10671579287) (lf 6107586587) (lf 15301640259) (lf 10671579287)) (node (lf 1053944579064422562) (lf 16040911023) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 101716973658265) (lf 3490073) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 1597603) (lf 106115691405471) (lf 3391829) (lf 1597603)) (node (lf 117108257235077) (lf 778319) (lf 13087637548) (lf 117108257235077)) (node (lf 99517145063587) (lf 1585318752055590944) (lf 125358687682646) (lf 99517145063587)) (node (lf 12953460905) (lf 1859763) (lf 12953460905) (lf 12953460905))) (node (node (lf 22541666230281) (lf 106115691389089) (lf 11543830572) (lf 22541666230281)) (node (lf 118209782161559) (lf 14698602707) (lf 125356405981236) (lf 118209782161559)) (node (lf 30239724199971) (lf 1108012517094375590) (lf 30239724199971) (lf 30239724199971)) (node (lf 1387141674136125476) (lf 16779149532) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 647199) (lf 125908377215173) (lf 2080903) (lf 647199)) (node (lf 3959644179) (lf 122610110881943) (lf 1597632) (lf 3959644179)) (node (lf 97318121808009) (lf 15906726061) (lf 97318121808009) (lf 97318121808009)) (node (lf 9076653869361651925158) (lf 3547567) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 1812127763) (lf 972888033719779464) (lf 98967321215016) (lf 1812127763)) (node (lf 14966841503) (lf 14832853147) (lf 2080835) (lf 14966841503)) (node (lf 11879702695) (lf 16040960209) (lf 11879702695) (lf 11879702695)) (node (lf 1548349) (lf 3522845) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11074084997) (lf 140200686117047) (lf 3490135) (lf 11074084997)) (node (lf 954862087049461892) (lf 1958095) (lf 117659287601196) (lf 954862087049461892)) (node (lf 99517413531813) (lf 15772475619) (lf 17047519332) (lf 99517413531813)) (node (lf 3691421747) (lf 17114783927) (lf 3691421747) (lf 3691421747))) (node (node (lf 110511187370117) (lf 869299194305052832) (lf 1572999) (lf 110511187370117)) (node (lf 7895918115861830975622) (lf 1531270608053633044) (lf 12886392886) (lf 7895918115861830975622)) (node (lf 127004935774371) (lf 843817) (lf 127004935774371) (lf 127004935774371)) (node (lf 1387141674136010772) (lf 1148555360443678942) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 1433745) (lf 125908377182341) (lf 100065759117336) (lf 1433745)) (node (lf 119857371898002) (lf 9076770979996205891734) (lf 14228652116) (lf 119857371898002)) (node (lf 828755251310133384) (lf 1941709) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 106115288719541) (lf 3227913) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 10403111059) (lf 745551) (lf 109962437656616) (lf 10403111059)) (node (lf 106113677861009) (lf 761941) (lf 125357748158536) (lf 106113677861009)) (node (lf 12819226791) (lf 15973613744) (lf 12819226791) (lf 12819226791)) (node (lf 12953559227) (lf 3391797) (lf 12953559227) (lf 12953559227))))) (node (node (node (node (lf 1204357) (lf 12685058221) (lf 3408183) (lf 1204357)) (node (lf 5704458261) (lf 14027432133) (lf 125355600674856) (lf 5704458261)) (node (lf 12013838499) (lf 140202699612375) (lf 15435874383) (lf 12013838499)) (node (lf 11879702697) (lf 2056439) (lf 11879702697) (lf 11879702697))) (node (node (lf 188423) (lf 140200551833775) (lf 3252619) (lf 188423)) (node (lf 30238650343447) (lf 941365585509941392) (lf 12886376500) (lf 30238650343447)) (node (lf 99517413499013) (lf 129757741859012) (lf 99517413499013) (lf 99517413499013)) (node (lf 12148170915) (lf 2089211) (lf 12148170915) (lf 12148170915))) (node (node (lf 1155085) (lf 1630403) (lf 14228185172) (lf 1155085)) (node (lf 88520954929289) (lf 990910679573217428) (lf 17047142454) (lf 88520954929289)) (node (lf 8486285992611741450374) (lf 15906726059) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 846777897163456660) (lf 3162371) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 14026940557) (lf 8486466157489704943750) (lf 10201194520) (lf 14026940557)) (node (lf 10805829783) (lf 119311374647496) (lf 13423370312) (lf 10805829783)) (node (lf 58827831877675) (lf 16040943847) (lf 58827831877675) (lf 58827831877675)) (node (lf 101717107875993) (lf 3490067) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 1335431) (lf 34638576148511) (lf 3244363) (lf 1335431)) (node (lf 117108257235091) (lf 15906480325) (lf 100067101294636) (lf 117108257235091)) (node (lf 1351717) (lf 1144036915530023070) (lf 125358553464916) (lf 1351717)) (node (lf 11879686313) (lf 2056403) (lf 11879686313) (lf 11879686313))) (node (node (lf 1630343) (lf 106115691421881) (lf 3383707) (lf 1630343)) (node (lf 118207768879251) (lf 14430150867) (lf 13893009460) (lf 118207768879251)) (node (lf 8412526040113556504708) (lf 1108016365720846534) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12282388627) (lf 17114816731) (lf 12282388627) (lf 12282388627))) (node (node (lf 112159850864772) (lf 55531042054213) (lf 15435874311) (lf 112159850864772)) (node (lf 7969822186296669536392) (lf 1540282755446358038) (lf 126456320278586) (lf 7969822186296669536392)) (node (lf 97318121824421) (lf 1941739) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015642742935) (lf 3350935) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 14027071633) (lf 119311039013063) (lf 126454038577176) (lf 14027071633)) (node (lf 14966579355) (lf 14967087323) (lf 15302418532) (lf 14966579355)) (node (lf 1417261) (lf 17114718383) (lf 1417261) (lf 1417261)) (node (lf 106115288604825) (lf 3522841) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 873787397950718084) (lf 140200686117051) (lf 3490133) (lf 873787397950718084)) (node (lf 117110136283269) (lf 1712335) (lf 109962706092076) (lf 117110136283269)) (node (lf 125905424130211) (lf 15504023779) (lf 126458199326806) (lf 125905424130211)) (node (lf 11879653521) (lf 1126035161941164210) (lf 11879653521) (lf 11879653521))) (node (node (lf 40134926082057) (lf 106115557171377) (lf 12080701492) (lf 40134926082057)) (node (lf 118209782145171) (lf 14430134419) (lf 126455917625396) (lf 118209782145171)) (node (lf 56628540137507) (lf 1108016365720617126) (lf 56628540137507) (lf 56628540137507)) (node (lf 1387141674136125460) (lf 16779149500) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 647215) (lf 117111478853765) (lf 92369177608216) (lf 647215)) (node (lf 6107389979) (lf 122609976533143) (lf 13423345736) (lf 6107389979)) (node (lf 6789194545579406164104) (lf 1941733) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9076653869361651925142) (lf 3383707) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 82814444134824463330082835) (lf 972891882211819656) (lf 100066832859176) (lf 82814444134824463330082835)) (node (lf 1318945) (lf 14967070931) (lf 2080963) (lf 1318945)) (node (lf 12819243183) (lf 15973843152) (lf 12819243183) (lf 12819243183)) (node (lf 33539064504365) (lf 3359011) (lf 33539064504365) (lf 33539064504365)))) (node (node (node (lf 11074117765) (lf 140200686117039) (lf 3490145) (lf 11074117765)) (node (lf 954862087250813060) (lf 14027432137) (lf 125355869110316) (lf 954862087250813060)) (node (lf 125905692598437) (lf 15504007331) (lf 17047535718) (lf 125905692598437)) (node (lf 3959857203) (lf 16577781975) (lf 3959857203) (lf 3959857203))) (node (node (lf 110512261111941) (lf 869299194036617376) (lf 1597575) (lf 110512261111941)) (node (lf 7896026205551422750854) (lf 1531274456545656852) (lf 109963377180726) (lf 7896026205551422750854)) (node (lf 100617059377319) (lf 827465) (lf 100617059377319) (lf 100617059377319)) (node (lf 103915996881045) (lf 1148555360443678910) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 1433735) (lf 7822338331541218279556) (lf 102264782405656) (lf 1433735)) (node (lf 10478164998020239933460) (lf 9076798001593970114710) (lf 14362869846) (lf 10478164998020239933460)) (node (lf 828759099802173576) (lf 1941677) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 101717107974313) (lf 3162383) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 7748434236364146507923) (lf 876623) (lf 11274936360) (lf 7748434236364146507923)) (node (lf 88521290481808) (lf 14832853205) (lf 126457259802696) (lf 88521290481808)) (node (lf 16040452263) (lf 15839396016) (lf 16040452263) (lf 16040452263)) (node (lf 12685107381) (lf 3473717) (lf 12685107381) (lf 12685107381))))) (node (node (node (node (lf 1335429) (lf 864795044787683500) (lf 3506487) (lf 1335429)) (node (lf 46732801155093) (lf 14832771277) (lf 126455112319016) (lf 46732801155093)) (node (lf 15235063971) (lf 140202699612319) (lf 2080847) (lf 15235063971)) (node (lf 12953460911) (lf 2023651) (lf 12953460911) (lf 12953460911))) (node (node (lf 1122439) (lf 140200551833759) (lf 3187075) (lf 1122439)) (node (lf 47832447000599) (lf 1728595) (lf 13087703092) (lf 47832447000599)) (node (lf 125906229436549) (lf 129757741858980) (lf 125906229436549) (lf 125906229436549)) (node (lf 12148170899) (lf 2056427) (lf 12148170899) (lf 12148170899))) (node (node (lf 3020038157) (lf 1728707) (lf 14362402902) (lf 3020038157)) (node (lf 6789122479188201341064) (lf 972894631594852500) (lf 12886425658) (lf 6789122479188201341064)) (node (lf 8486322024707295297670) (lf 9224444023324234498218) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1499191) (lf 3195139) (lf 1499191) (lf 1499191))) (node (node (lf 10805715081) (lf 1646665) (lf 116558433779736) (lf 10805715081)) (node (lf 12819112095) (lf 119311374647448) (lf 1597519) (lf 12819112095)) (node (lf 837765199746654370) (lf 17114718443) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 106115288703145) (lf 3162391) (lf 106115288703145) (lf 106115288703145)))) (node (node (node (lf 1335443) (lf 106115691405495) (lf 3342667) (lf 1335443)) (node (lf 117110136283283) (lf 15906611405) (lf 102266124582956) (lf 117110136283283)) (node (lf 29140078370853) (lf 6376103969) (lf 126458065109076) (lf 29140078370853)) (node (lf 106114751766673) (lf 2056371) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1122313) (lf 106115691421873) (lf 10201653272) (lf 1122313)) (node (lf 100615985504407) (lf 14698586323) (lf 116560312827956) (lf 100615985504407)) (node (lf 8412526040113757855876) (lf 1108016365720846502) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6863008549520194945170) (lf 17114816699) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 112161729912964) (lf 97926681079912863791333380) (lf 15436144742) (lf 112161729912964)) (node (lf 7969822190145161576584) (lf 119311441748119) (lf 17047175226) (lf 7969822190145161576584)) (node (lf 92919941079177) (lf 15906726117) (lf 92919941079177) (lf 92919941079177)) (node (lf 135802505322663) (lf 3416479) (lf 135802505322663) (lf 135802505322663))) (node (node (lf 14027202705) (lf 972891882211819716) (lf 17046896664) (lf 14027202705)) (node (lf 12819095703) (lf 14832853203) (lf 15435874371) (lf 12819095703)) (node (lf 90673421238057828838834188) (lf 140203773485287) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9224227824150620029082) (lf 3195163) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 1089541) (lf 106115691372719) (lf 3539285) (lf 1089541)) (node (lf 954846693886673028) (lf 1695943) (lf 13892943916) (lf 954846693886673028)) (node (lf 99517413499043) (lf 15772459235) (lf 17047404630) (lf 99517413499043)) (node (lf 12953460881) (lf 17114783975) (lf 12953460881) (lf 12953460881))) (node (node (lf 79791760605864921497911300) (lf 869299194305118384) (lf 12214919222) (lf 79791760605864921497911300)) (node (lf 118209782210711) (lf 1744981) (lf 17047126068) (lf 118209782210711)) (node (lf 56628540203047) (lf 843877) (lf 56628540203047) (lf 56628540203047)) (node (lf 1387137825643986964) (lf 16779018428) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 9961593105864873607174) (lf 125907571875973) (lf 94568200896536) (lf 9961593105864873607174)) (node (lf 10404369013426501148690) (lf 9076798002144061571270) (lf 1572943) (lf 10404369013426501148690)) (node (lf 828759099802173604) (lf 15906676941) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 9076626847213796245654) (lf 3178761) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 10134659219) (lf 972891882211803272) (lf 12886278184) (lf 10134659219)) (node (lf 270361) (lf 14967070875) (lf 13422420040) (lf 270361)) (node (lf 16040468655) (lf 15973843120) (lf 16040468655) (lf 16040468655)) (node (lf 4094124085) (lf 3457325) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 11074183301) (lf 140200686117023) (lf 3514795) (lf 11074183301)) (node (lf 1237015) (lf 114912724066449) (lf 126455380754476) (lf 1237015)) (node (lf 99517145063557) (lf 8634112179769926238370) (lf 99517145063557) (lf 99517145063557)) (node (lf 3959873587) (lf 16577781943) (lf 3959873587) (lf 3959873587))) (node (node (lf 92919001391241) (lf 869298094524989600) (lf 13422878792) (lf 92919001391241)) (node (lf 1253401) (lf 121510330785989) (lf 116560447045686) (lf 1253401)) (node (lf 127005338443943) (lf 827433) (lf 127005338443943) (lf 127005338443943)) (node (lf 846777897163571364) (lf 1148555360443547838) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 927837191354318982) (lf 127008023060679) (lf 12886147096) (lf 927837191354318982)) (node (lf 10478164998020239884300) (lf 119311441764553) (lf 15302393956) (lf 10478164998020239884300)) (node (lf 828759099802157192) (lf 15906676941) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 101717107974297) (lf 3211535) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1220629) (lf 12175328519692063703106) (lf 13892911144) (lf 1220629)) (node (lf 87650737709102135901454371) (lf 14832804045) (lf 17047289928) (lf 87650737709102135901454371)) (node (lf 16040583343) (lf 811091) (lf 16040583343) (lf 16040583343)) (node (lf 12685107373) (lf 3506485) (lf 12685107373) (lf 12685107373))))))
set_option maxRecDepth 65536 in
private def p2481342 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70408f808b0029 0x57228fc1eb037e 0x47c00a45218282 0x10ac1fd45238226) (w 0x57c08081468a4b 0x8041da452782ba 0x14ae21584128a53 0x14b617e82ff0505)) (q (w 0xf22297c19b0369 0xf7a1e4c0010796 0x402b83c70852 0x41e083831e8797) (w 0x8da201c42d0805 0x6d2298c20103ce 0xf4420a4533833a 0x65401f815c8a6b))) (q (q (w 0x17c01f85268a6f 0x149e0f6821f0326 0xf8a29cc10f0365 0xf5a1e6c057079a) (w 0x15c01b83dd084e 0xf8e10d852687bb 0xfa2293c53507fd 0x14ee1fd842b8856)) (q (w 0x100229ec2ad05ad 0xab416c440187a6 0x69c04781c08a7f 0x107620f841c811f) (w 0x102a2a0c3a50769 0x15c13f83df0852 0xf9e21383e687bf 0x102e0f481eb08ed)))) (q (q (q (w 0x522a1c19306ed 0x13a400a4545811a 0xb8c04680cc89d3 0x6340c98490819b) (w 0x152604581c08a8f 0x8040e0454b834e 0xfbe21483ee8a9b 0xcca2a7c2fb0579)) (q (w 0xaa415d455184be 0xc642a282c68577 0xd741da45458722 0x15560d281be8aa7) (w 0x147c2abc113037d 0x404096451f83d6 0x17a2acc15f02ba 0x10841fb455b8306))) (q (q (w 0xfce1e983f287ef 0x10860c1813d02b9 0x17a2aec21703a1 0x7620bac17501ce) (w 0x157410b855f8712 0x84c02f455d827a 0x90c12282728ac3 0xe6c1de4563802a)) (q (w 0xe7416d45658436 0xda41de456784be 0x15ae1d283b28ad3 0xa36146828b0765) (w 0x6360c6835d06f9 0xc922b6c355064d 0x149c0dc456f862a 0x15ce0c2815c8ae3))))) (q (q (q (q (w 0x57a2bac13d00bd 0x17a2bbc15d0202 0xa0a2bcc21d043e 0x15f61d3857b8752) (w 0xefa2b0c2110ac1 0xd5426f457f8732 0x160e1cd81d48b03 0xc921f8c3d107e1)) (q (w 0x5dc0ae458584a6 0xaa4166458782fa 0xd341ad857a8b13 0x17a2bdc3b9076e) (w 0x17a0bbc06b02ee 0x61c02f458b8546 0xe942b44187832e 0xec12a82728ad3))) (q (q (w 0x163e04982c68b1b 0xd2c2c8c3170649 0x164e0c2805e8697 0xdd2161c2af0585) (w 0x4740b34595869a 0xc9c09d813f042a 0xd3c19783bd068e 0xdbe1d2831506de)) (q (w 0x15022cbc201076d 0xabc16445998402 0x166e035805e8593 0x3ec0c881ed0479) (w 0x1e417980da8b3b 0x4ac003812e80f3 0x6a410781ee81b7 0x4be21684188257)))) (q (q (q (w 0x15f2164c2fd0591 0xbce2bd83b50516 0x10661dc828b0649 0x14e22cfc35f062a) (w 0xfaa0fac1f5033a 0x4240b543eb883e 0x4e40e9410982f2 0x92c192851a82f3)) (q (w 0x10541c182bb0646 0xffc1ea83d10846 0xe8c1c581b507f2 0x3140aa42bb8552) (w 0xe0e0c9837c8647 0x67415d43a3853a 0xe941d584cf03ee 0x13d4284857d06b6))) (q (q (w 0xae215dc089074a 0x94419243d585f6 0xcdc28d825186b6 0x15f41c5833909fe) (w 0x108e1d284f50a12 0x30a29cc24b0a9d 0x14e4138802f01ee 0x13d4284857d053a)) (q (w 0xf3c1f4825f074a 0xffc1e8841507f6 0x67415d8517036a 0xe9426781f70112) (w 0x2c418643cf8756 0x11bc170856705ae 0xe341c2825f079e 0xaec28b85090752)))))) (q (q (q (q (q (w 0xe0c10340b1874a 0xc9408e82850577 0x12241af859f064e 0xe2c19e83410a36) (w 0x13d4284857d0756 0x147405884ff074a 0x2c61d284b70846 0xaf201ac0350185)) (q (w 0x93415e438d8496 0x302126c08905f6 0x10ac209430f861e 0xf4610084e2879f) (w 0x10621fdc40d04fd 0xcf428d835f0716 0xe9427a85090afa 0x10361d280b107a2))) (q (q (w 0x104e09081e7037d 0x14242be838b04a1 0xe9420684ff09ea 0x105619f851a84a3) (w 0xdea128c3a504a2 0x8641b8805f053e 0x75c0ea8141029a 0x15f41d383850aba)) (q (w 0x1dc20684ff0a12 0x13d422981bf0a46 0x94424481e70382 0x2c4100838f074a) (w 0x39c0bd822a853f 0x79c100823f0a62 0x39c07e4419829a 0x57411f85310082)))) (q (q (q (w 0x103427f851f0832 0x6fc14f84f508a6 0x12241c7820103ce 0xe941d580b104a2) (w 0xe9412884890326 0x9460a081d28163 0x2c61d280b109c5 0xc9214fc3d1096d)) (q (w 0x15f41c5835f04b2 0x142427a80b10a22 0x63415d43d1874a 0x13fc1ad857b053a) (w 0xeac19f833d0912 0x2c4288852d0afa 0x146c28483a709ea 0xa7c0d883a507a2))) (q (q (w 0x1444296857b074a 0x14241d384f50162 0xf4c1f641b1874a 0x63c0c0805e853f) (w 0x63e05381ca8303 0xf2a15dc3810571 0x9ca051c0a50146 0x21c06143818086)) (q (w 0xf460fb81b48797 0xf4e061853b0369 0xae213fc40f04fd 0x8da1f6c1b50a4e) (w 0x7842ae41898312 0x103e1ad83b2881b 0x10661cb83690659 0x5721edc42507b5))))) (q (q (q (q (w 0xf1400044238086 0x1040ae43c5884e 0x48c1934425832a 0xc5418b8370884f) (w 0x106618a84188857 0x147e14d829506f5 0xf061e183850781 0xf0e112822700bd)) (q (w 0x10fa291c1910ab5 0x13f2296c4310682 0x121a23dc47b0676 0x11ee23d83410672) (w 0x85e10c821700bd 0x9be145828704dd 0x74a04dc01f0135 0x2bc2ba4531827a))) (q (q (w 0xae229cc1d503a6 0x2b416c455b8552 0x15761b4837a85b3 0x8ae02d80590455) (w 0x15d61ac811d0651 0xe522bdc36906ed 0xaec0da410b8216 0xbc417683be8577)) (q (w 0x167e1c783be8afb 0x2de1d080b703a9 0x5d205ac0b503a9 0xf1c000417580d6) (w 0xe0612f83808003 0xb3615480a70599 0xf1e1ce825f0659 0x98a2d0c21b0479)))) (q (q (q (w 0xa6c1b84263848a 0x986122826086e3 0xc2a132c24504c9 0x92418f430b8532) (w 0x41e1248106863f 0x51a186c2990619 0xac0a141478056 0x51601581448287)) (q (w 0x2f205cc0290171 0xa405d40bd8052 0xa9614a82a48177 0x5da12ec24304b9) (w 0xa6c21541778536 0x2a601280a88857 0x93a01bc023006d 0x78421042418482))) (q (q (w 0x1086171858c849f 0x1512011c02307b9 0x90c17943dd8492 0xdbe1cb836e85e7) (w 0x14e2012c0250145 0xf8402b40a383ca 0x1d61f2807480af 0x3fe21683f501fd)) (q (w 0x1d21f0c41f0835 0x10a40004075883e 0x92612480148003 0x52121c2430029) (w 0x91400a4247848e 0xf962738014848b 0x521fac4e50029 0x11e400a441b8926))))))) (q (q (q (q (q (q (w 0x10a627a8014883f 0x52216c4ed0029 0x129c00a447989e2 0x129e26980148927) (w 0xa0a00ac4610029 0x2414140118022 0x4e00982828013 0x98a141c43d0505)) (q (w 0xa5c1304263852e 0x99614b826484c3 0xf92122c02d0489 0x110c14142978882) (w 0xf9621f83f48507 0x107a1fac4330835 0x114c214441b8862 0x10a6225842c883f))) (q (q (w 0x13a2216c44f08f1 0x10d42494433888a 0x10fe21d84a6887b 0xf8a00ac42f0029) (w 0xe1c19a43e3843a 0x66c0e443318662 0x1f606c807c885f 0x101206cc3170729)) (q (w 0x4c1fa44418a4a 0x21c0da44438022 0x44004843e888b 0x2421e44618026) (w 0x10a221ec0130022 0x2422144798022 0x124e24b835b0887 0x129e101835d0771)))) (q (q (q (w 0x14d4166830f0571 0xfe41ff812f07d6 0xf5215cc0a70552 0x12b421e430f810a) (w 0x10f6154830e87ab 0x1d2230c4d908c1 0xf3415580d30142 0x5941fd827f0792)) (q (w 0x21c0ce816302c2 0x28621e851480eb 0x8fc11c82190301 0x9241ca40d38406) (w 0x76c0e04163848e 0x76c0df41658342 0xd5424e41818342 0x9fe1aa84b2848f))) (q (q (w 0xd6c009800908f1 0xd6c23043c98a06 0xf261aa83c8879b 0xeca1fdc201098d) (w 0xacc1ca443d86aa 0x13ac22483de88f3 0xc412043df8a02 0xd601a80c3057a)) (q (w 0x15a120c21b0b05 0xfd202bc20d0416 0xf84203420d824e 0xb1e1c882c687c3) (w 0x101e0d581ad0485 0x25a1e8c08307a1 0x6542c94097803e 0x63c1f082cc8893))))) (q (q (q (q (w 0xb360d8843c831f 0xc921f0c28b0651 0xd541da82f30716 0x12b607b80c085e7) (w 0x272209c2010825 0xeda04cc099000a 0x111204ec3a905fa 0xae60cd80870572)) (q (w 0x163a269c02104b9 0xbf416244e584aa 0x134e2698324858b 0xb5c07880770171) (w 0x167c0ea40b985b6 0x2f2273c0e501d2 0x3cc1de40bd81e2 0x13a61b483970776))) (q (q (w 0x8e411b84e702ed 0x162a0bbc21b0736 0x55a276c55d09d2 0xf1a278c19303ce) (w 0x15a218dc3650636 0x87427644f5872e 0x13a41cb8569030e 0x2bc0ec44e9874a)) (q (w 0x6440c1821700be 0xd6c1be41d983da 0x74038857889db 0x58a00ec0030036) (w 0x440048283035e 0x7a42a441af8026 0x4642aa4539834e 0xeb41cc84788a8b)))) (q (q (q (w 0xd861b0854088f3 0xcd61ce825f0669 0x742071c0e30b35 0x93425b41d18abe) (w 0x150628d84ff0a22 0x1526044808308cd 0x2ea2aac1ab0489 0x1040af40eb81d6)) (q (w 0x8f407483be8abf 0xeea2b4c05f0af2 0xef214cc29b0532 0x8da2c1c21d06da) (w 0xac0ae458b841e 0x6942ab458d804e 0x44c08f841e8aaf 0x164e091815e8b1f))) (q (q (w 0x10410b403d807a 0x16362c681d302ba 0x75a03dc07b01d5 0x6ac0bc40eb8282) (w 0x55c00d815c82f3 0xa401581d68b37 0xa2403682a48b3f 0x74a2d1c37706f6)) (q (w 0xcba0ebc1d701de 0x622197c31d0276 0x2dc02f41898406 0xb413040b7842e) (w 0x16961c980b684c3 0x16322d3c2530b21 0x15441c983870282 0x60c2d245518282)))))) (q (q (q (q (q (w 0x97c2a883330322 0xc9a0c8c39f0282 0x40c0b44551870e 0x107a081c21103e2) (w 0x5a628480130022 0xed2108c0a70959 0x804179458d86a6 0x142400481688b4b)) (q (w 0x98e016826282d3 0x110a132c02d04c9 0xd741234443892e 0x125e1aa856e848f) (w 0xc9a249c35d0925 0x6741e84509862a 0x139e11384e687a3 0x15a20c8c1e10321))) (q (q (w 0xb419842998532 0xe6c27345698056 0x7b401f80c689cf 0x6c417e83b28b53) (w 0x94c17182c68b57 0xaa41f642c78b0a 0x7522d6c2fb0112 0xad416c45af83c6)) (q (w 0x16c61c583be85b3 0xdda2d9c34d0771 0x160a144c37b0512 0x14ec0dd45b5871e) (w 0xed414783b68b6f 0x14ee29d80c08b73 0x147a2ddc1e70aad 0x11fe23f84d90326)))) (q (q (q (w 0x11fc1aa833f0a05 0xeac0fd83b488ff 0x60404b816489b3 0x7f40e040978402) (w 0xa5423f83748383 0x4842b642958536 0x11fe04881c48537 0x11fa081c10303dd)) (q (w 0x6842094503823e 0x1a4037815c8827 0x17e14a805e8a3f 0x15821f1c29507c5) (w 0xa540c34561852a 0x28e14a80a2830f 0xf0a2bcc2950af1 0xa540ba43c3852a))) (q (q (w 0x85e14a821682eb 0x42009c2950025 0xa540044011852a 0x34e14a80d28013) (w 0xbca224c2950891 0xa5427442f3852a 0x2de14a80b689d3 0x7620d7c295035d)) (q (w 0xa5400e41d9852a 0x38e14a80e2803b 0x148a2d2c2950b49 0xa540c84523852a) (w 0xa5617f84608323 0x16f6014802b03a1 0xb5a0bbc1770ac9 0xd341e6426384c6))))) (q (q (q (q (w 0xf9600983e4879b 0xdd212ac2550595 0xd8c19442cb86d2 0x94c24b436384b2) (w 0xbfc1af856a8b7f 0x4c004842c8ad7 0xda42b245c18022 0x4400982428b87)) (q (w 0x96612d82590506 0x5a22aac1ad0aa9 0x15520b4c2ff05fa 0xe4c0a083330b36) (w 0x166e1d281768aab 0x28a2e2c0d904b1 0xb2a051c59f0786 0xd5424b826104d6))) (q (q (w 0x1bc1bb42cb8832 0x106622485208787 0x10a22cfc1ff0769 0x171e00480110026) (w 0xa922e4c0110029 0xdd41bb828d00de 0x1be18a8497078e 0x172e07d80f900bd)) (q (w 0x17a2e6c19706f9 0x5040ec45cf8612 0x1576151855c83b3 0x1722037c35500dd) (w 0x172617f80090026 0x9c22e7c5cf077d 0x6ea2e8c01b0042 0x8428445278a4e)))) (q (q (q (w 0xa2c24b835504ba 0x2242ad425d892e 0x2440b1450985f6 0x24421f45d38116) (w 0x14ac15d45d58116 0xeac2cf42bb8a4a 0x167e0fe81be8a57 0x6ea14ac2fd0529)) (q (w 0x68c0e045d78222 0x176e044852e8bb3 0x68c1d585d30381 0x464093842c8383) (w 0x95e12b83288ba7 0x15b212cc2fd04b1 0xabc16245dd862e 0xc5c1a78426858b))) (q (q (w 0x69c04581c2869f 0xb1c04983dc884f 0x11fc20f42c78b0a 0x7ac2ab854b0b1e) (w 0x24409381c487bb 0xc9a23fc545083e 0x97421e454b862e 0x177e0d383f484bb)) (q (w 0x167a1acc35906f9 0x45c20d459f8346 0xfd208bc471024a 0x45c08d8113023e) (w 0xbac15580d6822f 0x46e1cf825081af 0x17a092c03f01a1 0x55a128c4490abe)))))))) (q (q (q (q (q (q (q (w 0xaae2248251027a 0xbae008800907c9 0xc7a1f2c19b0889 0xd74295431f8686) (w 0x106e10085ba8687 0x11ea222c321048d 0x80c1b0455f8292 0x16a607d85a886c3)) (q (w 0xe02272c2e309c9 0xe242aa438185c2 0x7661cf81d88aab 0x28e1cd81e50145) (w 0x58e004801302c5 0x3ae0ee839f01d5 0x13ee19c833709f5 0x49e04881270385))) (q (q (w 0x9520e1c0210485 0xd140f840938126 0x20403980c083e3 0x4dc09a802480e7) (w 0xc9a012c1c90396 0xec40f8408189a6 0x11240208070826b 0x7261e7855a826f)) (q (w 0x372053c0a70a75 0x440b141cb85f6 0xbb41db41638506 0xa341af856e83e3) (w 0x9560ce83ec8487 0x9c21a2c35706e9 0xd341e443578082 0x66c0ce84b886bf)))) (q (q (q (w 0x5d4033815c86eb 0xca417c838c80cf 0xdf20bac2cd06aa 0x724108438d8546) (w 0xec6220842e8393 0x124a131c2e904c5 0x29c29742e9869a 0xf261d2843c814f)) (q (w 0x14ba0abc11502ad 0x6b405a44418a76 0xd461a8854a816b 0x124e0d081db03a5) (w 0x416080810503a5 0x12e621683370851 0x1182269c3ab076d 0x1644271856b0b56))) (q (q (w 0x11da29dc25306aa 0x8422a5c4df067e 0xbf42e4456f810a 0x1726151837a8b77) (w 0x15822f0c0830421 0x158611f823701f6 0x2b615a80ad05b5 0x138a15ac5550235)) (q (w 0xace15982d7060a 0xb5e0e280910859 0x5920c0c2010301 0x86429142db8402) (w 0x14722aac23f0472 0x76c22782010b36 0x151416b45e389c2 0x2540e242d78ba6))))) (q (q (q (q (w 0x15161cc83bc812b 0x145405083cf0add 0xf3e19f84868143 0x174e1e78193046d) (w 0x174e2e982f30a31 0xb5e28c853905ad 0x140e2ab85030859 0x140c243833f05ad)) (q (w 0x40a16bc46d0a72 0x167c1098079026a 0x147203cc1a30bb2 0x2840df810708f2) (w 0x2862f184c30a1e 0x51c19f8425090d 0x69428e821d0af2 0xbf419e84fd0142))) (q (q (w 0x178c190844f0b82 0xd342e985b905ae 0x1702050c1b1076a 0xee41d483a706b6) (w 0x1702050c0a10b2e 0x1462081c3a9074e 0x16c2050c0a10b4a 0x8040504107870e)) (q (w 0xcfc1aa85188143 0x121c10081b1076a 0x28627080a103ce 0x157a09ac3170b81) (w 0xf8c13141a384ce 0x16b41c381070a2a 0xbb4177850f0102 0xd9c14385c10b56)))) (q (q (q (w 0x99c227851d059a 0x6740c9837706fa 0xd5427084d9099a 0x28425a81a3090e) (w 0xa1c2be85c08347 0xdf41bb822d06ce 0xbcc28e82cd0732 0x3dc053851506aa)) (q (w 0x7b4261846d0106 0x64c05084b503c2 0xe6c0a3421389c2 0x15dc0ae851d0532) (w 0x40c1e9802f0b0e 0xe34266829d033a 0xd5426c837d06ee 0x13f4227808301ee))) (q (q (w 0x64c05084b50346 0x1452081c21309c2 0x33c28782e10b5a 0x93c05585cb019a) (w 0x10c05084b5089e 0x161c1aa8376819b 0x15dc21680cd028e 0x11b4021815d007a)) (q (w 0x13840c982130206 0x8f201ec1a309fa 0x1334127820f0b96 0xf40cd819d0986) (w 0x84c081846d0086 0x13f405084b5089e 0xf627081930346 0xb8c1298355058d)))))) (q (q (q (q (q (w 0x3360d184fd089e 0x32411682d5020d 0x7c01d80d104e6 0x172c19283190252) (w 0x153c0ba85830496 0x145429a82e10732 0x6740fa85ad07fe 0xd8426c849f099a)) (q (w 0x14740d8835505e6 0x113c066850f0112 0x12d40d184fd09c2 0xee01e84870142) (w 0xdfc20480ff0789 0x20c187803500ea 0xfac087819d01ee 0x15ac09a40358a6a))) (q (q (w 0xd428785850b56 0x37c03980d50096 0x147416682f901ba 0xcc0a583eb07e2) (w 0xf4c1fc83ff0062 0x133424f819d07a2 0xd5417984d90406 0xec236808301ee)) (q (w 0x68c27e803d090e 0x12d428284ef089a 0xc628c84e10142 0xd5426c81f70999) (w 0xce27080a1096a 0x16a41c6808d0101 0xdc421582170502 0x10342e585a1047a)))) (q (q (q (w 0x64c1aa83770156 0xee09c8156806b 0xc201ec0390b25 0x162a018c5190066) (w 0x16d4051403383f6 0x16841cd859d0b96 0x1474025c1e10326 0x147203ac4e1089e)) (q (w 0x1d627080750436 0x174413b82d104c9 0xefc02082a30042 0x6240d880fd025a) (w 0x139c0bc844f0556 0x64c2d0839b0436 0xc840f080750a3a 0x1d605084e10062))) (q (q (w 0x1d4018833d09f9 0x1564210850e80eb 0x99428a80430b5a 0x172c1b685450b46) (w 0xc8422783e3047a 0x28425a819b0062 0x6c428e80750986 0x80c270819303da)) (q (w 0x3ec2bc408189c2 0x7b40408237047e 0x14742708193089e 0x10bc09880668103) (w 0x20c29783f90806 0x8dc11f82090af2 0x12d42708193089e 0x147403a84c30142))))) (q (q (q (q (w 0x1702033c08108da 0xefc1b3830509da 0x29c28a83990a8a 0x13840c9806d0106) (w 0x1d426180a1096a 0x20423681b10a3a 0x15fc28a40a381ea 0x20c07e80a701d2)) (q (w 0x3d423680a1096a 0x130c27082330146 0x2040d8851d00ea 0xd6c027406780ce) (w 0xe3409b801d031a 0x4c427e81590546 0xbc201842f067a 0x3dc1e883d307f2))) (q (q (w 0x87c2bc84cd0106 0x19c11d8209042a 0x13840c98031089e 0x130c05084b50336) (w 0x204236851d00ea 0x5c0b08022803b 0xd6c022804f02de 0xa8c1c681370692)) (q (w 0x1160a4806100b2 0x1661cc85790b9d 0x16402282310145 0xfdc27e83990b06) (w 0xff419e8515014a 0x444053844107a6 0x127c04180f707a2 0x740fd8203099a)))) (q (q (q (w 0x14740d8808108da 0x64c0188505089e 0x1d4261819b09c2 0x158200ec0a1096a) (w 0x7dc25a404583da 0x154a033c01d0142 0x13340fc849f0756 0x12d400e81f300ce)) (q (w 0x7601883cf0142 0xefa018c2030b19 0x19e1cd83a50436 0x740f0833b0861) (w 0x6c410d85c30b7a 0xc005843b083e 0xa0a03ac437001a 0x64c0ac408185fe))) (q (q (w 0xb72015c02b004e 0xa9c15484470732 0x15a2014c02d0052 0x112a050c4b906d2) (w 0x10c2051c3c9067e 0x129c09680a30056 0xe94001800d0b2e 0xc005843f0792)) (q (w 0x202015c453001a 0x64c296408185fa 0xb4013827106fa 0xac143828b051e) (w 0xfb40f983b4804f 0x166421a819b0112 0xa417882f900ea 0x20421982ed083e))))))) (q (q (q (q (q (q (w 0x3400580030056 0xc00580a08053 0xa41aa802b801a 0xc0138283083e) (w 0x9e21d800d0016 0x59c1a383170055 0xd341b3803109b2 0xc005843b083e)) (q (w 0x9c1d3805d001a 0x2e290801c8007 0x72006c32b04c9 0xda400e4027862a) (w 0xae196801c8053 0x72016c3330039 0xcac0a340318662 0x1d6195814480bb))) (q (q (w 0xf8a040c39f0039 0xe7400e40a18656 0x2961cb801c8147 0x72064c1410039) (w 0xd9400e40cd863a 0x3561b5801c819f 0x7206ec25f0039 0x4fc00e40e98276)) (q (w 0x3fe2b3801c81eb 0x11ea081c36f0039 0x15ec00e41078656 0x4b6274801c821f) (w 0x7209ac4970039 0xc6c00e413789ea 0x4ee1e3801c8273 0x7209fc3350039)))) (q (q (q (w 0xe0400e41418322 0x51e165801c828b 0x720a5c4190039 0x16fc00e41578aba) (w 0x1be037801c82c3 0x720b3c1d90039 0x46c00e416f84ba 0x3ae075801c8237)) (q (w 0x720bac32b063d 0x90c00e4179865e 0x7615a801c8313 0x8fa01ac32b0069) (w 0xd5a0c6c20103ce 0x20c25641918546 0x17e001805e8347 0x61a050c0030141))) (q (q (w 0xc10b41878006 0x7d6001856283b3 0x34a109c0030491 0xc22440d38006) (w 0x8ee0018406842f 0xa62096c0030259 0xc05b42438006 0x38e00180e2816f)) (q (w 0x502124c0030a45 0xc0bb41418006 0x52e001814a82ef 0x59a12ec0030b95) (w 0xc2cd41678006 0x70600181c084bf 0x70a128c00304a1 0xc01a41c38006))))) (q (q (q (q (w 0x12e001804a806b 0x11202cc00300b1 0xc2aa40458006 0x394035805e8007) (w 0x6e2035c23902e6 0x2bc02f40e583ee 0x46e0f2811a82e7 0x16820dcc0af03a1)) (q (w 0x7e42eb426383c6 0x12e10d804a84cb 0x762133c1d90479 0x51a138c01d007e) (w 0xdda037c02900de 0x51e0c9834d019e 0x4ac11c818301c5 0xeac0fd8033041e))) (q (q (w 0x684093403383c2 0xe9403740e383be 0x2b606e80ac80df 0xef2093c0270729) (w 0x108a0efc0a50052 0xc64109420f83da 0x10940ec801c84ef 0x7606481e10326)) (q (w 0x161207dc0fb0249 0x5f402e4125804e 0x28c06e80b88503 0x5c408481588173) (w 0x55a032c06500d2 0x9c40054109866e 0x4f4191840c8017 0xf44264415784ba)))) (q (q (q (w 0x56626b835509b2 0xf2417c80f70625 0x107414982910a0e 0x9720acc15907fe) (w 0xd5411e837706da 0x141c0c981ed0142 0x2860ac846509ae 0x11f20acc193041d)) (q (w 0x1402050c33b0142 0x1402050c0a1066e 0x141c050833d00de 0x28c06e802c80df) (w 0x7ec0c98044805b 0x135c0968506808b 0x44004829684e3 0x33c2ca42838026))) (q (q (w 0xa3e14783e08517 0xd12049c2e30125 0x7840014291853a 0x2b617080ac8007) (w 0x2a07dc1ed01f5 0x7b40ab400b83da 0xd60f6803482af 0x9d413982850011)) (q (w 0xa1610084d684eb 0x5bc17e834d0505 0xe942dc83b5076e 0x1402141c2710a0e) (w 0x9c427b8283067a 0x13dc03784ab050a 0x16941ef406f84e2 0x1540298051066e)))))) (q (q (q (q (q (w 0x12ac13e827b04f2 0x14626b806f0142 0x4a2029c121084d 0x8a02ac005001e) (w 0x14402b402380a2 0x96028802480af 0xaf2028c33909a9 0xc9c125810d0a4e)) (q (w 0x14cc267406f864a 0xd5417984d903e6 0x153c20b840109c6 0x7cc03740a18112) (w 0x10f4179802705f2 0xcec19f851b06aa 0x1052138c0870162 0x12dc10083b506aa))) (q (q (w 0x9c627180b104e2 0xcec19f81610a35 0x9c4288834109fe 0x9c61a6816882c3) (w 0x14a13cc3010b65 0x61402e405383d6 0xe401e80e302b6 0x1e09081eb000e)) (q (w 0xe6271820107b9 0x68406481d70295 0x32607a8572807b 0x39c03c822b01f9) (w 0xd740c68079846e 0xed40f380390326 0x138c05882010b2e 0x163c04a841e81c7)))) (q (q (q (w 0x79c100808f0aae 0x38c28884e3011f 0x76429880b6812b 0xcdc07540b78742) (w 0x25c28d816500ee 0xe404784130402 0xe627180950342 0xecc0b482c10b21)) (q (w 0x138a047c1b106aa 0xcfc2448337028e 0x2560d883b302d2 0xb7c26285e10a2d) (w 0xcdc27184ff003a 0xfac19f833d0912 0x5a4269409787fe 0x994250835303fe))) (q (q (w 0x25404b83d1099e 0x23e041808f0a36 0xfea04ac5770501 0x60c12e409783fa) (w 0x334074802c81c7 0x3a60b68206805b 0x99a075c2470769 0x5540ab80f5807e)) (q (w 0x59c00540fd83ca 0x52e176830a8017 0x79407d81730195 0x38c0ab40cb84ba) (w 0x92411781b881c7 0x38c00181e501fa 0xfc0a8826681f7 0x38e07d80e303ca))))) (q (q (q (q (w 0x794071819302bd 0xfc0ec81d081c7 0x3ee07181e5029e 0x31a072c19d01c9) (w 0x3f60f2840d04ba 0x107a046c0ab011a 0x6e2025c08d0096 0x15dc124808d8432)) (q (w 0x40607181e50202 0x17c0ae81cd0b39 0x7c07e80af0492 0x93c07181e50096) (w 0x644172404b8202 0x2bc059805f001a 0x8400f80fd0196 0x12c12780e30016))) (q (q (w 0x2ac12085108167 0x12c0598433035a 0x1562025c1e50202 0x7c0a6800b006a) (w 0x12c15b81e50136 0x34c07e80e3037a 0xc0f2813d04ba 0x8f2001c13d04ba)) (q (w 0x4f412e8003039a 0xe071814d03ca 0x794046824902b9 0x31407a40038006) (w 0xc07d80e302a6 0xfc02f400383ca 0x156415185d08017 0xd610b825100be)))) (q (q (q (w 0x12e28480890ae1 0x15941e083ad0615 0xbf4161409b8436 0x316079814a8167) (w 0x3fc29e80f10619 0x2340c340cb81ba 0xc12e807504c6 0x46410640d383c6)) (q (w 0x15ac2d5844281c7 0x127207ac4a106aa 0xd9c07a80fb866e 0x86c1d281370aca) (w 0x32a07ec4990922 0x110a065c2ad05be 0x94c17f82fd0696 0x3f425040ff859a))) (q (q (w 0x40610d84a081fb 0xcfc24e41198922 0x1242071c0e30297 0x5dc250414d8302) (w 0x1ac11b414f8922 0xe140e9806b83aa 0x53e248814f071e 0x12720a8c1fb0921)) (q (w 0xc1419b82e90652 0x153c24d824b03be 0x3f424880670a12 0xffc29a84a10362) (w 0x544247819d036a 0x534245814f03e6 0x3f40a6848b0112 0x3ea080c4910202))))))))) (q (q (q (q (q (q (q (q (w 0x4141fa84710246 0x4641d080b50202 0x111419240fb8676 0x70c1c981a101b6) (w 0x41424880fb0282 0x40408c83a1016a 0xb3c0d88126829b 0xb6c06e80db04e6)) (q (w 0x3ec0a0814d03aa 0xfd40e1801f0036 0x12441d080b5020a 0xfd205ac1190202) (w 0x41416d801f00ee 0x464080849101b7 0x20619d808081f7 0x2ec07880670941))) (q (q (w 0x11c404080fb00aa 0x2fc05a81010922 0x162418880c080ab 0xfe41ff812f07d6) (w 0x123c1d5812a80cf 0x6dc0dd819d03e6 0x3f4248808700ce 0x45c03b82da80cf)) (q (w 0x1540a480670916 0x434248809f00f6 0x2fc05a849b0202 0x7cc0cc85ac80ab) (w 0x1244250825f0482 0x15405a849b01fa 0x68412084a080cf 0x124402a80670916)))) (q (q (q (w 0xe6c06d824080ab 0x46408081a10942 0x34c01440678922 0x1de248809b06da) (w 0x15422b80b5015e 0x464080839b020a 0x31c07c807680f7 0x4a400f801b00f6)) (q (w 0x2d408c839b020a 0x115c001810100ce 0x6e250849100aa 0x6c24a8339026d) (w 0x6e24884a10436 0xcec24e8445021d 0x11c411a84a1067e 0x156248801b03c2))) (q (q (w 0x6c0f0814b08e1 0x6c41da401b8922 0x15400d844500cf 0x1560d285de8037) (w 0x127203bc0a30195 0x3d203dc33701fe 0xce424e84710206 0x1284248833d0682)) (q (w 0xcdc0964081892a 0x124403d812c810f 0xdda03dc4a10102 0x3b418540818a8e) (w 0xb1403b409b85ee 0x15203bc2ad0172 0x8040e281bf0122 0x45a02ac49103d2))))) (q (q (q (q (w 0x115c29c805501c6 0x125202ac4910402 0x1e41db4091867a 0x64c1d481e7031a) (w 0xcdc1748471025a 0x2fc2488201067e 0x15600d80550122 0x1e624885990941)) (q (w 0x15603c8055048d 0x1e6248833b0259 0x16419b82470719 0x11c42a3812d0b06) (w 0x166248839900f2 0xce419e8247021d 0x12541a084710a8e 0x1ec24c80b100b2))) (q (q (w 0x21c24840598942 0x1642d6849a80f3 0x122c0cd807b0932 0x6e00d848d00aa) (w 0x6c0f982f30939 0x3aa02ac4a100f2 0x6c0f980910362 0x82411e401b80aa)) (q (w 0x33c1e182a480ab 0xbfc02880598516 0x1e60d883b3052a 0x1e203dc3210b01) (w 0x92203cc07b0a76 0x1ee11c823f043e 0x8da043c2030035 0x1ec12e821d0306)))) (q (q (q (w 0x14ac00d407b83da 0x2c617f840e8123 0x12a205ac1b102dd 0x17205cc4b3067a) (w 0x16c03480bb8aee 0x6a02dc2a50a3e 0x7dc2d640c1823a 0x20c2db40cb833a)) (q (w 0x33410940cf8bc2 0x36e0fc85ac81a7 0x4c00480110489 0x4d412c80b48027) (w 0x4cc21740b5859a 0x159422f40e38416 0x3ae19c8029074a 0x52076c25f08dd))) (q (q (w 0xb3401d85bb069e 0x5622f81e10326 0xac406c85bb0599 0x560d88015035a) (w 0x160c23181090485 0x64c23781b101d6 0x117c0f0801508d6 0xb341a585ba802b)) (q (w 0x118c075846e8077 0x3ae19f845481b3 0x94c01d4015802a 0x5606c801508d6) (w 0x2da01dc33b08a9 0xec0f08193071a 0xe4c086804b08d2 0x7cc09a83250652)))))) (q (q (q (q (q (w 0x11740ce81b1076a 0x169422c835509b2 0x105c20081b48077 0x7cc01d824b0a9e) (w 0x22426c845d033a 0x119c1aa81b1076a 0x117c2d28459002a 0xcdc00e403b81b2)) (q (w 0xffc29a824d08c6 0x6c044811101ca 0x119c100820308b2 0x117401d846b002a) (w 0x784076845f0066 0xec23580eb08be 0xee102801a802b 0x6a025c18b0035))) (q (q (w 0x5c400d40b786ba 0x13e0b6804e81b3 0x6a072c16d0ab1 0x15d400d40eb86c6) (w 0x3c61a8801a81db 0x6a07ac3430035 0x19400d40f986b2 0xd60b680348037)) (q (w 0x11aa032c16b01b1 0x57206cc5130572 0x84428b40bb8176 0x13fc00e84c500ee) (w 0x20c05f833d066e 0xce427f401d811e 0xd540b485a7028e 0xfac00e851b087a)))) (q (q (q (w 0x131200ec1b107fe 0xf4429784cf0066 0x38c05440778106 0xfbc00083e701ae) (w 0xdc01183d907ae 0x9a400c80df00c6 0xbec284807301c2 0xf2c0e5830f0a9e)) (q (w 0xfc429a85110346 0xffc00e840307d6 0x13cc228807707f2 0x138c04181610912) (w 0x6605b80668003 0x600081f303f2 0x7601c833f0911 0x12dc01c81610911))) (q (q (w 0x19a000c0f70002 0x512011c0b70076 0x2b40fa40398496 0x11ba016c043005a) (w 0x7428d40018002 0x7a429c847e803b 0x138c000801d0402 0x92c0508510803b)) (q (w 0x13fc1aa8135024a 0xcec19f83410a36 0x201dc01d096e 0xec24484c50006) (w 0x9c41db406389c6 0x392033c1b1076a 0x13fc0b480430126 0xc8419b833d028e))))) (q (q (q (q (w 0x74271819303da 0x19e2718067010e 0xcdc2a080390a9d 0x145c2ed83ff0a6a) (w 0x11426780cb03ee 0x7425b808909c6 0x19c288832100c6 0x4342ee81688073)) (q (w 0x66c2ed81b30a22 0xbcc0f982cd00c6 0x152033c01d096e 0x4c40be842f04ba) (w 0x14dc10782a480ab 0xa1c02a819303da 0x7b40c9838306ee 0x149420284e306aa))) (q (q (w 0xe428d82cd00ce 0x76031801d096e 0x1222016c0a30059 0x6000801d0076) (w 0x37401682b304e9 0xb8402181390146 0x31c16980bc803b 0xcec242402d81a2)) (q (w 0x20c2574039866e 0xbf4166403b810a 0x18e15185cc80ab 0x19e06a817b0061) (w 0x37a039c07b0001 0x124a03bc08501ee 0x1ae0ed81a100d6 0x1ee26e85290961)))) (q (q (q (w 0x232047c12304ad 0x6541c6408d83c6 0x2862a380f88127 0xf2051c1950b91) (w 0xbec03b403d83ba 0x6e025801a80ef 0x2025c2df0a7d 0xe6c00040a9875e)) (q (w 0x2f61cc8000815b 0x205fc3ad0001 0x88400040a5814a 0xa601480008197) (w 0x2068c3670001 0x86c00040d586da 0x37610a800081af 0x206fc3090001))) (q (q (w 0x89c00040e1860a 0x3e6112800081c7 0x207dc21d0001 0x88c00040fd843e) (w 0x406183800081ff 0x2081c3c10001 0xefc0004105877a 0x61dd80008213)) (q (w 0xdea087c0d50209 0x7ec0f74111842e 0x62402c41178352 0x1660d880b506aa) (w 0x2ca05ac0cd0215 0x1302059c26b04da 0x14ba066c4bd067a 0x33405c85490762))))))) (q (q (q (q (q (q (w 0x8400f802d0592 0x50c072815f000a 0x9840188131016a 0x1a40d782f501c2) (w 0xddc144837b069a 0x35c06e82090002 0x3ec02f85c900b2 0x21c0f980fd030e)) (q (w 0x414118822d0402 0x7e05281b10052 0x861ad82a106f1 0x2741da834d035d) (w 0x17c010801f04f2 0x37406b818701f6 0x6c4014810501fa 0x34c015402d814a))) (q (q (w 0x2600480130022 0x3ec02f8021005a 0x6c408280fd030e 0x40f88029014a) (w 0x7c01480a50362 0xbb41a680088023 0x8400885970a52 0x3f407d818700be)) (q (w 0x6c401481050002 0x35c0844009814a 0x3ec02f4011815a 0x2ec01f801381fa) (w 0x65c11e401f82fe 0xae01481048043 0x1712016c0290001 0xc615f825b0476)))) (q (q (q (w 0xfe06b80ad0209 0x74a034c33b0011 0x44c214409d81f2 0x32c0ea40b5823e) (w 0x13ec01640b9815a 0x2b4035402d8362 0xcec014406b81ae 0x121405a84f08197)) (q (w 0x406a80cb00ba 0x6940d383890012 0xed41af82ed0342 0x137c1c785970402) (w 0x1a603484de80bb 0xe542ad80bd0a25 0x106c2a6817500fe 0x1434034848503ce))) (q (q (w 0xd7c17c82fd05de 0x1740d883b50b2e 0x1fe26f82010012 0x2f4235856f0a25) (w 0x143405a83950116 0xbbc2a681bf02ea 0xd7c0f3841b05fa 0xed42cb84c1090a)) (q (w 0x8040d8806b00d2 0x2403f8417053e 0x95202ec05d09be 0xbec15484cb03e6) (w 0x144c08b83b90112 0x38404d82ed0a1a 0x12cc06b80110b56 0x4a034c3a900ba))))) (q (q (q (q (w 0x384016810900c6 0xea406d8513017a 0x12cc03484c10336 0x21c2d5850d00ba) (w 0x13ea016c3a9076a 0x171c00480390746 0x3442a1402d805a 0xb6004802d0072)) (q (w 0x392034c09506ed 0x22035c4e50086 0x91c01640398072 0x17425981f900ff) (w 0x25607085128117 0x384084801f0001 0xd7c05e80090326 0x6c401680db0a26))) (q (q (w 0x12cc001837503da 0xe40398087008a 0x1ac27d401f80ba 0x240c9835f055e) (w 0x1cc043801f0a1a 0x17401c802d03da 0x8cc0278070803f 0x10401280bb002e)) (q (w 0x4c07d837300c2 0x42400084fb0412 0x240c9835b01c2 0xfe405e835f0806) (w 0x71c0cd83e501b2 0x6c401c802d09d6 0x174259807f0116 0x25200bc01f08d6)))) (q (q (q (w 0x132c0ce835f0b5a 0x5c26080330022 0x12cc0d88039005a 0x13ea00bc08b00ba) (w 0x2f400480e10096 0x1104289809f06be 0xb407b8083014e 0x7c235805d0966)) (q (w 0x5e00b850d0116 0x40427d800d0069 0xd7c00480d501c2 0x3dc04183d3005e) (w 0x4401f84cb033a 0x5c260803303c2 0x7c235808b00fe 0xe401684b30362))) (q (q (w 0x43a00bc4df00ba 0x20200fc0a901fe 0x4f404e402d8052 0x6ac2d7402f815a) (w 0xce057808d00ea 0x5201ac0290275 0x2940154015815a 0xac06280008057)) (q (w 0xcdc01640398052 0xb62a58017016e 0x31a020c1010601 0x422022c0ef01ce) (w 0x38c005404b81be 0x68401e811b005e 0x5a005c0a503d6 0x3a41db402f866e)))))) (q (q (q (q (q (w 0xe4079805f01fe 0x7401580a30002 0x6c401780a50052 0x8a200ec54b005a) (w 0x6c40e0802b008a 0x3240bc85d5014a 0xbc05280290016 0x524021801d0816)) (q (w 0x63c26d400b8a96 0x4fc059819f09ba 0x19c1e684bb098e 0xddc07c80ff02f6) (w 0xc0c10b805f0222 0x28c000820901e6 0xa405281b10056 0x152c005845f005e))) (q (q (w 0x135419e80168017 0xcc02f400b8016 0x35c056825d0042 0x6c401f401783c6) (w 0xf5200bc01701aa 0x761bb85ab01a2 0x860cf80570049 0x2601780090015)) (q (w 0xdda005c0870031 0x384084401981aa 0x22012c0bd017e 0x94c00440298642) (w 0xb609080088057 0x22017c3550011 0xca40044033862e 0xfe08a8008807b)))) (q (q (q (w 0x22022c02904fd 0xa42c0404f859a 0x15e17980088053 0x2202ec29b0011) (w 0x15b400440618aa2 0x1ae076800880cf 0x22038c0f10011 0x28400440738522)) (q (w 0x1fe047800880eb 0x22040c3250011 0xa3c0044027804e 0x1be0378008810f) (w 0x22029c0530011 0x16940044007800e 0x1e603c80088117 0x22046c0eb0011))) (q (q (w 0x1774004408f8182 0x15602a8008812b 0x2204dc2770011 0xc4004405980b2) (w 0x7e4014806e8013 0x13a014c08905f6 0x29401380350072 0x36a013c0590362)) (q (w 0xc622d84690336 0xe2c1c9803302c5 0xcec2394033870e 0x6402f4035804e) (w 0x4c0258019830e 0x16ac019403980c6 0x6c401780b10102 0xe2015c02b0067))))) (q (q (q (q (w 0xe605e81b1005e 0x6c4285806f00f5 0x12bc0e484a28097 0x33c25f40598076) (w 0x434025805900de 0xbb4084838700c2 0x34173826f0602 0xe417c801303e6)) (q (w 0xbc027806300ae 0x9c015803b0362 0x34173826e8077 0x13c01c82ed0602) (w 0xac0d8803b0022 0xe4018400d804e 0x3400a846708b2 0x36045802b0016))) (q (q (w 0x10c0c9806902b1 0x56013802f03da 0x6403980410205 0x13c03180cb0026) (w 0x1202009c473008a 0x120a00cc0270676 0x11d401c819b01b6 0x5400980190676)) (q (w 0x3401580270016 0xe00180168017 0x22c013800d0016 0xdf4143805a8017) (w 0x2c017804f0326 0x4e0f6800d804e 0x1b428f81cf0479 0xcc1be8009054a)))) (q (q (q (w 0x13c0c980550162 0x7840d8800b005e 0x16401284b08013 0xa1c068801d07aa) (w 0x341c18377045a 0x6c401783b50326 0x116401a804f05f2 0xbac01284f8802b)) (q (w 0x20c07b80a70672 0x5e01381f30016 0x2c00b833908c5 0xce425e4017804e) (w 0x8b414380d1002e 0x64c006838306ee 0xbc1da804f0016 0x5408380270362))) (q (q (w 0xc02006c0270016 0xbc0048383050e 0x441768107009e 0x6c4005804f001a) (w 0x4c0834009804e 0xc013800b0012 0xe04580270012 0x154230400980f2)) (q (w 0xc047808d00e2 0x12941e884c68017 0x105c01180910802 0xc04280b70a9e) (w 0x1ac005824b09b6 0x11da005c00308be 0xc005800d8676 0x1f404d400b804e)))))))) (q (q (q (q (w 0x24c03f805f013e 0xfa426a801f0346 0xe441c9833901d2 0xbc1da82bb070e) (w 0x2640fc80290362 0x2c17d8085094a 0xc00484db08be 0xf6c0104011804e)) (q (w 0x11c07180370976 0x1dc049805f0092 0xfcc26a80d50186 0x40848403053e) (w 0xbb420884170672 0x25c12583010a9e 0xf4030808703e6 0x524008802d076a))) (q (q (w 0x21407b843909a2 0x136c027802f0362 0x9c22f800b0012 0xc013800d0006) (w 0x2400184da8003 0x10fc01f80668013 0xc017807f0136 0x9c19d847700a2)) (q (w 0x134032400b8006 0xa341bb801b01aa 0x23c2a38075012a 0x340d8802f00d6) (w 0x2c007800501ea 0x17a002c0270006 0x24c17082d901be 0xe1c00f80510002)))) (q (q (w 0x36c01480e909ba 0xed400584bb0336 0x140d8802f094a 0x2601380090006) (w 0x6b40f280b901d1 0xed400580090156 0xc00281b1005e 0x9c001800d0002)) (q (w 0x2619d8026800b 0x2001c00308ed 0x1c013400b80a6 0x26c02e40018002) (w 0x6002800b0002 0x80090005 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2481342 : (runProg 5 (evenMask 217) (s2481342,get4 s2481342 0) p2481342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h32 h44 h48 h56 h58 h59 h60 h120 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u64 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u188 188)
  have u52 := (R (R u60 (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) 60) u188 188)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u48 Z3270 48) 60) 64)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2481342 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u126 Z1539 126),Z3570,(R (R u1 Z18 1) u5 5)⟩,⟨Z443,(R u101 Z1892 101),Z3990,Z443⟩,⟨(R u65 Z840 65),(R (R Z2377 u78 78) u112 112),Z4120,(R u65 Z840 65)⟩,⟨Z1210,(R u57 Z2928 57),Z1210,Z1210⟩⟩,⟨⟨(R u65 Z71 65),Z1592,Z3830,(R u65 Z71 65)⟩,⟨Z494,(R u120 Z2053 120),(R Z4016 u63 63),Z494⟩,⟨Z905,Z2541,Z905,Z905⟩,⟨(R u121 Z1265 121),(R u121 Z3041 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z186,(R u37 (R u1 Z1666 1) 37),Z3919,Z186⟩,⟨(R (R Z569 u28 28) u44 44),Z2154,Z4044,(R (R Z569 u28 28) u44 44)⟩,⟨Z952,(R u60 (R u52 Z2667 52) 60),Z952,Z952⟩,⟨(R Z1337 u122 122),(R Z3261 u128 128),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨Z334,Z1813,Z3947,Z334⟩,⟨(R u7 Z716 7),Z2258,(R Z4074 u32 32),(R u7 Z716 7)⟩,⟨Z1025,(R u126 Z2797 126),Z1025,Z1025⟩,⟨Z1425,Z3385,Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1553,Z3632,(R u65 Z23 65)⟩,⟨(R u14 Z459 14),(R u101 Z1934 101),(R Z3998 u63 63),(R u14 Z459 14)⟩,⟨(R u65 Z849 65),Z2427,(R Z4131 u63 63),(R u65 Z849 65)⟩,⟨Z1219,(R u121 Z2938 121),Z1219,Z1219⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1600,Z3868,(R u71 (R u65 Z125 65) 71)⟩,⟨Z519,(R u57 Z2067 57),Z4022,Z519⟩,⟨Z911,(R (R Z2593 u116 116) u122 122),Z911,Z911⟩,⟨(R u121 Z1274 121),(R u126 (R u121 Z3137 121) 126),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u14 Z264 14),(R u101 (R u65 Z1704 65) 101),Z3927,(R u14 Z264 14)⟩,⟨Z594,(R Z2168 u122 122),Z4054,Z594⟩,⟨Z970,Z2753,Z970,Z970⟩,⟨(R (R Z1363 u28 28) u59 59),Z3321,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z367 71),(R u52 Z1834 52),Z3952,(R u71 Z367 71)⟩,⟨(R u71 Z740 71),(R (R Z2275 u112 112) u124 124),Z4086,(R u71 Z740 71)⟩,⟨(R Z1072 u69 69),(R u120 Z2837 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1432,Z3433,Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1581,Z3707,(R u65 Z32 65)⟩,⟨Z480,(R u37 (R u7 Z1962 7) 37),(R Z4002 u32 32),Z480⟩,⟨Z882,(R u64 (R u48 Z2445 48) 64),(R Z4139 u63 63),Z882⟩,⟨Z1225,(R u121 Z2942 121),Z1225,Z1225⟩⟩,⟨⟨Z155,Z1635,Z3900,Z155⟩,⟨Z526,(R u121 Z2100 121),Z4026,Z526⟩,⟨Z917,(R Z2643 u116 116),Z917,Z917⟩,⟨Z1288,(R u121 Z3149 121),Z1288,Z1288⟩⟩,⟨⟨(R u7 Z306 7),Z1750,(R Z3937 u63 63),(R u7 Z306 7)⟩,⟨Z598,Z2201,(R Z4065 u32 32),Z598⟩,⟨Z1002,Z2786,Z1002,Z1002⟩,⟨Z1388,Z3337,Z1388,Z1388⟩⟩,⟨⟨Z386,(R Z1867 u116 116),Z3980,Z386⟩,⟨(R u71 Z749 71),(R u101 Z2310 101),Z4094,(R u71 Z749 71)⟩,⟨Z1125,Z2858,Z1125,Z1125⟩,⟨Z1498,Z3456,Z1498,Z1498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1585,Z3716,(R u1 Z39 1)⟩,⟨(R Z489 u78 78),(R u101 (R u71 Z1999 71) 101),Z4008,(R Z489 u78 78)⟩,⟨Z899,(R u121 Z2523 121),Z4153,Z899⟩,⟨Z1235,(R u121 Z3037 121),Z1235,Z1235⟩⟩,⟨⟨Z181,(R Z1655 u128 128),(R Z3909 u32 32),Z181⟩,⟨Z540,(R (R Z2140 u44 44) u58 58),Z4034,Z540⟩,⟨Z945,(R u60 (R u52 Z2655 52) 60),Z945,Z945⟩,⟨(R Z1313 u58 58),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z1755,Z3942,(R u71 Z320 71)⟩,⟨Z637,Z2219,(R Z4069 u32 32),Z637⟩,⟨(R Z1019 u116 116),(R u120 Z2792 120),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1392,Z3352,Z1392,Z1392⟩⟩,⟨⟨(R u65 Z418 65),(R u37 Z1873 37),Z3986,(R u65 Z418 65)⟩,⟨Z790,Z2329,Z4106,Z790⟩,⟨(R u71 Z1167 71),(R (R u120 Z2909 120) u128 128),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u14 Z1517 14),Z3563,(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z1541 126),Z3572,(R u65 Z19 65)⟩,⟨(R u14 Z452 14),(R u101 (R Z1904 u69 69) 101),Z3991,(R u14 Z452 14)⟩,⟨(R u65 Z843 65),Z2382,Z4121,(R u65 Z843 65)⟩,⟨Z1213,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1213,Z1213⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1594,Z3833,(R u7 (R u1 Z89 1) 7)⟩,⟨Z496,(R u120 Z2056 120),Z4017,Z496⟩,⟨Z906,(R u52 Z2544 52),Z906,Z906⟩,⟨(R u121 Z1268 121),Z3105,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z187,(R u101 (R u65 Z1692 65) 101),Z3920,Z187⟩,⟨(R (R Z572 u28 28) u44 44),(R Z2164 u122 122),Z4045,(R (R Z572 u28 28) u44 44)⟩,⟨Z964,(R u101 Z2732 101),Z964,Z964⟩,⟨(R Z1338 u122 122),(R Z3262 u128 128),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z1814,Z3948,(R u7 Z335 7)⟩,⟨(R u71 Z733 71),Z2264,(R (R Z4078 u32 32) u63 63),(R u71 Z733 71)⟩,⟨Z1028,Z2798,Z1028,Z1028⟩,⟨Z1426,Z3390,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1564,Z3663,(R u65 Z25 65)⟩,⟨Z469,(R u101 Z1936 101),Z3999,Z469⟩,⟨(R u65 Z851 65),(R Z2430 u112 112),Z4132,(R u65 Z851 65)⟩,⟨Z1220,(R u121 Z2939 121),Z1220,Z1220⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1605,Z3875,(R u71 (R u65 Z126 65) 71)⟩,⟨Z522,(R u57 Z2074 57),Z4023,Z522⟩,⟨Z912,Z2594,Z912,Z912⟩,⟨(R u121 Z1276 121),(R u126 (R u121 Z3138 121) 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u14 Z267 14),Z1712,Z3928,(R u14 Z267 14)⟩,⟨Z595,(R Z2169 u122 122),Z4059,Z595⟩,⟨(R u52 Z980 52),(R u120 Z2780 120),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3322,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z368 71),Z1845,Z3954,(R u71 Z368 71)⟩,⟨(R u71 Z742 71),(R u37 Z2294 37),Z4091,(R u71 Z742 71)⟩,⟨(R Z1075 u69 69),(R u120 Z2839 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1434,Z3437,Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1582,Z3708,(R u65 Z33 65)⟩,⟨Z481,(R u37 (R u7 Z1973 7) 37),Z4004,Z481⟩,⟨Z892,(R u48 (R Z2457 u44 44) 48),Z4141,Z892⟩,⟨(R u120 Z1226 120),(R u121 Z2943 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z158,Z1638,Z3902,Z158⟩,⟨Z529,(R u121 Z2102 121),Z4028,Z529⟩,⟨Z928,(R Z2644 u116 116),Z928,Z928⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R u126 (R Z3205 u122 122) 126) u128 128),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z1752,(R Z3938 u63 63),(R u7 Z315 7)⟩,⟨(R u14 Z605 14),Z2203,(R Z4066 u32 32),(R u14 Z605 14)⟩,⟨Z1008,(R u126 Z2788 126),Z1008,Z1008⟩,⟨Z1389,Z3339,Z1389,Z1389⟩⟩,⟨⟨(R u1 Z398 1),(R Z1868 u116 116),Z3981,(R u1 Z398 1)⟩,⟨(R u71 Z751 71),(R u101 Z2311 101),(R Z4101 u63 63),(R u71 Z751 71)⟩,⟨(R u71 Z1161 71),(R u120 Z2888 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1500,Z3458,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1586,Z3722,(R u65 Z64 65)⟩,⟨(R Z491 u78 78),(R u101 (R u71 Z2000 71) 101),Z4009,(R Z491 u78 78)⟩,⟨Z901,(R u121 Z2525 121),(R Z4157 u63 63),Z901⟩,⟨(R u57 Z1239 57),(R u121 Z3038 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z182,(R Z1656 u128 128),(R Z3910 u32 32),Z182⟩,⟨Z541,(R (R Z2141 u44 44) u58 58),(R Z4035 u32 32),Z541⟩,⟨Z947,(R u60 (R u52 Z2656 52) 60),Z947,Z947⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z3258 u128 128),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z1758,Z3943,(R u71 Z321 71)⟩,⟨(R (R Z647 u69 69) u78 78),Z2220,(R Z4070 u32 32),(R (R Z647 u69 69) u78 78)⟩,⟨(R Z1020 u116 116),(R u126 (R u120 Z2793 120) 126),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1421,Z3353,Z1421,Z1421⟩⟩,⟨⟨(R u65 Z424 65),(R u37 Z1879 37),Z3987,(R u65 Z424 65)⟩,⟨Z801,(R u48 (R u14 Z2342 14) 48),Z4108,Z801⟩,⟨(R u71 Z1172 71),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z1530 126),Z3564,(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z1544 126),Z3574,(R u65 Z21 65)⟩,⟨(R u14 Z453 14),(R u101 Z1932 101),Z3993,(R u14 Z453 14)⟩,⟨(R u65 Z845 65),Z2420,Z4122,(R u65 Z845 65)⟩,⟨(R u120 Z1215 120),(R u121 Z2935 121),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1597,Z3854,(R u7 (R u1 Z99 1) 7)⟩,⟨Z499,(R Z2059 u112 112),(R Z4019 u32 32),Z499⟩,⟨Z907,(R (R Z2588 u116 116) u122 122),Z907,Z907⟩,⟨(R u121 Z1270 121),(R u126 (R u121 Z3132 121) 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z247,(R u101 (R u65 Z1698 65) 101),Z3922,Z247⟩,⟨Z577,(R Z2166 u122 122),(R Z4049 u63 63),Z577⟩,⟨Z966,(R u101 Z2736 101),Z966,Z966⟩,⟨(R Z1340 u122 122),Z3317,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z1817,Z3949,(R u71 Z364 71)⟩,⟨(R u71 Z736 71),(R (R Z2270 u112 112) u124 124),Z4080,(R u71 Z736 71)⟩,⟨Z1032,(R u120 Z2833 120),Z1032,Z1032⟩,⟨Z1428,Z3408,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1565,Z3665,(R u65 Z26 65)⟩,⟨Z470,(R u101 Z1937 101),Z4000,Z470⟩,⟨Z864,(R Z2432 u112 112),Z4134,Z864⟩,⟨(R u120 Z1221 120),(R u121 Z2940 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1633,Z3881,(R u71 (R u65 Z127 65) 71)⟩,⟨Z523,(R u121 Z2093 121),Z4024,Z523⟩,⟨Z915,(R Z2641 u116 116),Z915,Z915⟩,⟨(R u121 Z1277 121),(R u121 Z3143 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1726,Z3929,(R (R Z295 u69 69) u78 78)⟩,⟨Z596,(R (R Z2193 u44 44) u59 59),Z4060,Z596⟩,⟨Z997,(R u126 (R u120 Z2781 120) 126),Z997,Z997⟩,⟨Z1384,Z3328,Z1384,Z1384⟩⟩,⟨⟨(R u71 Z369 71),Z1849,Z3955,(R u71 Z369 71)⟩,⟨(R u71 Z746 71),(R u101 Z2304 101),Z4092,(R u71 Z746 71)⟩,⟨Z1076,(R u120 Z2841 120),Z1076,Z1076⟩,⟨Z1437,Z3439,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1583,Z3713,(R (R u65 Z34 65) u69 69)⟩,⟨Z486,(R u101 (R u71 Z1988 71) 101),Z4005,Z486⟩,⟨Z894,(R u121 Z2516 121),Z4142,Z894⟩,⟨(R u120 Z1227 120),(R (R u121 Z2945 121) u122 122),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z161,Z1643,Z3904,Z161⟩,⟨Z535,(R u121 Z2106 121),Z4029,Z535⟩,⟨Z932,(R Z2645 u116 116),Z932,Z932⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R u126 (R Z3206 u122 122) 126) u128 128),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z1753,Z3940,(R u7 Z316 7)⟩,⟨(R u14 Z609 14),Z2214,(R Z4067 u32 32),(R u14 Z609 14)⟩,⟨Z1017,(R u126 (R u120 Z2790 120) 126),Z1017,Z1017⟩,⟨Z1390,Z3341,Z1390,Z1390⟩⟩,⟨⟨Z410,(R Z1869 u116 116),Z3982,Z410⟩,⟨Z758,(R u101 Z2313 101),(R Z4102 u63 63),Z758⟩,⟨(R u71 Z1163 71),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1505,Z3477,Z1505,Z1505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1588,Z3762,(R u65 Z67 65)⟩,⟨(R Z492 u78 78),(R u120 Z2049 120),Z4011,(R Z492 u78 78)⟩,⟨Z903,(R u121 Z2529 121),(R Z4161 u63 63),Z903⟩,⟨(R u57 Z1242 57),(R u121 Z3039 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z183,(R Z1657 u128 128),Z3914,Z183⟩,⟨Z545,(R (R Z2143 u44 44) u58 58),Z4038,Z545⟩,⟨Z948,(R u60 (R u52 Z2661 52) 60),Z948,Z948⟩,⟨Z1331,(R Z3259 u128 128),Z1331,Z1331⟩⟩,⟨⟨(R u71 Z328 71),Z1760,Z3944,(R u71 Z328 71)⟩,⟨(R u14 Z675 14),Z2222,(R Z4071 u32 32),(R u14 Z675 14)⟩,⟨(R Z1021 u116 116),(R u126 (R u120 Z2794 120) 126),(R Z1021 u116 116),(R Z1021 u116 116)⟩,⟨Z1422,Z3382,Z1422,Z1422⟩⟩,⟨⟨Z436,(R u37 Z1880 37),Z3988,Z436⟩,⟨(R (R Z806 u78 78) u112 112),(R u126 Z2361 126),Z4109,(R (R Z806 u78 78) u112 112)⟩,⟨(R u71 Z1174 71),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z1533 126),Z3568,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1547 u78 78),Z3578,(R u65 Z22 65)⟩,⟨Z456,(R u101 Z1933 101),Z3994,Z456⟩,⟨(R u65 Z847 65),Z2424,(R Z4130 u63 63),(R u65 Z847 65)⟩,⟨(R u120 Z1217 120),(R u121 Z2936 121),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1598,Z3866,(R u71 (R u65 Z115 65) 71)⟩,⟨Z503,Z2064,Z4021,Z503⟩,⟨Z910,(R (R Z2589 u116 116) u122 122),Z910,Z910⟩,⟨(R u121 Z1271 121),(R u126 (R u121 Z3136 121) 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u14 Z261 14),(R u101 (R u65 Z1703 65) 101),Z3924,(R u14 Z261 14)⟩,⟨Z593,(R Z2167 u122 122),(R Z4050 u32 32),Z593⟩,⟨Z969,Z2748,Z969,Z969⟩,⟨Z1341,Z3319,Z1341,Z1341⟩⟩,⟨⟨(R u71 Z365 71),Z1818,Z3951,(R u71 Z365 71)⟩,⟨(R u71 Z739 71),(R (R Z2272 u112 112) u124 124),Z4083,(R u71 Z739 71)⟩,⟨(R Z1070 u69 69),(R u120 Z2834 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1431,Z3422,Z1431,Z1431⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1580,Z3670,(R u65 Z31 65)⟩,⟨Z476,(R u101 Z1939 101),Z4001,Z476⟩,⟨Z875,(R u48 Z2439 48),Z4135,Z875⟩,⟨Z1222,(R u121 Z2941 121),Z1222,Z1222⟩⟩,⟨⟨Z141,Z1634,Z3896,Z141⟩,⟨Z525,(R u121 Z2096 121),Z4025,Z525⟩,⟨Z916,(R Z2642 u116 116),Z916,Z916⟩,⟨Z1282,(R u121 Z3144 121),Z1282,Z1282⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1735,Z3930,(R (R Z298 u69 69) u78 78)⟩,⟨Z597,Z2200,(R Z4064 u63 63),Z597⟩,⟨Z999,(R u126 Z2784 126),Z999,Z999⟩,⟨Z1385,Z3331,Z1385,Z1385⟩⟩,⟨⟨(R u71 Z370 71),(R Z1865 u116 116),(R Z3959 u63 63),(R u71 Z370 71)⟩,⟨(R u71 Z748 71),(R u101 Z2307 101),Z4093,(R u71 Z748 71)⟩,⟨Z1101,Z2843,Z1101,Z1101⟩,⟨Z1496,Z3443,Z1496,Z1496⟩⟩⟩,⟨⟨⟨Z35,Z1584,Z3715,Z35⟩,⟨(R Z488 u78 78),(R u101 (R u71 Z1997 71) 101),Z4007,(R Z488 u78 78)⟩,⟨Z895,(R u121 Z2519 121),(R Z4146 u63 63),Z895⟩,⟨(R u120 Z1228 120),(R u121 Z3036 121),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z164,(R Z1654 u128 128),Z3906,Z164⟩,⟨Z538,Z2117,(R Z4033 u63 63),Z538⟩,⟨Z935,(R u60 (R u52 Z2649 52) 60),Z935,Z935⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R u126 (R Z3207 u122 122) 126) u128 128),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1754,Z3941,(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z625 u5 5),Z2217,(R Z4068 u32 32),(R Z625 u5 5)⟩,⟨(R Z1018 u116 116),(R u120 Z2791 120),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1391,Z3351,Z1391,Z1391⟩⟩,⟨⟨(R u65 Z415 65),(R Z1870 u116 116),(R Z3984 u32 32),(R u65 Z415 65)⟩,⟨(R u48 (R u14 Z771 14) 48),(R u101 Z2317 101),Z4103,(R u48 (R u14 Z771 14) 48)⟩,⟨(R u71 Z1165 71),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u14 Z1506 14),Z3531,(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1589,Z3763,(R u65 Z69 65)⟩,⟨Z493,Z2050,Z4012,Z493⟩,⟨Z904,Z2537,Z904,Z904⟩,⟨(R u57 Z1248 57),(R u121 Z3040 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z184,(R Z1658 u128 128),Z3916,Z184⟩,⟨Z546,Z2148,Z4041,Z546⟩,⟨Z950,(R u60 (R u52 Z2662 52) 60),Z950,Z950⟩,⟨(R Z1336 u122 122),(R Z3260 u128 128),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1799,(R Z3945 u32 32),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u14 Z678 14),Z2251,(R Z4073 u32 32),(R u14 Z678 14)⟩,⟨(R Z1022 u116 116),(R u126 Z2796 126),(R Z1022 u116 116),(R Z1022 u116 116)⟩,⟨Z1423,Z3384,Z1423,Z1423⟩⟩,⟨⟨Z440,(R u37 (R Z1888 u5 5) 37),Z3989,Z440⟩,⟨Z833,(R u126 Z2372 126),(R Z4113 u63 63),Z833⟩,⟨(R u71 Z1175 71),(R u57 Z2926 57),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z1535 126),Z3569,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2481342 ok2481342)
