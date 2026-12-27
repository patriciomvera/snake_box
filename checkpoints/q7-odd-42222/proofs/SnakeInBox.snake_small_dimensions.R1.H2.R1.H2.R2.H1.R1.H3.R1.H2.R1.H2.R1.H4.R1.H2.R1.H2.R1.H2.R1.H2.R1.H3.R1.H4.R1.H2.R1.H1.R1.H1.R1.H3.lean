import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138553498501216) (lf 286725) (lf 286725)) (lf 8560118005452542083208) (lf 999917878962077846) (lf 2072805)) (node (lf 10805715081) (lf 11363446580124630417428) (lf 9298154428528259072156) (lf 3252619)) (node (lf 84628054252200188107194376) (lf 105015844126878) (lf 57731273482279) (lf 3506485)) (node (lf 123705863905425) (lf 6241787981) (lf 8389501029) (lf 3342691))) (node (node (lf 10000343173) (lf 7315267597) (lf 123709622509769) (lf 8389615675)) (node (lf 29138736029715) (lf 11437260579666500304918) (lf 140202833862871) (lf 3178765)) (node (lf 120409073868947) (lf 55531042086981) (lf 130857387475110) (lf 3506497)) (node (lf 55528088969251) (lf 53331750395977) (lf 69826438324327) (lf 3309935))) (node (node (lf 92919001391241) (lf 12819243183) (lf 14967087323) (lf 115457138711704186097745982)) (node (lf 83418980732527781374738436) (lf 3825541145) (lf 106390194929469984315408416) (lf 3424537)) (node (lf 6375596059) (lf 127008023060679) (lf 132506789404873) (lf 3260747)) (node (lf 125906229469349) (lf 132506252353737) (lf 62129856946257) (lf 3375485))) (node (node (lf 148437157003280) (lf 925745) (lf 51132995575837) (lf 8658083937)) (node (lf 87421443301523) (lf 1564735) (lf 7181475939) (lf 3408169)) (node (lf 2214846489) (lf 114912455614661) (lf 16040960235) (lf 3473751)) (node (lf 126455515504802) (lf 12544182333624451366932) (lf 9445818464107210014896) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 1884262) (lf 1335443) (lf 1335443)) (lf 3959808043) (lf 48934106603593) (lf 1876149)) (node (lf 14027202705) (lf 1387137825643986964) (lf 53332690034719) (lf 3326211)) (node (lf 7969822190145161576596) (lf 8657559585) (lf 61029808136231) (lf 3424567)) (node (lf 2617548835) (lf 5167947789) (lf 139104396091627) (lf 3457381))) (node (node (lf 1122313) (lf 1351139264657915916) (lf 123709622493337) (lf 2072701)) (node (lf 46732801122323) (lf 11437512784544570589206) (lf 140202699579551) (lf 3260687)) (node (lf 10478164980977407000588) (lf 11953940561512800755716) (lf 57731273498665) (lf 3227973)) (node (lf 3557105701) (lf 53331750363153) (lf 13503584177088541540398) (lf 3441009))) (node (node (lf 756688309946753156) (lf 16040452267) (lf 53332555817045) (lf 141304358756543)) (node (lf 99516339658901) (lf 12416516248) (lf 123710025179345) (lf 3244315)) (node (lf 10805829787) (lf 1646665) (lf 132506789388457) (lf 3211601)) (node (lf 2751782947) (lf 1008921229187940496) (lf 111225898279995991999184976) (lf 3473789))) (node (node (lf 11678236816) (lf 132503030849705) (lf 105181121531399715726917660) (lf 8657969249)) (node (lf 117658348609682) (lf 8523341883) (lf 7181459491) (lf 3195179)) (node (lf 2214830097) (lf 7969930299079227113608) (lf 1941613) (lf 3277149)) (node (lf 57727649128485) (lf 990910679573102740) (lf 9445818463007429755056) (lf 117659824472116)))) (node (node (node (node (lf 2483101701) (lf 2080894) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318601250) (lf 48934106505241) (lf 8523800663)) (node (lf 1812111379) (lf 4228325427) (lf 69825364451415) (lf 3514795)) (node (lf 1269787) (lf 1441222253663879200) (lf 108203214782563297027211302) (lf 3359035)) (node (lf 6644129827) (lf 14832771277) (lf 1080994218402152652) (lf 3408231))) (node (node (lf 40133852274697) (lf 4228259887) (lf 977398781112287384) (lf 1711438235534573660)) (node (lf 29138736029701) (lf 3825639465) (lf 53332690018337) (lf 3358995)) (node (lf 6936696433977169445004) (lf 117111478853765) (lf 62129454227529) (lf 3342663)) (node (lf 55528894308389) (lf 12396644407632368042000) (lf 140203907735783) (lf 3391859))) (node (node (lf 5167521805) (lf 1450033) (lf 51133398294557) (lf 140754602934462)) (node (lf 117108525670533) (lf 105016045559979) (lf 141302345474209) (lf 3490077)) (node (lf 10671579287) (lf 57729796874309) (lf 1925227) (lf 3375445)) (node (lf 6912532515) (lf 12470404365078758055954) (lf 111225898279995991730552880) (lf 3383707))) (node (node (lf 5435957261) (lf 434227) (lf 139103053766813) (lf 141304224686305)) (node (lf 18143619768329) (lf 8523341871) (lf 13134568226422340206660) (lf 3391789)) (node (lf 6509830161) (lf 8560262142083443753096) (lf 7315742821) (lf 3318163)) (node (lf 89464347826474012186542088) (lf 103367511405016791359471638) (lf 974899) (lf 1638472)))) (node (node (node (lf 2483200005) (lf 3288686629) (lf 53332287234073) (lf 974935)) (node (lf 10134659219) (lf 4228177943) (lf 12913288357932668993566) (lf 3178761)) (node (lf 10404369013426501148690) (lf 46734412161093) (lf 130857454854310) (lf 3375425)) (node (lf 93469629776035) (lf 15906611405) (lf 69826572574827) (lf 3359083))) (node (node (lf 9740205143287027277828) (lf 4228243495) (lf 6241869851) (lf 2089087)) (node (lf 46731190509573) (lf 3825541145) (lf 106390194929471084095537232) (lf 3227927)) (node (lf 2214846487) (lf 56630687899719) (lf 13282160193960349040712) (lf 3490121)) (node (lf 55528894275589) (lf 123709085556937) (lf 140203773485231) (lf 3252619))) (node (node (lf 9887797112474236461060) (lf 401449) (lf 53332555767837) (lf 70927023841393)) (node (lf 5838675991) (lf 104466155389082) (lf 9445746397716005126304) (lf 3359011)) (node (lf 14966841503) (lf 99135754527527676485877828) (lf 7449960547) (lf 3490133)) (node (lf 127004935774371) (lf 51132995624981) (lf 132507057856721) (lf 98966247473176))) (node (node (lf 3288604689) (lf 483379) (lf 123709890863261) (lf 3162371)) (node (lf 48930482233353) (lf 8523341871) (lf 13134568226422339960868) (lf 3375413)) (node (lf 123705863954585) (lf 1925339) (lf 7584194661) (lf 3490145)) (node (lf 101716168335497) (lf 122060287959238) (lf 811091) (lf 1753174))))) (node (node (node (node (node (lf 141839281831940) (lf 1867876) (lf 141839281831940) (lf 141839281831940)) (lf 8560118009301034123400) (lf 122060220711062) (lf 2072789)) (node (lf 11879456905) (lf 1387139475112869924) (lf 1826911) (lf 3260675)) (node (lf 88520954912905) (lf 4228325409) (lf 61029942616103) (lf 3522869)) (node (lf 725166411895472272) (lf 7315529805) (lf 7315693645) (lf 3375461))) (node (node (lf 13221568645) (lf 1351106279309082636) (lf 123709622509721) (lf 8523833451)) (node (lf 46730922074131) (lf 11437512784544570687526) (lf 140202833862815) (lf 3162383)) (node (lf 1286173) (lf 46734412128261) (lf 1908841) (lf 3522881)) (node (lf 3557072931) (lf 62127843418185) (lf 69826438291503) (lf 3342703))) (node (node (lf 110511187435657) (lf 16040468655) (lf 14967070875) (lf 115457138711701987074490430)) (node (lf 86321931657363) (lf 101716973658265) (lf 123710025212121) (lf 3490073)) (node (lf 4228112407) (lf 14362935495) (lf 132506789404841) (lf 3342667)) (node (lf 125905424130181) (lf 123709085524113) (lf 62129856913489) (lf 3391869))) (node (node (lf 1302673) (lf 3288670225) (lf 68725718556701) (lf 70926889525345)) (node (lf 118207768879251) (lf 516155) (lf 6778806307) (lf 3424553)) (node (lf 6509830175) (lf 119311039013063) (lf 15906726059) (lf 3490135)) (node (lf 1384489) (lf 12544200348022960848916) (lf 8892402629997261095088) (lf 1277980)))) (node (node (node (node (lf 10872832132) (lf 1966192) (lf 10872832132) (lf 10872832132)) (lf 3959775267) (lf 48934106603545) (lf 1745077)) (node (lf 7674638256168252833928) (lf 1387139475112755220) (lf 69825498701911) (lf 3350935)) (node (lf 7969822186296669536392) (lf 1441185969377509408) (lf 108203214782563847118798918) (lf 3473719)) (node (lf 6644080675) (lf 7315628109) (lf 139104396091621) (lf 3506533))) (node (node (lf 22541666164741) (lf 1351139265060569100) (lf 119311307448473) (lf 70926889607261)) (node (lf 15944596496389) (lf 11437512784544167936022) (lf 1008928926708973726) (lf 3293455)) (node (lf 10478164982626875768844) (lf 117111747322053) (lf 62129454243913) (lf 3342661)) (node (lf 2751766533) (lf 62127843385361) (lf 132507192090855) (lf 3457393))) (node (node (lf 1155085) (lf 12819226791) (lf 68725987057755) (lf 140203773386943)) (node (lf 117108525703317) (lf 1531963) (lf 123710025113761) (lf 3277083)) (node (lf 10805829783) (lf 44535120453701) (lf 128108474212521) (lf 3244369)) (node (lf 3154452519) (lf 5839167571) (lf 111225898279995991999184944) (lf 3506557))) (node (node (lf 1187857) (lf 132503030800529) (lf 123709890978005) (lf 141304359002353)) (node (lf 1253401) (lf 516143) (lf 13060772241828668530722) (lf 3244331)) (node (lf 6509830173) (lf 8560226109437932765320) (lf 62129722712165) (lf 3211615)) (node (lf 57727649128457) (lf 1761367) (lf 1007735) (lf 1474612)))) (node (node (node (lf 4630585349) (lf 102816082649251) (lf 53332287332425) (lf 1040503)) (node (lf 1812127763) (lf 4228325399) (lf 69825364418591) (lf 3522821)) (node (lf 32437673631771) (lf 11806492702015035408416) (lf 131407277777095) (lf 3391803)) (node (lf 87650737709102135901454371) (lf 15906513101) (lf 1135037413930598604) (lf 3457383))) (node (node (lf 40134926016521) (lf 7449485359) (lf 1794139) (lf 1711436586065690716)) (node (lf 46730922074117) (lf 3825639449) (lf 53332555800609) (lf 3178773)) (node (lf 8117414157133615939732) (lf 125907571875973) (lf 62129454227497) (lf 3375433)) (node (lf 3557072901) (lf 12396716465226405969936) (lf 132507192058031) (lf 3424627))) (node (node (lf 1946263557) (lf 401455) (lf 68725718605853) (lf 1153061708313116862)) (node (lf 1237015) (lf 104466222637226) (lf 9445746397716005191888) (lf 3522845)) (node (lf 12819095707) (lf 44535120437257) (lf 7449976939) (lf 3391829)) (node (lf 6912598055) (lf 1744981) (lf 111225898279994892218925104) (lf 3408255))) (node (node (lf 2214731785) (lf 3959857203) (lf 123709890928845) (lf 141304291885296)) (node (lf 31337759301641) (lf 8523341855) (lf 13134568226422340206628) (lf 3440941)) (node (lf 87046200935750735069642768) (lf 876635) (lf 8389501035) (lf 3342687)) (node (lf 89464347826477860678582280) (lf 103367511432038939215052822) (lf 1007715) (lf 138551887888456)))) (node (node (node (lf 4630683653) (lf 3288686605) (lf 123709622509781) (lf 8523849851)) (node (lf 10403111059) (lf 7986470951) (lf 12913288357382577635358) (lf 3211529)) (node (lf 102815008792731) (lf 55530505183301) (lf 1071984270166769830) (lf 3408193)) (node (lf 1351717) (lf 15906480269) (lf 69826572574823) (lf 3457387))) (node (node (lf 9740205152083120300036) (lf 7449468967) (lf 6376087579) (lf 115457138711704186634747998)) (node (lf 46732801187861) (lf 3825639465) (lf 106389051217826615441096736) (lf 3277079)) (node (lf 4228128799) (lf 179226167279687) (lf 132506789404901) (lf 3162443)) (node (lf 99517145063587) (lf 132505178579145) (lf 140203773452463) (lf 3449251))) (node (node (lf 112710479126669) (lf 3288670225) (lf 68725987057741) (lf 70927023841377)) (node (lf 5838659603) (lf 103916399665309) (lf 9445746397715736690848) (lf 3227943)) (node (lf 8191210140627843104918) (lf 99135754527523827993837576) (lf 7449960491) (lf 3539285)) (node (lf 127005338443943) (lf 51133264076821) (lf 141303419347153) (lf 1245208))) (node (node (lf 5436088337) (lf 417827) (lf 139103322218653) (lf 3187075)) (node (lf 84626873552489231146975240) (lf 8523341855) (lf 15369543845) (lf 3391797)) (node (lf 88521223381137) (lf 15705260236) (lf 68727060930637) (lf 3514795)) (node (lf 6789194545579406164104) (lf 999917878962077846) (lf 811059) (lf 139652339056726))))) (node (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 1777753) (lf 2072757)) (node (lf 11879587985) (lf 1387139475112869908) (lf 53332690034775) (lf 3285391)) (node (lf 6789122479188201341064) (lf 8657559609) (lf 57731273252903) (lf 3359031)) (node (lf 1008894837821505680) (lf 6241755205) (lf 8389501005) (lf 3391845))) (node (node (lf 13221666949) (lf 1351139265060618276) (lf 119311441666201) (lf 8523833435)) (node (lf 29139004465171) (lf 11437512784544570687510) (lf 140202699612375) (lf 3211535)) (node (lf 18143888187405) (lf 55531042021381) (lf 62129454243941) (lf 3547567)) (node (lf 6778298403) (lf 62128917192781) (lf 13503521126143666995246) (lf 3375473))) (node (node (lf 110512261177481) (lf 11745452199) (lf 122060556427418) (lf 115457101795695841518534718)) (node (lf 99516071190675) (lf 12416614568) (lf 123710025212113) (lf 3522841)) (node (lf 6375596055) (lf 15436677319) (lf 128108608430249) (lf 3490125)) (node (lf 1026919682161262724) (lf 132505178546321) (lf 62129856716849) (lf 3416479))) (node (node (lf 1433745) (lf 7583703081) (lf 68725718491165) (lf 8658067569)) (node (lf 118208171548823) (lf 4228341807) (lf 7181492323) (lf 3457321)) (node (lf 2214830105) (lf 128107132035271) (lf 16040943787) (lf 3539287)) (node (lf 22542605918217) (lf 12544200349672429617172) (lf 9445818464107209818288) (lf 139648446742556)))) (node (node (node (node (lf 872488965) (lf 138554572243056) (lf 872488965) (lf 872488965)) (lf 7181131819) (lf 53332287348809) (lf 138553767657652)) (node (lf 1204243) (lf 103915996881045) (lf 53332690001951) (lf 3449251)) (node (lf 7969822190145161576584) (lf 1441222253663944752) (lf 108203214782563847118798886) (lf 3506487)) (node (lf 2886000675) (lf 100344827939109294114897932) (lf 132507057823949) (lf 3539301))) (node (node (lf 40133852209157) (lf 1433647) (lf 123709622395033) (lf 14020102025499227553884)) (node (lf 29139004497941) (lf 1515577) (lf 1843297) (lf 3326223)) (node (lf 88521223397525) (lf 125907840344261) (lf 62129454243881) (lf 3211591)) (node (lf 6778331173) (lf 62128917192721) (lf 140203907735787) (lf 3482023))) (node (node (lf 1140957189) (lf 16040452263) (lf 53332555816989) (lf 140754603065566)) (node (lf 99516071190661) (lf 11585104751532957909034) (lf 123709890961617) (lf 3391773)) (node (lf 12819112095) (lf 40136939708425) (lf 132506789159081) (lf 3342673)) (node (lf 6912548903) (lf 6107603027) (lf 111225344864161882050265136) (lf 3539325))) (node (node (lf 1140957193) (lf 97318457376912) (lf 139103322218715) (lf 141304359002337)) (node (lf 18143619768341) (lf 516127) (lf 1876069) (lf 3309867)) (node (lf 2214797329) (lf 8560262138234951729288) (lf 68727060930667) (lf 3244383)) (node (lf 89462576903014139050622984) (lf 103367511432038939215151174) (lf 974947) (lf 117660227125306)))) (node (node (node (lf 2483134469) (lf 129205167022243) (lf 53332287332377) (lf 7986798679)) (node (lf 5570224147) (lf 7986470969) (lf 12913153249393756520478) (lf 3547567)) (node (lf 32437539397651) (lf 1441222253261226016) (lf 131407143297191) (lf 3440955)) (node (lf 11208532131) (lf 14832738501) (lf 1957999) (lf 3539303))) (node (node (lf 40134926082057) (lf 3154468903) (lf 6376104027) (lf 1711438235534458972)) (node (lf 46732801155093) (lf 466985) (lf 70925010313249) (lf 3195157)) (node (lf 8117414157133615890572) (lf 1026937276964839556) (lf 57731139051561) (lf 3408201)) (node (lf 6778429477) (lf 12396716473473078755344) (lf 140203907735727) (lf 3506547))) (node (node (lf 5167489029) (lf 3288719401) (lf 53332555767885) (lf 140203706269886)) (node (lf 1677910035) (lf 104466222637210) (lf 8302034753247350751392) (lf 3178785)) (node (lf 14966579355) (lf 48933166948361) (lf 7315742819) (lf 3424597)) (node (lf 10847144907794660253730) (lf 51133264076883) (lf 132507192107217) (lf 3441023))) (node (node (lf 3288473609) (lf 3557187619) (lf 123709890928797) (lf 141304291885280)) (node (lf 18143619751945) (lf 4228341807) (lf 13134550210374361710628) (lf 3457325)) (node (lf 88521357631641) (lf 181426532859980) (lf 68727060930661) (lf 3375457)) (node (lf 89464347826477860678565896) (lf 103367511432038389123694614) (lf 1007699) (lf 1736788)))) (node (node (node (lf 4630814725) (lf 7315267627) (lf 119311441764553) (lf 8389615723)) (node (lf 84672462880915) (lf 7986470935) (lf 123710025195735) (lf 3227913)) (node (lf 102814874558611) (lf 55531042054213) (lf 127558852591782) (lf 3440961)) (node (lf 2751766563) (lf 8707854109071898083468) (lf 62129856897071) (lf 3211631))) (node (node (lf 92919001325701) (lf 7449600047) (lf 6107586587) (lf 115457138711704186634747966)) (node (lf 46732801122309) (lf 3825639449) (lf 106390194929471084095537184) (lf 3375385)) (node (lf 6375612447) (lf 179227241021511) (lf 128108608659657) (lf 3195211)) (node (lf 125905424130211) (lf 132506252353741) (lf 1144045712696983726) (lf 3187075))) (node (node (lf 253969) (lf 7583703081) (lf 68725987057693) (lf 8658083965)) (node (lf 5838725143) (lf 139100906021021) (lf 9445746396616225063072) (lf 3309863)) (node (lf 1318945) (lf 99135754527527676485877768) (lf 7181459499) (lf 3359063)) (node (lf 127005338427555) (lf 12544200349672429731908) (lf 141303419117745) (lf 117658213859356))) (node (node (lf 5436219409) (lf 417811) (lf 139103053652125) (lf 3195139)) (node (lf 84628054252200188107210772) (lf 140200551866543) (lf 1062977070777794724) (lf 3424565)) (node (lf 123705863938201) (lf 1679437) (lf 8389533805) (lf 3539297)) (node (lf 8560118009301034123428) (lf 122060287959190) (lf 679987) (lf 131956428636256))))) (node (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 53332287348821) (lf 1876181)) (node (lf 14027071633) (lf 11363446580124630417428) (lf 69825498701915) (lf 3293443)) (node (lf 7969714099905612644488) (lf 4228259873) (lf 61029808365607) (lf 3408183)) (node (lf 1335331) (lf 7315497029) (lf 132507057873125) (lf 3424613))) (node (node (lf 13221798021) (lf 1351139265060618252) (lf 123709622493385) (lf 8523833403)) (node (lf 46731190509587) (lf 11437512781245633052694) (lf 140202699612319) (lf 3244303)) (node (lf 10478164982626875818004) (lf 11953868503918762827780) (lf 57731273498697) (lf 3178821)) (node (lf 55528894275619) (lf 62128917192777) (lf 13503584177088541573166) (lf 3408241))) (node (node (lf 110512261243017) (lf 12819226795) (lf 1810525) (lf 141304358887647)) (node (lf 86321931657349) (lf 12416614552) (lf 123710025212065) (lf 3195163)) (node (lf 6375858207) (lf 15436792007) (lf 132506789388489) (lf 3178833)) (node (lf 1368103) (lf 132506252353681) (lf 62129722499121) (lf 3441021))) (node (node (lf 1433759) (lf 7583703057) (lf 105180088500219139439820828) (lf 8658067553)) (node (lf 86871620378770) (lf 4228341791) (lf 6913024035) (lf 3522857)) (node (lf 53328528777241) (lf 8560262142083443769540) (lf 130857723322538) (lf 3490139)) (node (lf 26940786663433) (lf 121510330671253) (lf 9445818464106941382832) (lf 1376296)))) (node (node (node (node (lf 1409359877) (lf 2064508) (lf 1409359877) (lf 1409359877)) (lf 58827026554915) (lf 53332287348761) (lf 8523800679)) (node (lf 1543675923) (lf 846777897163456660) (lf 69825498701855) (lf 3482023)) (node (lf 7969822190145161560200) (lf 1441222253663944736) (lf 108203214755541699262988326) (lf 3522871)) (node (lf 6644097059) (lf 14027432133) (lf 139104396091597) (lf 3359079))) (node (node (lf 22541666230281) (lf 3288719399) (lf 1008925627905638600) (lf 1711438235534573676)) (node (lf 46731190542357) (lf 466997) (lf 53332690051105) (lf 3457297)) (node (lf 121506572230805) (lf 112713432342661) (lf 57731273269289) (lf 3227975)) (node (lf 29139809902597) (lf 12396716473473078755400) (lf 132507192090799) (lf 3359091))) (node (node (lf 1946296333) (lf 16040583343) (lf 68725718605909) (lf 140754603065534)) (node (lf 99516339626117) (lf 11585104751532957909018) (lf 123709890896033) (lf 3440925)) (node (lf 14966595743) (lf 57729259986953) (lf 1049465172316979368) (lf 3227987)) (node (lf 3154436131) (lf 5704933395) (lf 111225898279995991998988336) (lf 3359103))) (node (node (lf 2214731789) (lf 131953275027600) (lf 123709890977949) (lf 141304358904033)) (node (lf 13745439023113) (lf 1040447) (lf 59930430971941) (lf 3326251)) (node (lf 6509830169) (lf 8560262142083443769480) (lf 68726792478821) (lf 3277151)) (node (lf 89464347826477860678582308) (lf 103367511432038939215151126) (lf 974931) (lf 1523770)))) (node (node (node (lf 4630618117) (lf 128654538793122) (lf 48933972287513) (lf 974951)) (node (lf 82814444134824463330082835) (lf 4228276247) (lf 12913288357932669026334) (lf 3383707)) (node (lf 10404368998033204142098) (lf 1613893) (lf 130857454854342) (lf 3350935)) (node (lf 11476983971) (lf 15906480325) (lf 62129856929895) (lf 3211625))) (node (node (lf 9740061028098951421956) (lf 7449468971) (lf 6241869907) (lf 1153060608667254972)) (node (lf 29139004465157) (lf 466969) (lf 70925010280481) (lf 3211543)) (node (lf 2214846491) (lf 1630279) (lf 62129453998121) (lf 3457353)) (node (lf 6778298373) (lf 12396716473473078722576) (lf 140203773485287) (lf 3539315))) (node (node (lf 5167620109) (lf 7583703087) (lf 68725987057749) (lf 2105473)) (node (lf 2080579607) (lf 103366643761306) (lf 9445746397716005191840) (lf 3277089)) (node (lf 12819095703) (lf 57729796874249) (lf 7315742763) (lf 3473749)) (node (lf 96218610196643) (lf 51132995625029) (lf 141303419347177) (lf 3539327))) (node (node (lf 5435957257) (lf 3557187603) (lf 139103322218701) (lf 141304157569248)) (node (lf 48929945329673) (lf 8523341883) (lf 13134568224772871192612) (lf 3522861)) (node (lf 123705863954589) (lf 1925325) (lf 62129722662989) (lf 3408225)) (node (lf 92919941079177) (lf 122610110881991) (lf 1007667) (lf 126458199326806)))) (node (node (node (lf 78582687194285503361908741) (lf 3288637453) (lf 119311441764505) (lf 8389615707)) (node (lf 1220629) (lf 7986274327) (lf 140202833862875) (lf 3326217)) (node (lf 120409073885339) (lf 55530236715013) (lf 1071984270166769830) (lf 3473729)) (node (lf 29139809902627) (lf 1712209) (lf 69826572574767) (lf 3285391))) (node (node (lf 110511187370117) (lf 11879702695) (lf 104576584825608357357961242) (lf 115457138711704186634616894)) (node (lf 83417800140907063963435012) (lf 31339638497305) (lf 106390194929471083827036192) (lf 3408153)) (node (lf 4228112411) (lf 179227241136199) (lf 128108608659625) (lf 3244363)) (node (lf 99517145063557) (lf 123709085556881) (lf 1974385) (lf 3219847))) (node (node (lf 385055) (lf 401425) (lf 68725718556749) (lf 8658083953)) (node (lf 10256777031044749778962) (lf 103916332548252) (lf 6913040483) (lf 3375401)) (node (lf 2214846493) (lf 99135754527527676485861384) (lf 109412288176133265261609002) (lf 3408215)) (node (lf 95668787273890) (lf 12544200349672429731860) (lf 9445818464107210014928) (lf 123155772080156))) (node (node (lf 82209907429036952849055752) (lf 1482805) (lf 9298167940976811344076) (lf 3227907)) (node (lf 84628054252200188107210760) (lf 140200551866527) (lf 1892455) (lf 3473717)) (node (lf 123705863938193) (lf 5436448837) (lf 68726792429645) (lf 3195235)) (node (lf 8560081976655523119240) (lf 118761685827734) (lf 13651140118577370775602) (lf 1835104))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6615782b70fb1 0xc32409c2af0fd5 0x121425e481584c2 0x17f4152444d889a) (w 0x11f41bd481787de 0x103c1f8447d88e2 0x2a40cc61901b2 0x1a240dc1bb037e)) (q (w 0x1bea0bbc17f02ee 0x1c14152481d8f8a 0xf1c13585e6903f 0x208e310862e9043) (w 0x1cfa412c68d0df9 0xc1ba867f0f72 0x11b423b837a904f 0x20ae3e287529053))) (q (q (w 0xa12391c6950e45 0x1eb43c4482d84e2 0x13cc418c6ff105f 0x19fe340867e9067) (w 0x1efc35246818006 0x20d600180610cfa 0x49c02981150226 0x1eec38e48378256)) (q (w 0x20ee3e887049073 0x1f443c7483d8e32 0x20fe1e384d88f1f 0x1c6c420c7c50f85) (w 0x211618786311087 0x2112423c843061d 0x9cc142484582de 0x212e34887589093)))) (q (q (q (w 0xa14426c8250f8d 0xa0a427c2730c66 0x87418648518362 0x18ca429c2cd0c5e) (w 0x65c0f048558ad2 0x21660da828290af 0x12f242dc1a90505 0x1a2c356485d88ba)) (q (w 0x1ab6398868b80c2 0xec35187bd0d31 0x1ebc2ff485f80c2 0x218e0c0806890c3) (w 0x1c02432c4630c61 0x1f443e048679096 0x17fc31887af10d3 0x21ae3e286be8f5f))) (q (q (w 0x1a5438146fb8df6 0x1c263dd87088e07 0x14fc28c486d8faa 0x1f3e3e887ce90df) (w 0x21c622c816b0979 0x1e92387c6950e1d 0x21043d347a58f9e 0x21d638d831490e7)) (q (w 0x1f0e3e187c50eed 0x1dec3bc4877897a 0x21e625e87210ef3 0x1cf243dc8430629) (w 0xdd4352887d8f7e 0x16742cb887f80c2 0x1c143e886bc9103 0x1b7e41d86de8e0b))))) (q (q (q (q (w 0x1f9a441c4250ff1 0x1eec3c348858586 0x1fd2443c6f30f0f 0xf0426e442b8856) (w 0x222e21687fe9113 0xdba446c2c30fd5 0x1534405488f8782 0x1ba63df86e89123)) (q (w 0xa04449c81d0e35 0x1f1437842818616 0x1b1e3df86c68de3 0xf8244ac4a107f9) (w 0xe3c19a48978796 0x13e244cc36f06da 0x221e2c0822b110e 0x1e9c3c2c7c50f09))) (q (q (w 0x1bd63d686f49137 0x1a54369489d8f92 0x227e34786fe8da7 0x2286120814d00d1) (w 0x1d5a451c77b0f95 0x13d2452c7890f5a 0x75c0ff48a79062 0x22ae3d687c89153)) (q (w 0x2276115889d0c5d 0xf8c456c5f50c61 0x22c63108630915f 0x18ba459c2e105b1) (w 0xffa45ac61b0b02 0xb8c18548b78682 0x13740a781829173 0x224c14548bb89a6)))) (q (q (q (w 0x1f1436648bd862a 0x22fe12380688d9b 0x80a460c8670511 0x219c1f048c384d2) (w 0x80c0ca8204918b 0x18fc3e787c0832b 0xf0421684dc918f 0xee61dc84dc9193)) (q (w 0x88c11585570421 0x232e302880e8aaf 0xb5416b814d117d 0x122c31f48bf8292) (w 0x1a5c38882ce919b 0x233e25086508d2f 0xbfc03448d18cda 0x1a4436848d385fa))) (q (q (w 0x9e417182ce8da3 0x235e39e837491ab 0xf8a46cc89b0ba5 0x80a46dc3cd089e) (w 0x17dc31848dd8496 0x1f1c3ac88ae91bf 0x1bf4380868d0d22 0x1a463dd87548d1b)) (q (w 0x210c18847558f8e 0x18841718631115f 0x934121820291c3 0x16d413485e691c7) (w 0x1fac0d8880291cb 0x23a6418828291cf 0x17dc31f48eb89ea 0x189c16648ed8be2)))))) (q (q (q (q (q (w 0x190c2f5864091df 0xa142fe83e08c83 0xd62321c0b5082e 0xfba478c35b00ee) (w 0x1eec3e348f38796 0x23de426862e91eb 0xd0a47cc61b0c5d 0x20d247dc3470a8a)) (q (w 0x36c0e988fd83a2 0xa0a47fc2a50546 0x1cec1ba490184e6 0x1ef4393467b8cf6) (w 0x1a239dc3290e76 0x140c31e4903878a 0x241e1348068920b 0xc32434c8690e21))) (q (q (w 0x12741fc490985de 0x24362d585169217 0x243e2d685890bbd 0x30433c87bd0d65) (w 0x21403440c18006 0x1d72488c14f0d67 0x2d4145475d8fa2 0x73429781f09227)) (q (w 0x14a40e681ee922b 0x24662f9862e922f 0x210c186491b89e6 0x247631082e30c5e) (w 0x184c463c8c70c5d 0x1966310865905ee 0x9842be86651239 0x185c0e682a2923f)))) (q (q (q (w 0xd0429e851c9243 0x218e0bc88629247 0x249631985f309e5 0x1b0a493c8390d81) (w 0xbd415149298ef6 0x1a143a042f58396 0x1d063b4868586ea 0x17a2495c1ab03e9)) (q (w 0x2d41f0492d8a9a 0x24c618e83e4925f 0x24c2499c31d112d 0x17e41f049318826) (w 0x1164498493589ea 0x10540b780fc926f 0xc7429884f89273 0x24f626f84f09277))) (q (q (w 0x1d4a49fc7850dc1 0x594187475390d6 0x1cfe39f837490d7 0x1b8a4a0c3a70981) (w 0x1eec37148399072 0x20e641c81f48dc7 0x1843a387bd0d45 0x1a3e34786e49287)) (q (w 0x1824a2c6fb0201 0x1a5436246a58d4a 0x1b063dd86c08d2b 0x1b0a362c5750c5d) (w 0x22ac3c446c39146 0xa92455c4f10f13 0x174a4a3c0d90c32 0x252e317894990e6))))) (q (q (q (q (w 0x18cc4a6c75507bd 0x1b9644f86e4929f 0x24f244fc5fd07bd 0xaf4145493d863a) (w 0x35c06a883492a3 0x2556138828292a7 0x251a4abc5f507bd 0x115c1ef4959907a)) (q (w 0x1394273882692b7 0x257e023836c92bb 0xc741f088a509e1 0x13ca452c3cb0812) (w 0x1d5431849618f12 0x259613882a692c7 0x1bee08086fb0509 0x14a448b893f09e5))) (q (q (w 0x249c18a496789be 0x7d24b5c0ff12d3 0x1bea4b6c1b10a66 0x201a4b7c415016a) (w 0x1d0c1ba48078c12 0x25c622e86308e87 0x219c1ef49738c42 0x1fea4bbc28512eb)) (q (w 0x40c02447fb8c32 0x145a081c0810042 0x1ee434e49798b62 0x1ca63dc87288d3b) (w 0x19e63de86790005 0x25ee2d885410a31 0x25f613580450405 0xff22b2c565042d)))) (q (q (q (w 0x18c24bfc0d30906 0xa1437ec6fd11ea 0x17c42f7897691eb 0x76c2dd85189303) (w 0x26161e583f09307 0x18c44c3c5f507b9 0x1d6445186349313 0x228e04f82848eb3)) (q (w 0xd9a4c5c27110b5 0xfe24c6c3950722 0x186c37e498f8882 0x26461e583de8dfb) (w 0x4224c9c0e307f9 0xfe24cac0c301c2 0x48c24049978682 0x266e2d885e69333))) (q (q (w 0x186c31f499d8a82 0x26861388920933f 0xdd2354c79f0d51 0xd04200473b8e76) (w 0x268e30d86308803 0x207a47ac0bb11e9 0x16dc327481f8fa2 0x1a8c3de86d4934b)) (q (w 0x12e41a583ec8dab 0x1b5636a8060934f 0x1246249849110fd 0x18c2249c047021d) (w 0x128432a494d929a 0x18c4426828a9353 0x227e44f82849357 0x169439e87bf0f39))))))) (q (q (q (q (q (q (w 0x19fc364473d86ea 0x1e0233fc1170006 0xc27586890e2e 0x1e063e888608d93) (w 0xf04430c42109a5 0x17ec27949ad8942 0x228604288a0935f 0x1952388c7d10e21)) (q (w 0x19f400149b18906 0xdd443e876a8cfb 0x21f623188f486eb 0x1aec354c6a900c1) (w 0x257e1a0895e91eb 0x26ce1e580d907dd 0x18c24dac3410a2d 0x137c28649b792ae))) (q (q (w 0x26ee1e180689373 0x215a124c2490ac9 0x19ac4874565848a 0x243e2a6897c90af) (w 0x22e24bec1751329 0x102c4d948b9855e 0x103620689a6932b 0xa47fc61511fd)) (q (w 0x1a0c00146898d12 0xe34380028d07 0x18200fc693003d 0x1a8c03046878d4e) (w 0x18635580608d27 0x25a03fc6af00fd 0x1b640c940978d62 0xe363a2838c8327)))) (q (q (q (w 0x10fa1e8c74f07a1 0x1dfc275443f8ece 0x1a8e3cd855e89d7 0x17fa2afc7990abd) (w 0x1ecc2ff46a78f62 0x1abe3db85fe8d57 0x25a2ffc7b50bfd 0x1f440c940978fa2)) (q (w 0x157e3e8855e8327 0x1e4a358c7ad0e6d 0x1eb43d546d98f5a 0x1fe3d6807e8e6f) (w 0x1ce2351c7ad0d45 0x1dec3b147398ef6 0xe363bd838c8e8b 0x1c4a21fc77b087d))) (q (q (w 0x1f1435347138f8a 0x1aae3dd86aa8d4f 0x1b9a37bc7250ded 0x1c9400f46e78e4a) (w 0x1a4e3de8692803f 0x19f235ac7bf0d69 0x1efc46b467d8f7e 0x13ae3df84ea8e4b)) (q (w 0x1ae2397c7b90e5d 0x1ee436d46b98f72 0xf463dc83d08db7 0xa341c79f0d05) (w 0x1dc403040038ee2 0x1a7e38b869e80c3 0x1a22377c7170ddd 0x18644ca46898e2e))))) (q (q (q (q (w 0x1d3e090800a8e2f 0xa923b1c2710545 0x1d3c16a476784e2 0x9d413b86808e9f) (w 0x1dee24e84448ee3 0xa143bfc81d0e0d 0x4223c9c2710ece 0xa9c069810703f2)) (q (w 0x19bc2f441f9838e 0x15b443f4799878e 0x19bc26e479b84ae 0x26c074479f878e) (w 0x16dc28b415182a2 0x1eb630982a28f57 0xcfa3d8c1ad03e9 0x6740f846ad8d5a))) (q (q (w 0x9742e947b38392 0x1ede224849a8f6b 0x1c5c17084830ca1 0x96418647b9928e) (w 0x1ef61d2887e8f77 0x156c03087a10b49 0x1efe2bc893a8ab7 0x216a3e2c0b50509)) (q (w 0x1faa3e8c71b103a 0x265640788d78c0a 0x8aa4d3c3cf07bd 0x25a4d9c25b009e) (w 0x21fa04bc3cf01aa 0x200a4dec487091e 0x166c31e49bf8c02 0x184446649c18c1e)))) (q (q (q (w 0x112422a8742919b 0x13d24e1c68908ab 0x226c2e549c5863a 0x1af63ae86bc9137) (w 0x13d24e3c1ad09e5 0x1e1439a49c98f1a 0xecc33d87469397 0x137c29484f2939b)) (q (w 0xbc41798686939f 0x274e0d488bc93a3 0xc3a4eac6d90dfd 0x17f449749d79126) (w 0x1e2c381884b050e 0xa0a4ecc4f50f1a 0x1e942e549db9126 0xf3422483de8f4b))) (q (q (w 0x15ac27084f293bb 0x4ec09e863e93bf 0x212605a884893c3 0x278e1e6843507bd) (w 0x27960b0814501f9 0x11a24f3c9e30929 0xf82234c6850ed2 0x1c943b4c3df070a)) (q (w 0xac00e81f493d3 0x19b433587fc93d7 0xb26164828e8ffb 0xc3a4f6c2e90f75) (w 0x5b408049ef82d6 0x68427949f1805e 0x27ce3b8873e8343 0xbe617d82f90d49)))))) (q (q (q (q (q (w 0xc3a17dc3c109b1 0x250c1d849f582de 0xec62e585d30476 0x27de0fa818903e5) (w 0x7ba4fcc16d0d0d 0x24aa4fdc19d0392 0x24ae4fd86810056 0x6822cbc5970a15)) (q (w 0x15ec31641a189c6 0x1d0423349fb88be 0x1d060b6831488cf 0x1b1c08b49fd84c6) (w 0x28062a9887e93ff 0xc32501c0350651 0x1a02502c25505e2 0x1932503c73f09c6))) (q (q (w 0x9e417a4a098b5a 0x282e119873c85eb 0xb9c1878137059d 0x4e40a284bc826f) (w 0x283e27089c6941b 0xf72508c3cf07c1 0x2112509c7c70d22 0x10544ad484588ae)) (q (w 0xa3c04f83e0942b 0x13e4278819b0bf2 0x220250bc6910f0e 0x174c2e583ad074a) (w 0x264620589909103 0x1c3244bc40b112d 0x284c3184a198e8a 0xf7250dc3cd089e)))) (q (q (q (w 0x271a50ec4f10bf2 0x21344584a1f8b02 0x6ac12d89529443 0x24543d982a703e6) (w 0xd42978617039a 0x277418c887e8357 0xa0a12dc41307ca 0x6c43d9c62f109a)) (q (w 0x21cc2e449158aea 0x122c31d45c98c5e 0x1f24317463b8c22 0x16542854a23905e) (w 0x289643985ca8a17 0x6aa2dcc5b90c9d 0x21ec31a41ab8572 0x289e0d6896690f7))) (q (q (w 0x28a613d827d0cf9 0x18f2507c571141d 0x127c26b4a2b8bee 0x128c4dd4a2d88d6) (w 0x1c2a4ddc4d709ba 0xf041b8470b8db2 0x27660d889d8945f 0x1a92518c48309b5)) (q (w 0x23141434a3385da 0x27642fd85f9146b 0x190a15fc2bf0362 0x13c2321c81d1056) (w 0xbbc152489b9136 0x190c35f49d984e2 0x2bc0b282bd01fa 0x19844fa4a37882e))))) (q (q (q (q (w 0x241e135890693eb 0x1c5a51cc197042d 0xb5250cc9471432 0x4c51a4a3b823a) (w 0x6e41434a358022 0xa1c00e892e947b 0x40435f881d1056 0x28e251fc0b1146a)) (q (w 0x9343274a39848a 0x210c317424d8496 0x2906130857d0622 0x25be0b782bd12dd) (w 0xa12521c15d021d 0x1aec06f4a4590ce 0xa9c15186830286 0x29260b1830e948f))) (q (q (w 0x1aac3e34a4b85da 0x20e641c8314949b 0x3f2285c50b0c99 0x1be235ec3ef0d7a) (w 0x1d4c07e4a4f8f02 0xafa3a9c16507be 0x96451342bf816a 0x294605a8792944f)) (q (w 0x143a529c82b0ebd 0x1b6427a835b03ca 0x1d7c3b087850d62 0x1ac6138885083cb) (w 0xa1252ac5790b95 0x5ac05d83151126 0xe9c29b85d094af 0x149c26f81e48ba3)))) (q (q (q (w 0xfbc2fa88cc83cb 0x1c643ae87cf07df 0x103e207866113ea 0x16f24e7c1b1139d) (w 0x90e2f485df0486 0x1ef22dec5f909ed 0x189443f43ad875a 0x1ef61e583ec8c4b)) (q (w 0x3a2312c6230c49 0x16252cc10f0132 0xfba02cc6930d42 0x1c3438487450faa) (w 0x1a861ca833487df 0x13c2386c3a7097d 0x29761b48a5b862e 0x297e47c82ef108d))) (q (q (w 0x252a530c84111f1 0x21724a5c5750a62 0x9c100416782ce 0x21dc31840238046) (w 0x21de30e862e804f 0x298e12b879b10fe 0x21fa2b6c56d10ed 0x7ba43bc2f105e6)) (q (w 0x994532c5330362 0xafe18e82be94cf 0x18c43e285f512e9 0x227a4bac0b511be) (w 0x1f343e387030d22 0x18b24bac0b512ea 0x252431a4a698be6 0x29ae4d782829293)))))))) (q (q (q (q (q (q (q (w 0x19f43b880a10509 0x2542536c6a50d0e 0xaf40568165128a 0x29be22e8948928b) (w 0x21fa285c4830a15 0xc52242c48d090a 0x21fa538c26302e2 0xc5452582eb02e2)) (q (w 0x12bc4cf4a73861a 0x1c2442087d50c62 0x1cfa53ac61b0e0e 0x18c4317838b0896) (w 0x29e630f863094ef 0x272c1ac4a7b8896 0x32c1f449cb89e2 0x28c059867c8197))) (q (q (w 0x226e2ba889a94fb 0xaa23d2c7a50c79 0xfc253fc63d10da 0x115c25e4a818bfa) (w 0x2a160b78a83882a 0x143a543c4a107f1 0x1c3c36c82a70bf6 0x1b6630b87650ec2)) (q (w 0x17e4153870b0a1d 0xce436c83f10bfa 0x1b6630b80d90822 0x1c921f9c75d07e5) (w 0x1e6a385c44b08b6 0x119a3b0c2670af6 0x18f421a838b0aa6 0x1f5447c8631133e)))) (q (q (q (w 0x1c1c38480ad1082 0x186c06c89470f26 0x285221ac2710c26 0x20ac22b8667115a) (w 0x1dbc24d44679082 0x1c2632e89088aa7 0xc521a6c34d10bd 0x21fa3cdc16f0cce)) (q (w 0x18d430e861f0b0a 0x15cc31747d58c62 0x116c3a188ad8c3a 0xbb434587d50896) (w 0xc3c3eac66705d6 0x1c1c41d88410e32 0x94410149098cce 0x3c44eb8284942b))) (q (q (w 0x17d431940ef81de 0x210441583dd01e3 0x2a261cf85e693af 0x24840e685fb0a19) (w 0x1dc03984be9517 0x19340ac864e80ef 0x19bc3264a8d8b62 0x14ec4bc4a8f8942)) (q (w 0x267454689029523 0x2a4e19b87bc9207 0x26d254ac5ab0a31 0x6c427c4a978b56) (w 0xa0c2fd84f49533 0x2a7605282849537 0x52e087814b0215 0x19e633c8727064d))))) (q (q (q (q (w 0xa0c54fc5f70c5d 0x29e2550c1b50b02 0x13845034a7988a6 0xf842fc84f0940f) (w 0x18742b7862e9547 0x222621388888adf 0x2a96123824b0331 0x147e2a283410a3d)) (q (w 0x163e2c7858906f5 0xc32359c1490d65 0x18fa553c2650576 0xe8c1d587cf0922) (w 0x167c317894b0f82 0x15d429887a50b32 0xc3a1d1c61b0c22 0x186c4b843ab857a))) (q (q (w 0x1e9622e80268b33 0xafe20b8535057d 0x209442587c7136d 0x115c31849b78e02) (w 0x2aae24f86509553 0xeb61d685c50abd 0x14322afc0470409 0x13ca2e2c4df0a4a)) (q (w 0x18fa556c4df0a4a 0x184c17c86a5091e 0x2abe2ba8aac85f3 0x23ca558c5b50c9d) (w 0x85a559c7750eba 0x165428d4ab5848e 0x2ae61cb8334956f 0x2bc231875907bd)))) (q (q (q (w 0xbc42d1863c8eb3 0x15f447c45a38c1e 0x2aee0d186808c1f 0x18d255ec33906b1) (w 0x26223e1c4c10f86 0x1f0a4c4c82b1082 0x19323e1c45d02d6 0x25e42d8834307ee)) (q (w 0xa260da8288957f 0x1f1c34887871439 0x1d143c54a1d8c66 0x17fe3a285fe9583) (w 0xea61d481710981 0x2ab23a2c1d90a31 0x2012556c1b50af2 0x1e42e748058afa))) (q (q (w 0x2ad416b4ac380f6 0x2400283790e9e 0x149c27941218242 0x115c4ba474f89be) (w 0xeb255ac4150cce 0x1dcc24b43ad8b8e 0x14bc36c45c78d16 0xc7c0dc84f48db3)) (q (w 0x2b1e239837a958b 0x18c02080e90219 0x2b26426863481d3 0x18ca36cc1cd0db1) (w 0x198c31a47898f12 0x2b3637282829597 0x118c3a94acf83de 0x251c38786ae8ea7)))))) (q (q (q (q (q (w 0x14b413281ee8d5f 0x1d0c19d85968a5b 0xf341e786890e62 0x2b462168a2e8b2f) (w 0x2a5a2aac5550d91 0x18c45f46c98a82 0x22fe293893c80c7 0x25a36cc2b90db1)) (q (w 0xb044f8409784fa 0xb0616089fc927b 0x2a124f8c61f1435 0x199452049fd8cce) (w 0x28d605e8a349437 0x2a2a422c6671089 0x197452f4a418c2e 0x205e30c881694bf))) (q (q (w 0x103a53ac65b14e9 0x3cc077440f8916 0x3ce15c892a81df 0xeca15cc26714c5) (w 0xdfc34987470b36 0x1ec343872f067a 0x23cc0a184bd0972 0x1de420688cd047a)) (q (w 0x1f1c34883dd0f96 0xf2c308848b07da 0x1f3c31d84070eba 0x196c30d86310f82) (w 0x28c04b433d88ae 0x103615e8848812f 0x1f0a31dc2b10d61 0xacc528465b8cce)))) (q (q (q (w 0x103e308840e8d63 0xae2308c0af0ea5 0x47c22242b98cca 0xf2c20389768ea7) (w 0x27623e1c4590176 0x14d43d848498c26 0x23b647689208f63 0xa92495c2e10ca1)) (q (w 0x1b540b947058e0a 0x128421184d68dab 0x16342c3837a93b3 0x6bc0cf868094a3) (w 0x2a16225887e94c7 0x15bc47c86310afe 0x116c31a4a8b8c36 0xb4a569c57f152f))) (q (q (w 0x47c16a4ad58ac6 0x160418e8a1c95af 0x1a5e0888696943b 0x266a56cc5890c6d) (w 0x6cc3b8499b8a76 0x179c1c985e095b7 0x2b7e05189a695bb 0x1dc2570c0b507bd)) (q (w 0x237c1424ae3816e 0x1eb246fc81d1082 0x19bc4054ae585ee 0x18ba573c8110ffe) (w 0x224c31d4ae98bd6 0x13e2575c2b5061a 0xd0c2904aed8aea 0x2bc630d88cc95df))))) (q (q (q (q (w 0xd961b28519068d 0x203a26ac47509a9 0x2bce401880b0aea 0x1b7e48b86df1341) (w 0x19f257ac0b50fb5 0x1f1c48d4af78152 0x2be637f8825105e 0xaa615485f10541)) (q (w 0x20b247cc65d11f1 0x210c45a4afb9126 0x115c43d4afd861a 0x9c4157828295ff) (w 0x2ab40da88e89603 0x2362581c271055e 0x262a46cc531074e 0x97c352498b8562))) (q (q (w 0x1eb2582c72504a6 0x1eb6157827105de 0xa9a583c25f10fd 0xac44d04b09811e) (w 0x6c415881f09343 0x2c3606984029617 0xaa2572c27915c9 0x5c43454b0f839a)) (q (w 0xe434e86869623 0x11ec16e86369627 0x65e0cb81de962b 0x18b258bc4e30325) (w 0xc742ba83dd0eaa 0x2b8e571828a8eab 0x2c662bd84650c69 0x18d258dc189054d)))) (q (q (q (w 0x112c3b04b1d8af6 0x2c7e19c83ec8ec3 0x1ac2457c8af0c69 0x99c18a4b2181b2) (w 0x122c1f74b2382e2 0x2c9618e892e87df 0x181c4078ab50fe9 0xe0425f4b278c02)) (q (w 0x248c4014b29897a 0x2cae40487f90fe2 0x17c44edc9db0629 0x17c456681f4965b) (w 0x15041e08366959b 0x2cbe199800a86cf 0x1fba598c33706b5 0x122599c569162a))) (q (q (w 0xcbc1ca83b90102 0x242c1b3837b06de 0x10842a086c90782 0x14cc4e343678682) (w 0xa0a4e3c5ed0af2 0x20bc27846fd8dfa 0x2d415e8938966b 0x20ce41982829273)) (q (w 0x25c62f5866712e1 0xa743ea803101fd 0x24a438e87c7061e 0x10640b78701104a) (w 0x29b43918a4a966f 0x2ce613382570f9a 0x1fde30b86190fed 0x8e43938a0303e5))))))) (q (q (q (q (q (q (w 0x24bc43f89eb0cf6 0x105c59241f38bde 0x280e2d8851893d7 0x2cee0d482591599) (w 0x17ac2f886651229 0x19a414e830e922b 0x19a44a04b3d82de 0x26ee0bb89ba9283)) (q (w 0x2cfe2f586650d89 0x1a22b5c56b1385 0x184c40849c38b6a 0x2d0e30c87f89683) (w 0x25e25a2c6171011 0x3441f449798a82 0x96459640d18662 0x5bc13f860711ce))) (q (q (w 0x180c3ff880f0cce 0x180440743318fce 0x202a5a4cab5168f 0x1fe41a0897914ce) (w 0x185c30c829f1012 0x24a434789390fce 0xa1c3f887010dfe 0x2d2440188e7057e)) (q (w 0x1f9c3ff87f5016a 0xcc45a0827f0be2 0xcc61a08a86853f 0xa1c37f882f138d) (w 0x200c30187f5016a 0x9fc30088e70be2 0x127c2c749c78fce 0x20242d8864d0bbe)))) (q (q (q (w 0x299e33685230a52 0x2a1e2d885410bbd 0x18543fc84a110c1 0x15a454388619012) (w 0xf045338b4b89e6 0x2b8422389c71016 0xafc3f885ef0bda 0x1bfc41787011096)) (q (w 0x180c3fa80b5050e 0xa7c5a0866d1006 0x9fc3f3860111ce 0x3e418549c78be2) (w 0x1bfc347826512da 0x17c414388250e3a 0x16b441484d281f3 0xb8407c880b0782))) (q (q (w 0x1fe425088cf0c9a 0x1fc44e384050816 0x180c3fa80b5057e 0x19b4300880311ce) (w 0x1f9c14f8b4104fe 0x128420d83f881f3 0x20241a286150ff2 0x181c3fa42878fea)) (q (w 0x66c01581ec938f 0x14dc27e82390652 0x15a435287270a46 0x4ec392867b03e6) (w 0x2a9c2b6831515d2 0x117c276866504ca 0x1bfc3478981089e 0x24f441287c70e3a))))) (q (q (q (q (w 0x24bc18b80b51252 0x17c43e287011096 0x127c41f41f38bde 0x8fc1bd826d02ee) (w 0x267428c858d0b0e 0x21841e085b1150e 0xef41bd467b8782 0x2a4454783428e4f)) (q (w 0x1fc429788090b62 0x21863f385230cf6 0x2cea33dc5470cf5 0x218433d87f1006a) (w 0x1f8c0f9880b15ce 0x2d44c0844708c6 0x12b45a08613138e 0x3e440787e7053e))) (q (q (w 0xfa4081837083e7 0x13dc22383171112 0x202454385690c66 0x17b42f585230a52) (w 0x287c1e084270fce 0x40e3fa87e70bda 0xe7c1ae83370a41 0x9440e385690bca)) (q (w 0x16c456681f109e6 0x1fc414380350a6a 0x202c5a085ed0206 0x184c401891515ce) (w 0x1c0439c829f095a 0x1f1c37f882f0d1e 0x7cc4738283104a 0x203c2f8827f0fce)))) (q (q (q (w 0xd9c5a141f181f2 0x2d2c3f385291012 0x26043f884470782 0x20bc0f880b5057e) (w 0xa0c4058ae70dfe 0x7cc40188e7122a 0x3ac13f85ed0be2 0xa7c2568b410c26)) (q (w 0x7c607c880f0fce 0x24540f9c6071005 0x2a3c3fc467b8fea 0x1fc414384110b62) (w 0x209441787c70206 0x200c47382830dfe 0x19ec4058ae7138e 0x2d0413f86130be2))) (q (q (w 0x203c3f3829f095a 0x21fa081c1f101f2 0xc5409d844f05d6 0x2a9c2b682c10c62) (w 0x17ac332826513f6 0x1f1441287c70e3a 0xd9c5a242878be2 0x1fc4143880b15ce)) (q (w 0x40c20584170ff2 0x1f9c07c880f03e2 0xa7c25680eb0c26 0x40e57c828281f3) (w 0x2a3a0f8c421132d 0x118c4bb42878b62 0xd9e21084da853f 0xee623984270771)))))) (q (q (q (q (q (w 0x19ee0da82611659 0xfa2430c603101d 0xcac4c687031146 0x129459f837b0f9a) (w 0x15141fc88030f56 0x17c420e86070682 0x2cfc0d38b388657 0x2c459388031296)) (q (w 0xe9c59b8b01105a 0x17ac405832b0fe2 0x21845a1866701f2 0x1fc220ecb410ffe) (w 0x22263338b37136a 0x222459388591005 0x17c420e85430b62 0x1ffc4308b4301f2))) (q (q (w 0x13da20ecb451682 0x16341bd48899062 0x21642c088f69147 0x240c116885e91ef) (w 0x202c32b825100ea 0x2cf43f883ab0616 0x24e44f580d7053a 0x2094494884b0e3a)) (q (w 0x28fc4b787c50e02 0x78c2f785f102de 0x2d24401841501f2 0x2d043ff841d0fea) (w 0x1994405422d968a 0xa841708654883b 0x12842f887c11076 0x240e11686190ff2)))) (q (q (q (w 0x2cfc497ca8f1015 0x71c30388031206 0xff40698603101e 0x8b43fc84a10836) (w 0x24e630c86131022 0x99c12b816114d9 0x2b1418683ab034e 0x1c0c3c3829b1602)) (q (w 0x1f343e389030e46 0x202c3328531167e 0x24e44378a8f1006 0x180c40780f90bda) (w 0xd043f883fd01a6 0x184c40884a107f2 0x18643fc822d0836 0x66c12881fc9207))) (q (q (w 0x1c0c39b8b010b96 0x14c459f87cd0f92 0x1994303880315e6 0x16c428a85131016) (w 0xd043f889030b2a 0x180c20d83f9101e 0x3e430c87f90942 0x9fc07582c7045a)) (q (w 0x1932481c6131022 0x15f457449398cda 0x203c497898d8cca 0x1f1c11684a11272) (w 0x24be2f887c5104a 0x19b44958b0d0551 0x263440749978942 0x16c428a880b132e))))) (q (q (q (q (w 0x8b430c87f9125e 0x20943e386f91076 0x14560e385f10f8a 0x27ac3f884210661) (w 0x1fe430988110bde 0x26345a343318c32 0x145428c85b11016 0x1f1c19888030a7e)) (q (w 0x1f1438088251096 0x8b407c85f10fea 0x2d1448186131022 0x14d44e240f9857a) (w 0x71c19b8ab6845b 0x8b62f6822c8663 0xf7228ac6130ff5 0x1fee2f7831d0826))) (q (q (w 0x18ba2e8c2650ba1 0x17c44754903944a 0x24be18e88eb8bda 0x199c22b89630ff5) (w 0x29e40b949638bd6 0x15ec354887f0dae 0x18bc2b682390276 0x1c743e381ef154e)) (q (w 0x1bfc41280330d1e 0x17c41418acd165a 0x99415d80f90bd6 0x1b5e22b89c682e7) (w 0x265e2ef80890bc1 0x27ee1c4801700b1 0x6c41328533159d 0x199c5544a258be2)))) (q (q (q (w 0x58c1894a3f8bd6 0xa6c0e580330d5a 0x1ce4532896d06b2 0x1e343c587230dce) (w 0x14dc18e822d0826 0x8b61d381b104ca 0xa6e575829b1449 0x15b4175857b1509)) (q (w 0x1f1c186862f0c62 0x20940b181710e3a 0x17ac2f88283165a 0x18bc3b086308af7) (w 0x209438e87c71496 0x17ac2f882830af6 0x95c186457b8cca 0x104034425785d6))) (q (q (w 0x1d86084810f01ca 0x994300829b1005 0xabc5a0866b1016 0xfe214dc7e70cae) (w 0xd0429e89b50c8e 0x24544bc880a8c8f 0xa6c40786471006 0x1f6c5a084250682)) (q (w 0x185c40482af01f2 0x191e3f386190ff2 0x5ca4b6c2e30fdd 0x19dc29b84ad0352) (w 0x1fc43f386571016 0x5ce14d880f0c8e 0x18c43e6870310b5 0x5cc2df8ae70dae))))))))) (q (q (q (q (q (q (q (q (w 0x2d0431c85eb0be2 0x203c3f38657055e 0x32c3f141738536 0x18c44b8841f088e) (w 0xc5c18e87c70fea 0x18ec4758ae7104a 0x200c4738535122a 0x1fc414d880f02e6)) (q (w 0x9fc2f587e70c8e 0x3e43ed8b410c72 0x195c30c87f9055e 0x7640718b2e8197) (w 0x11c49188b706da 0x5ce29f84250682 0x1a9406f82eb0541 0x71c0d18af70d6e))) (q (q (w 0x21bc5258b010752 0x20ec39187030ef2 0x1f2c2d880bd0152 0x19dc4a687c10f9a) (w 0x12b436b8a3f0826 0xabc2f785eb0be2 0x32c0b987f10cae 0x185c40486190ff2)) (q (w 0x203c5a080f90fb6 0x5ce30387f50c02 0xa6e41287c71319 0x1c8c12b8a331029) (w 0x68c317867d0f9a 0xa1400c80a90afa 0x181c3fa829b1602 0x203c32b85f1055e)))) (q (q (q (w 0x18e457385eb0c02 0xff4072806900d6 0x1fe40b987ff0942 0x2d0429f89830c32) (w 0x1f6c06586171012 0x68c57b417381f2 0xa8406f86b70537 0x19545258b0105c2)) (q (w 0x20ec3918703038e 0x21bc1fb80bd0152 0x2a444a687c10f9a 0x19dc36b8a3f0b62) (w 0x5cc20284230ffe 0x180440786070fea 0x2d042f785eb0be2 0x202415780f90fb6))) (q (q (w 0x195c30c87f90c2e 0x95c4fd41738196 0x20bc38e822b09ee 0x5ac37f88250dea) (w 0x984141816302e2 0x17c40da85790cf6 0x202c29bc2af0bda 0x5cc40186570cd6)) (q (w 0x23dc40746479682 0x195c15785eb0be2 0x191e32381731006 0x42a33dc2e10541) (w 0xcbc1bd410b81c6 0x257c48587ab1132 0x1f6c1a080470656 0x185c40482af01f2))))) (q (q (q (q (w 0x5cc06586190ff2 0x19b4407863915ce 0x15145a086470ffe 0x22de06586171012) (w 0xb8436e81d50541 0x16dc05286550006 0x11d42358ac70fc6 0xc5c1fe83e901a6)) (q (w 0x1fc429884f10c1a 0x6e40d3809f116e 0x1e1c12b8b01050a 0x1f1c41d87230e06) (w 0x2bcc59f87c10f9a 0x1284336866f101e 0x17c432387ff15ce 0x2d0431c827f0bda))) (q (q (w 0x1fe430b8809055e 0x32c0f186570c32 0x1da001c1731006 0xdc02e83a90f6e) (w 0x1cc4397869f0eda 0xd641af833f146a 0x17bc2f887350eee 0x2a42b5407781f2)) (q (w 0xcfe2788ac5034e 0x1e14580828507ba 0xe9c03b881d1056 0x203c335880b0a62) (w 0x1fc43ff831d12c6 0x107c21284230fea 0x5cc4018003080a 0x17c432b80cb03c6)))) (q (q (q (w 0x2d0431c85ef0bda 0xabc30b80f90fb6 0x1f8a001c6190ff2 0x19a429b40cb88fa) (w 0x24ba0b9c6011006 0x15043f387f111ce 0xabc13f85230a86 0xd7e40186171012)) (q (w 0x1784126808900d1 0x163c1af85190bbe 0x16c4546864d094a 0x180c3fa81731016) (w 0x185c4048b410c02 0x22600186190ff2 0xa6a0b9c1890541 0xa14126c6a50032))) (q (q (w 0x1c0c59182571496 0x18c43fa87cd0e46 0x17ac2f886d70c0e 0x203c157857b0cce) (w 0x75433d429b8112 0x19f436d864f011e 0x172435286870b2a 0x2c8c12b8a4b050a)) (q (w 0x1c8c3818531074e 0x1f043e687f11076 0x6e40d387e70656 0x2bcc473860d167e) (w 0x16fc2bd829b1006 0x2d0413f85eb0be2 0x1fe430b8809055e 0x203c33380030c32)))))) (q (q (q (q (q (w 0x1294326429b8112 0xe7c128899a8543 0x1c8c3bc84b9061a 0x1fc43e687cb0826) (w 0x181c4da86310fea 0x199c2f5853b0dae 0x1934241864f05c2 0x23dc401432b8b62)) (q (w 0x199c14d880b0656 0x17ac2f88089101e 0x185c40482af1682 0x22600186190ff2) (w 0x16ec431882913b1 0xa6e25089390b6e 0x28b43f1887d0fe9 0x27641df837b08de))) (q (q (w 0x394431806909b6 0x19341fe85b70b76 0x203c143880b0cca 0x2243ff84a10536) (w 0x1f6c5a085eb0be2 0x185c40482af01f2 0x22600186190ff2 0x19f449580df02e5)) (q (w 0x1aa435284830d76 0x2c8c12b8a4b0972 0x1c8c3bc83a70af6 0x202c05e80a91076) (w 0x26043e087cd0f96 0x199c22b8a3f0656 0x2d042f88601101e 0xc30b8809055e)))) (q (q (q (w 0x1fc420f87f5080a 0x22421187ff084a 0x3e43ed86190ff2 0xa1419f87fa82e7) (w 0x207441587851602 0xe9c298822d00ee 0x185c2f685f10cd2 0x1de18e8619055e)) (q (w 0x1dc405835f157d 0x1fc43ff81731006 0x107c21284230fea 0x1fe40018089080a) (w 0x1f6c30b86191012 0xe07c8b410c72 0x1f8a03bc9610c5d 0x2b741bd40898176))) (q (q (w 0x4d602d813481f3 0xde1ad88f1006d 0x274a0b9c11d0139 0x1c8c188422d84b2) (w 0x2a14dc9410efa 0x12f2195c0c5019a 0x2b8c141433f82c6 0xefe24587bc86bf)) (q (w 0x1c921f4c2f31491 0x112625e8b290892 0x1a1a1afca6306bd 0x274223ec15f02d2) (w 0x23c06044b984c6 0x16541288a888a6f 0x15ee12c83148ad7 0x4ca2e4c16b0f49))))) (q (q (q (q (w 0x1cc36a45f188e2 0xc3c13186d48c1b 0x20ac44f4647861a 0xc740f2467b903a) (w 0x1b5e527890083cb 0x18f42d185a11379 0x94c36a46dd8cc2 0x1cbe187830d00f2)) (q (w 0x287a33cc3870cf1 0xc523bec4df0a52 0x281423e830f0972 0xd7c13b8a9c8973) (w 0xd7e39187030972 0x20ca3d2c40710e1 0xd7a3dbc5f70be6 0x9cc36b435f8576))) (q (q (w 0x1fee03786d48daf 0xbcc1788723062a 0x160444e8afd0f9a 0x186c32e8259116a) (w 0xbce20387f485e3 0x1a92419c1b50515 0x624060470b8e16 0x220c3f840c18032)) (q (w 0x20ec3e788ec8313 0x1a741928038913f 0x1d5c2f98b348073 0x22de03d86d48d3b) (w 0x1fc22f8c11f0be1 0x1f443dd48e78a5e 0x23ae3f582710fa3 0x203a0b9c0e302e5)))) (q (q (q (w 0xad43f348ed867a 0x1f3439187ba91ef 0x248e4c3863c922b 0x2c42423c8471345) (w 0x2ec416492f82c6 0x5ce06181729283 0x204c177866111d5 0x268a475c6050fce)) (q (w 0x203c22b82ef122a 0x198415a87f511d6 0x23b43fc48eb8fce 0x258657d830e922b) (w 0x1fd43f589638176 0x26060e689b892e3 0x19024c1c3cf12ed 0xcc63b183bf0662))) (q (q (w 0x189c572886d0c7d 0xfee07283fa930f 0xf724c6c27d01bd 0x2a44d3499b8ea2) (w 0xf2c1e780de934f 0x1d743e783309373 0x1d9a198c4071076 0xccc27e43ef87de)) (q (w 0xbbc33087d0937b 0x1f463f382af04e2 0x5ac330845d108d 0x274e30587ea93a3) (w 0x1f3c152897f133d 0x1f444e949d99076 0x25fc58747d191d6 0x1ffa475c83b113e))))))) (q (q (q (q (q (q (w 0x189431f47d18fa2 0x23643df44af895e 0x23660da857904c2 0x2cc22f8c2dd0be1) (w 0x25fe100851d0052 0x6f406f808d0015 0x1a1c0ff86b90386 0x71c0e9825104be)) (q (w 0x21243d68a4b061a 0x1be4412883b0e3a 0xf82046c2af05de 0x1aec06f89b90152) (w 0xc3412f822f0d52 0x1c7442487ad1496 0x1c04412883b1096 0x6d418e8b010df2))) (q (q (w 0x10943f886011006 0xbbc20280eb07d6 0x142440449fb855e 0x1eb41df8641144b) (w 0x20ec3ae87cf0662 0xcc624582af05de 0x68c12f82531069 0x20b4580830d017a)) (q (w 0x28b615786f90e32 0xefc32085451449 0x1d743e783310f5a 0x37406d8a2d1076) (w 0x10bc441848b07de 0x101417782af13f6 0x10be3fa86610fa2 0x11524b8c16b12e1)))) (q (q (q (w 0x17450682f90c46 0x19f435d80df00be 0x284202ec6890d06 0x6c491405f8152) (w 0x1ad435480bf0476 0x23c06f86b70d76 0x1aec11d86a8817f 0xf7c2fa89b90c7a)) (q (w 0x10bc46b40bf817e 0xa6e130829a885f 0x28f222ac6051025 0x1f42604623817a) (w 0x23d2341c1710626 0x73e02e80df039e 0x2caa35ac0a91305 0x1740e781d10752))) (q (q (w 0x37a02ec1c7141a 0x292c12f825311ea 0x2f402e41cf861a 0x1c6c390867b0ef2) (w 0x1f3c42487ad039e 0x9c435a82ef1076 0x1c645258a2c80bb 0x9c417786b500ba)) (q (w 0x269c3b484ae80bb 0x97c12980a9079e 0xc341878a4b039e 0x1f3c425871d1092) (w 0x1be438088251076 0x180440181b51602 0xfac40982ef0cc2 0x188c43383e4895f))))) (q (q (q (q (w 0xcfa33dc0bd064a 0x2314311433f891e 0x12ba311c0bd064a 0x166c32044af81d6) (w 0x37c483848f1016 0x19f408386b702ea 0x6cc04f80a903fe 0x744580882d0336)) (q (w 0x13b42a58b2b011a 0x1fc402382ef01d6 0x204c42480d30f9e 0x23641d87ad038e) (w 0x18fc1f183210c49 0x94c25880a9079e 0xc3c52581cf04be 0x2094425871d061a))) (q (q (w 0x200c0da8b010e02 0x20ec3e78849011a 0x104c40982ef01d6 0x292c0548a2c811b) (w 0x23437c8719105a 0x2582046c81305de 0x12bc04683db0966 0x1f8c21787d107d6)) (q (w 0x1984177881312e2 0x1fc446c880a811b 0x14fc2a285431006 0xefc32085091012) (w 0x1d743e783310f5a 0x122c1778a2d1076 0xfbc06d80dd080e 0x1f4404687f9080e)))) (q (q (q (w 0x23640982ef0cc2 0x2fe15180bf0549 0x1f8a046c08d0fd5 0x202a0e7c81312e2) (w 0x804404854d1382 0xa3408543318a3e 0x8121dfc2c31036 0x10be12882611122)) (q (w 0x2363fa86050119 0x172245c2af12c5 0x203c22b86fd036a 0x203c19e82af04e2) (w 0x101433080eb00bb 0x1f0413c8696891f 0x38c45a87ef013a 0x206c401861b02e6))) (q (q (w 0x32414781c1101e 0x1f8c3f5888d05de 0x198424789150383 0xc44291856a891f) (w 0x1c8c50b865b0c7a 0x1f1c18e85810f9e 0x202c40187c10f9a 0x186c14d86090b32)) (q (w 0x22343f5880f0fe2 0xbbc0b5848b08b2 0xa6c21289148537 0x123e330848f080a) (w 0x1984075805d0381 0x264c40d41c1922a 0xab4409842f095f 0x120c258830f0622)))))) (q (q (q (q (q (w 0x1f343e78723133e 0x11c17789a30f82 0x12ce3f884570963 0x101c209880f0ff2) (w 0x70633081c10a3f 0x233421784af0ff1 0x1f343e787230622 0x17242cc84830f82)) (q (w 0x203c0e7888d0c36 0x122c091829b008e 0x1fc20e7c2ef02d6 0x104c3fc880f0962) (w 0x70422c81cf080e 0x1f4433a848f0cc2 0x16f41ee41c1811a 0xf720e7c7870d22))) (q (q (w 0x17f4514895b0036 0x1a0c11980bf0d4a 0x1f34391883b0e12 0x186c3e087cf0c7a) (w 0xcfc3e3869105de 0x115c4d187cb0ef2 0x2444ff40bf8cc2 0x1f1a12dc25b05f2)) (q (w 0x198402e429b839e 0x104c259880e80bb 0x23b43fc805d080a 0x96a02ec66101d6) (w 0x23bc1678209041a 0xea416d87ef04f2 0x1a4438887f10fc6 0x1de419f861b0f8e)))) (q (q (q (w 0xbbc4cf84870f96 0x115c4d187c10f9e 0xbe62a1880884b7 0x202c36e833f8bce) (w 0x1f4130839f0742 0xc4426087f104a2 0x1c8c3f5825b02d6 0x267c3e587790f9a)) (q (w 0x186c177863d0b2a 0x115c4d187c10f9e 0x96e330805d101e 0xe86407833d1106) (w 0x10bc0648a430621 0xab440983bf0fc6 0x1c8c19e80eb017e 0x11c22b89a30f9a))) (q (q (w 0xefc21740bf85de 0x274418882ad1026 0x1f3439180bf02d6 0x115c4d182ef008e) (w 0xcf41d0825b0ff2 0x17602e8661101e 0x198402e84050a3d 0x70404687d10cea)) (q (w 0x23c060405d8fea 0x23e301805c811b 0x1eb4424808d1059 0xa1406087ac811b) (w 0x36c381870f1602 0x274457883ef0fae 0xbbc138880f0ff2 0x101433083d301d6))))) (q (q (q (q (w 0x2fe3f582af083e 0x200c3d6822f1515 0xc3c303817114ea 0x1c643e0870907d2) (w 0x276415782ef0cc2 0xbbc13882af101e 0x17404780bf0cc2 0x23458040bf8fd6)) (q (w 0x2bc43eb87030e1e 0xabc40787f913a2 0x19841e980eb05de 0x23c02e80bf0fd6) (w 0x1763ff805d0c16 0x4e44f0886d1091 0x236177830f0e5e 0x20ec3e789050f59))) (q (q (w 0x141c31e408f85de 0x20ec3e787810f5a 0x23205fc27105de 0x9c443e80bf0e32) (w 0x236157865d0c36 0xf8a060ca2911fd 0x297a0e0c3230172 0x174408425b8b02)) (q (w 0xcf60e6852c80bb 0x17a1d0c8a71601 0x1c6202fc0a9148a 0x292c06e848d07e6) (w 0x21642c08ac8877f 0xfbe5828a7287d3 0xfba1f9c14b120d 0x9dc35a43ef9496)))) (q (q (q (w 0x10be17789f4883f 0x2c9433e869b0075 0x121e2fe827504ee 0x2544412871d085d) (w 0x6d43ff80b5057a 0x1f6c3fa86011006 0x2ad4407442f80ba 0x1743ff87db057a)) (q (w 0x244a217c7f5085e 0x45a245c7c515b6 0x254208bc3cd079e 0x9640d4830b1126) (w 0x113c4f9448f857a 0x12be40e88df050a 0x211a015c02b0201 0x22b425744b188c6))) (q (q (w 0x22b458344af9082 0x141e34f874c8967 0x1d4a28fc05d0fb5 0x9643d8447188e2) (w 0x14fe00680588a5b 0x8922b5c5f7103d 0xa6c3164599840e 0x1524401429b863a)) (q (w 0xae059802a8b37 0x1896117823314fd 0xadc28fc6390a3d 0x186c17788448c83) (w 0x1fac46586410a3e 0x1ffc31c83d3085e 0x19060b686a48a3f 0x2104477821d0c5d)))))))) (q (q (q (q (q (q (q (w 0x84210ec61b0e26 0x4620d0ca0f0342 0x28ba330c43d079e 0x1f9a010c021004a) (w 0xaec3f546759036 0x18c234bc7e70d07 0x102458f469b889e 0x117c39246b58796)) (q (w 0x1e1c45f88028d6f 0x223a36ec62f0f8e 0x97c188472f8a9a 0xc841ee475382d2) (w 0x288c576476988c2 0x21923e8c31d0aea 0x26fa3ebc4631426 0x295240fc8090a4e))) (q (q (w 0x2104307484784c2 0x21b64e087d30c1f 0x16043e38787117d 0x186c436488f916a) (w 0xf2c3fc486d9196 0x224620284230fae 0x1f5e1e584090fad 0x2316465888f1005)) (q (w 0x241c43180e50219 0xcc4466c205047e 0x18f427b85950336 0x1f043e387cf0f0e) (w 0xd1c18b88b50b02 0x137c2a6872f15a2 0xab430d88031016 0x11c28f842d10da)))) (q (q (q (w 0x802198c8c50fe2 0x1534023842d119a 0xcd41bb8242919b 0xd1c46681bf1572) (w 0xf04397867115a2 0x203c023842d0a9a 0xf4c46283310fe2 0x202c156851f0c72)) (q (w 0x2024409860910da 0xcc617788f70fb6 0x186c31e8a610fa5 0x5f4064810e90db) (w 0xe8e13083a2918b 0x2366298819b0fa1 0xe8e21183a30ff1 0x29c340847d1435))) (q (q (w 0x17e427183e30172 0x1f1c348878709e2 0x15d418e886508c6 0xe7c51848ed8a62) (w 0x9843f7894b0cb2 0x5f4064828f05b6 0x23641d188ed0fc6 0x15d4339886d0b3e)) (q (w 0xab428f86390b7e 0xe8e30d86291006 0x2c01e83f30409 0x264c40d87450656) (w 0x267c31e84830b2a 0x21943fc87c10f9e 0xab428f87d71122 0xfce47b85430c36))))) (q (q (q (q (w 0x138411b845f0e79 0x1e04477863d07ba 0x9e438887cf0d22 0x27c43f787c10f8e) (w 0x200c14782db116a 0x8922cfc0c90c36 0x138439e8a0b046e 0x73c31e84f708be)) (q (w 0x27c43e786f70f0e 0x16043e087cd0f8e 0xf2c2cf819b116a 0x147c20284230ff2) (w 0x8de30d8803055a 0x25f428d85b300d1 0x10242cf867503ee 0xad41a187f90796))) (q (q (w 0x231402085430692 0xfcc3f184ff046e 0x200c18e83a31016 0x7de47b851f055a) (w 0x76c134881b03f9 0x4240fb876101c6 0x1f8c0be80c9046e 0xe8c405854307e6)) (q (w 0x13fc156851f063a 0x28520fbc80311ee 0x574431831103b6 0x206c0ec820083fb) (w 0x7f408780c50656 0x1f8c43287cd0e46 0x10b42a28047118a 0x147c30d81f70fe2)))) (q (q (q (w 0x182446588f7055a 0xbbc19887db1026 0x197422a880e83ef 0x1e1c55141f783ee) (w 0xc7431787c70d22 0x14c43e841fd8aea 0x197432f880c846f 0xb400f89c88663)) (q (w 0x7da00fc053036e 0x1f3443243a3856e 0x3f21afc61b06be 0x4f432343f38d86) (w 0x1dc222aca05061e 0x1a443e288db003a 0x18c43e687c70e06 0x113c4d580b5089e))) (q (q (w 0x6340ea459f816a 0x267c21d873c8c8f 0x1f3c17a82cf0c7a 0x9e430d883b0e22) (w 0x1c8c22a899e85eb 0x19663e087cd0f9e 0x1b52339c16113f1 0xfcc43246c3827a)) (q (w 0x2c3a1f9c165015e 0x117c43f47d181a6 0xaa413d81d48faf 0x1a1c41d86db128e) (w 0x22d4312825f0f82 0xbbc30d865d15fa 0x1c6422a486d81b2 0x1a443e388b488ab)))))) (q (q (q (q (q (w 0x11441f148918cba 0x4e436a887f0176 0x1ec42c1830b0066 0x24ca46cc31d04b2) (w 0x9c43e248ed8812 0x19060b0864091eb 0x13c405180b3140d 0x105c18e85311546)) (q (w 0x21b40b08a5e8147 0x219c499486d8b02 0xd6a433c409105a 0x1eb431e83d70a12) (w 0x1f3c05f808f0e72 0x1be438080ef1076 0x186c4ba882d0d62 0xbbc05a83a30cba))) (q (q (w 0x1c6a05fc41704e2 0x2312077c30d0c1e 0x98407743d7808e 0x5b4133831281df) (w 0x27944f1887e8627 0xe8c17780ee8c1f 0xf5a198c80b0662 0x2bc07e43d7885a)) (q (w 0x28a415247ad82ca 0xcc6198880e918b 0x99c482c1690629 0x2a413b828484cf) (w 0x65e1228196850b 0x1d9a3b1c0030ec5 0xabc42447678006 0x245615e8ab49093)))) (q (q (q (w 0x1ad2491c65d1169 0xc35846b58c2a 0xd961b283428d63 0x2c82499c6691645) (w 0x10944af494b8c32 0x174633485d092b7 0x15ea4afc2bb0f75 0x14a44c0457b8576)) (q (w 0xcf615a833c92c3 0x17a4b1c66713dd 0xc3c9405f84ee 0x25c632e8afc8f27) (w 0x14fa2e4c6670b91 0xbdc4c3453f80da 0x25f63338afe85ef 0x23a36bc0030dad))) (q (q (w 0x18641df408f8006 0x7e18f801e877f 0x10d218fc6190d5d 0x17bc2cb44359296) (w 0xe441c986368b2f 0x17be2a2895a8727 0x8b2357c61712c1 0x184c17b422d8576)) (q (w 0x12c632e84b085ef 0x10d200fc0ab003d 0x94c25940ab8566 0x10d61e585968567) (w 0xc3c18680790d85 0x10fe1e6843e8b2f 0xa92361c32307c9 0x256e09c89e10bee))))) (q (q (q (q (w 0x207458081b5137d 0x197c46b88150e36 0x16fc17783310746 0x197e4ad86d48663) (w 0x11c2198c6130661 0x10841a24471893a 0x1f3c515894692c3 0x1eb24c0c6131076)) (q (w 0x1002382c2b70e0a 0x182440147ad8842 0x12424c3c88f1307 0x1a941e580c10382) (w 0x24844c68b0e8183 0x12464c387f08383 0x1f9c4c98675119a 0x3043fc84230382))) (q (q (w 0x1684241847d0d72 0x1a4431e863f0b46 0x1f043e3883b0f9e 0x118c432815f02d2) (w 0x202c28f83a30962 0x70630d87db0662 0x23ac2948783143d 0x137c21181730cea)) (q (w 0x11c216872e82e7 0x223c17887f10fce 0x200c0cd8173068e 0x32416d8609051e) (w 0xe8c40481c10fc6 0xcc4405851f095a 0x5c09441738fb6 0x28a408c80b907c6)))) (q (q (q (w 0x12541e587af04fa 0x1e842d283730ab2 0x184352876f0d96 0x18fc38482330d52) (w 0x1c8c36986910c7a 0x1f043e687c70f9e 0x118c432815f02d2 0x12b41d183310962)) (q (w 0x256a094c61b0a3e 0x1f0436a883b0f9e 0x248c52f825f04a6 0x1824401858112e2) (w 0xe8c0b984ff0252 0x4a6165851f095a 0x168435c80c101bd 0x18f42d184b904fa))) (q (q (w 0x1c8c3488921161e 0x1f1c41d87cf113e 0x57c0b487c10f9a 0xe8c258846310ca) (w 0x25c44c140c18c36 0x11bc1bd417384b2 0x4a40b988848467 0x1f6c3f583a305de)) (q (w 0xbdc41d84548253 0x5ce13c81cd1242 0x5cc3f383d70921 0xe8c17781c10fc6) (w 0x1f6c3f5851f095a 0x156a0e0c1290fde 0x23bc31e8709045e 0x1c443e7872315ca))))))) (q (q (q (q (q (q (w 0x5a43e087cd1076 0xcc4258886502be 0xbde13c861b0746 0x27b445682f50e31) (w 0xbd632c863108be 0x1b5438d8711026d 0x97c129821d0f82 0x16044b8892314be)) (q (w 0x70417b86091006 0x147c25683a305de 0x1fbc13c861b0fd6 0x30417b41378252) (w 0x3040b982f48183 0x4a43f78137110a 0x12b41d182ef0c36 0x1f6c3f583310a3e))) (q (q (w 0x232a060c7eb1196 0x184c3f580c10cba 0x4a612c89708183 0x1fd209bc2b505de) (w 0x9fc06081738c16 0x18ec3bf89a08183 0x20544498b008383 0x2c542f8858e843b)) (q (w 0x27c05d87e302fa 0x19c4480828b0fde 0xbde31386d685eb 0x1fac3f382ef0381) (w 0x223c3f843d78182 0xe8222ac65d1006 0x124626f847d836a 0x1f0458084ef11f1)))) (q (q (q (w 0xc5c248808f0df2 0x1154023854d145e 0x2341e587f90846 0x174256865d0c36) (w 0x1fac00186390fb6 0x1fd4198880b0182 0xbd2047c80307ae 0x11f222ac4f51062)) (q (w 0x11f63f8881f063a 0xc02e87f5085a 0x13fc26f847c8923 0x11f606087eb0fea) (w 0xcd44318021020d 0x177c12183770b5e 0x212427b80d30ad2 0x1be437f883b105e))) (q (q (w 0x28bc18b81b51602 0x11f4023854d0782 0x23c40786710922 0x17427f84df07ae) (w 0x1fac00186390fb6 0x1fd4198880b0182 0xd7c17840219006 0x1f6c02e84ad0cba)) (q (w 0x1fd400181f70c72 0x3043f588030362 0x21240e588d8811f 0x17e427082ef0ec6) (w 0x14d418e84f908aa 0x212c37c883b095a 0x1bfc417868f0e02 0x203c17a88250e3a))))) (q (q (q (q (w 0x202c40181b1011e 0x1743fa81f70662 0x1fac3ed80030c72 0x20a426e42438182) (w 0x19c42d585b310c6 0x574177830a85e3 0x177c2c7846d1192 0xf042a0825905e2)) (q (w 0x1c7412187f1085a 0x203c33882f5104a 0x1f6c02e81b1011e 0x1fac00181f70c72) (w 0x1fd4198880b0182 0x23e01088091006 0x1c242b7822f0e79 0x1c743e387630c7a))) (q (q (w 0x113c22f883b0f9e 0x2c0437e86f9104a 0xcc400182ef04e2 0x6d4121c61b0cba) (w 0x1fac00181f7101e 0x1fd401088030182 0x13dc17b8b3286bf 0x1bfc41786711006)) (q (w 0xcc4405835f05ea 0x18e402e87f503ee 0x3043f587db0006 0x108c1a1851c85ef) (w 0x1d8c0e388090a86 0xd7c17a86f91076 0x8404787e705de 0x18e402e83311016)))) (q (q (q (w 0xc3fa81f70fb6 0x2221ebc0c10fd6 0x7dc1e5886705ee 0x1fd440187f1063a) (w 0x22606087eb0006 0xff4178849d0e4d 0x2243fc8a950a32 0x1d8c0e388090a86)) (q (w 0x1f9c42480d305de 0x1be441d8021011e 0xcc4405835f05ea 0x18e402e87f503ee) (w 0x3043f587db0006 0x11b426b408987ae 0x218c1de848306f6 0x16542d982f10c8a))) (q (q (w 0x2242f98a950a32 0x1f3c3b181c707ae 0x7dc17a86f91076 0xd7c33888090a86) (w 0x8404787e705de 0x1743fa83311016 0x3043f580030c72 0x1fac40181b50fb6)) (q (w 0x5e446440898182 0x179c2c7890708da 0x10b41e082f10bbe 0x150c1af86710112) (w 0x84404808f0fce 0xc31c87db00ba 0xcc440580c10fd6 0x8ec2cb40218fea)))))) (q (q (q (w 0x1c743b1863f0c7a 0x1be4412883b0f9e 0xbbc1388b0110fa 0x186c32e800303ee) (w 0x18e43ed805d095a 0x3043f587f50006 0x1e4117865e8113 0x1f4c384830f0ec6)) (q (w 0x1974001871b0e0e 0x2340c5855480f3 0x18c41ec80bd0d4e 0x2104416828511f2) (w 0x9c443e8079103a 0x197430d808905de 0x18e43ed805d095a 0x3043f5800303ee))) (q (q (w 0x22601084ed0fea 0x22440786010041 0x119411d8a008043 0x23e40b4815f14f2) (w 0x1e43b1863d061e 0x20ec3e7871d0f8e 0x1bf437c8825103a 0xbbc40982711602)) (w 0x12b4407865d0c36 0xc31c87db00ba 0x8430180c10fd6 0xf3)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,974901),(15,31435797993676145474871301),(16,14228119576),(17,8560176560494236450949),(19,316950433490362762368092143648),(21,693273021504043192437245681669),(27,54503702640835042062978554688285376516),(28,982954919705807997295122317321),(44,22971287808256118655918084),(46,139653010366582),(47,3247009800328361451539),(48,222654191878160),(49,103366643687583),(59,316950433490412307462155419684),(60,8523120664),(63,128451320029296518781566984),(75,1860033377093230611),(81,59157542111501091514436766952969543705),(85,316951038063948526675005186073),(95,314474553264245065877304025113),(96,12147744792),(101,139103926198300),(104,8117540287063193264261),(116,534854781291796676850608128145),(119,4722938508749381812280),(120,1711436585126035539),(121,119996808537644333921411090),(124,77380144857965164930744496),(129,2596457946922069666590644496646180),(133,65289927187888124550340744),(139,10404346509172259651611),(144,120409141239955),(148,4686036000205145833513),(154,66498484090639526938181777),(155,69827377799209),(165,7969822189595405746312),(168,14362566807),(179,871548477895258300936769216537),(185,1482836),(187,123706736386205),(196,119307279974472),(201,124825206662251983023669283),(202,8560118009301034098824),(203,11476992167),(208,7221275663808243264826831928647721),(213,767612288667945322444228993049),(224,463926291117547561),(231,1042378157802076468892043608100),(242,6957158679035360798901875314835497),(248,1040455223880638665),(249,1744996),(252,51511966255614090670908775577913065522),(254,21270183535850636002678485998635655188),(270,4722875423716157071396),(278,576489892113285140),(281,1053966022695551133),(283,316950433490434823809950883876),(289,314474552673940248318202781732),(292,16040419490),(294,25691629228868609012572176),(299,1441222257086496815),(301,572025878931243040),(307,11806492730052581761041),(320,153521491788441837081213534228),(322,1387155418232823827),(323,1148550411634614487),(324,1387164214124494868),(333,21270183535849124734682970873263628324),(335,2535519103596072214991466532151316),(336,1153061708313092311),(340,1396149973103722518),(345,114852675792872077787537438),(348,114852565058364440001781790),(351,3726625148993387438105),(352,1441222252254404625),(356,6936791015617329299604),(377,116554742833239),(380,132506788896870),(381,77380144799411771899715744),(393,96718788444594050133336081),(399,302086991478316143573691940889),(405,99516675203221),(408,8523751509),(414,1333127619021185060),(415,77380144857950867521085542),(422,175808341246192966649061122052),(434,1071974373085733030),(435,77379554490086765215948960),(442,192971404951628),(454,129661279064764051601522700),(457,1153060606855192764),(464,3837377684774584754212),(465,69826907906105),(468,106390194929469984315351057),(469,11806492702014833950745),(470,562166743172481012388667231381406129405982),(472,4103511359879034376755541690397597659153285136),(476,9445746392767196111008),(479,38689205292383033906102303),(488,14647120165776485146642),(500,38690238368600704636330034),(503,96718788413088096477347896),(505,2596457951152719667373892253720598),(509,8191327264457341788313),(512,8523395679932774949014),(518,1387155418434150425),(519,38386973832962032149930006),(526,16107184253),(527,3394597273062768812051),(533,119310501748820),(535,9371954912317739548725),(538,487303126885849985665942617435662641807364),(543,129661795582611912733138970),(548,7971858522712300758637405562118176),(550,871548476862213607912668135453),(563,15385147560759205765140),(564,37480611550193828399513628),(568,9335065931624144658589),(578,32040113316027771239383056),(579,462800802300985605821259246572516774322180),(581,14648101949943616806937),(583,2287634978462371094548),(585,65289410679062857581273236),(599,8458081755154871775890431858081796),(601,940873120095208061235506823198),(618,68010268680586249578479773),(629,14499618279578013556770),(643,2760969),(645,7261736540480787026938862326505542),(650,17047404663),(655,123153826103381),(662,10920927395334351822856),(667,25388696716618210167922692),(671,2804112281281264459785),(681,14757962764753532796958),(683,742854090684827965436595552268),(687,70125113957525223174865049),(690,15436439719),(693,15237564612513603452950),(694,1711438235534499947),(695,1711438235534450789),(701,1441222253059842080),(711,139104396091610),(715,6490688014836316424392565904867352),(716,1351173903703474212),(717,132506788896868),(719,8052433563083203494042878869938201),(732,1153061708111528111),(734,13134568224771864559652),(738,108203214796077944535818278),(739,38084705520614416947855376),(740,4612235510914550005789),(744,13577312605487772540969),(759,8523364146487770816665),(767,12655015938597054988338),(774,29015916919841163728584713),(775,3791507817615355376105772702627328899638525968),(776,309511609325692409054964686870),(785,250090487439994155861417541637),(786,2596462902913983509956624336150550),(797,169331569106985),(800,215507366322201),(801,126033652970117782038814745),(803,10847144907794861588519),(813,4612172460519364100125),(816,10404346509174138716187),(825,217706389577753),(828,32946327961800136819097604),(829,250091696476507745731731668997),(830,216056316706820),(831,27202085455049552476389380),(832,218255339962372),(833,12080062505),(834,220459195646028),(835,217706389553168),(836,224852409729028),(837,224853215133712),(838,93394242494713510052266004),(839,3481897),(840,3449173),(841,213858098855952),(842,3547417),(843,12080971833),(845,14020102025499227414613),(846,12581233460404688822340),(847,3350793),(848,1026942225304035460),(849,128452869835063674763231274),(850,215507366297616),(851,15385134061506068627506),(852,220455168622608),(853,15532708014095745040434),(854,3763523139640452431888),(855,1612349146651205673),(856,382840056743927830),(857,97318457319579),(858,12618036868861838139465),(859,14499703850169487016021),(862,19608019702233996458672799008914849812),(864,3449113),(865,102762089264516544027852805),(866,14020102025499227594853),(867,3219739),(868,1085496718316462281),(870,3416349),(872,3514653),(873,3547421),(874,29015916919841163728584720),(876,463918595274252313),(877,3252519),(878,564539348152596590450059157577),(879,255046175757382101875277766692),(881,3449129),(882,2531625),(883,3547433),(884,3219755),(887,3350827),(888,3416365),(890,3481901),(891,3547437),(893,217894373831281602579136675848),(897,3547445),(898,292180448775607009915294654486),(901,37782843009601082367393808),(902,871548477452536443167740338208),(903,3547447),(904,3383611),(905,3416379),(907,1540282755446382617),(913,3547457),(914,216061149134924),(916,3252549),(923,3481969),(924,3514697),(925,32040223973968167777640452),(927,217710416576588),(928,11806492698715963465745),(929,224307486343244),(930,1071984270166532259),(935,13134568225872584187940),(937,1441222253663723537),(938,21270183535850635891957489159732084809),(940,316950432973813390959104466969),(942,3383639),(944,534855083523274103454310801556),(945,1396149973103845414),(947,1396149973103845398),(948,102762421305909871135793181),(952,218256615301124),(956,3514721),(957,1013430877136019610),(958,1603350193733673001),(960,15237560108916392214578),(962,3416421),(963,3449189),(964,1607853794636169308),(967,3383655),(969,279253966779498516),(972,77077913394053208400593041),(973,11806479210457606783001),(975,77077913344507014825640081),(978,106390194929471083759968285),(981,1148547113166889158),(982,8523409194030191943830),(983,316950433490457340159290130482),(984,89464237222579010602868744),(985,316950433490412281070654734372),(986,111225898279994892218925097),(987,37178453918299658727628836),(988,6937351684653888907434157033275417),(989,1441222253663944745),(990,103367511432038939215175750),(991,13134590742770135670820),(993,29319661241960341157855261),(994,11363577186163293044761),(999,3383679),(1000,11437661425872664985641),(1002,1711436584387600400),(1003,309517049787064624806682148880),(1004,12080840761),(1019,15436791927),(1021,29015916919841163728584717),(1022,1157565308946219104),(1026,1135032458007126116),(1027,139650124464228),(1033,1474617),(1034,1441222257086545976),(1035,846844682090604492249562021910),(1036,12618009843415447552025),(1037,99517145063570),(1038,3416373),(1040,77380144857964064948953233),(1041,1711438235534458939),(1042,3449141),(1043,3911115109376611991556),(1044,139103926231261),(1045,3416405),(1046,169328549208084),(1047,3481957),(1048,2924853),(1049,1387164214325846036),(1050,1697253593662491852804),(1051,5760432126237656003282143872712720),(1052,316944084194618862312706277384),(1053,3383607),(1054,2629943),(1055,77380144799411771899379857),(1056,3416445),(1057,3121473),(1058,37783433305407044100489241),(1059,13577380161132323209317),(1061,3514709),(1062,3121461),(1063,309521886043754398440942379028),(1064,11363649243757330972713),(1065,63144820948321707407148470924715950130),(1066,1711498158918287452),(1067,9408979020804519690448),(1068,1387164214325846066),(1069,1387139475112869929),(1070,871548477895258300936769241117),(1071,21762362033678585266511876),(1072,1745020),(1074,14020102025499227365405),(1076,3121467),(1077,11806492702015035252761),(1078,2576175540340658758244017975394329),(1079,1071983720276500646),(1080,106390194929471083827077149),(1081,3121521),(1082,1873567817488793632),(1083,4685950425765851422736),(1084,97021019827457707991564320),(1085,38690238400125902027882528),(1086,316950433490308698279225212957),(1087,3911115109377417396240),(1088,61147084234342491280401618561539637278),(1089,119310501748822),(1090,101716973527080),(1091,37782769240625442277589004),(1092,11400574281844173340708),(1093,119310501748832),(1094,101716168220724),(1095,38690312263669440865542217),(1096,187475256385637),(1098,1148541614534877334),(1099,12544177830023884120084),(1100,574473094970082794893887996036),(1101,2596457948433448315573356393431088),(1102,38690238463185092367122444),(1104,12819243169),(1105,1085497818029531354),(1106,267426484283635823224025587732),(1107,11400556267445663858724),(1108,70124191579785292424700040),(1109,14056905430107817787460),(1110,208915800236139),(1111,38690238400125902430535712),(1112,1711438235534327867),(1113,102815746965567),(1114,1711438235668815973),(1115,29017208250474767954706456),(1116,1441184319908741152),(1117,633893310309008307950823080080),(1118,38687692501721560006262804),(1119,13134568225872584286281),(1120,1535756613347213332),(1121,72846340749790159054356616),(1122,118788399289921860985339908),(1123,316951038064065637310834393150),(1125,1482876),(1127,1153061707440644286),(1128,1148557008301646014),(1129,140200551866512),(1130,172631513325594),(1131,2072628),(1133,12544348970109400285204),(1134,70124745022643749386526856),(1135,126035239624308495823052820),(1136,4722929483404561219616),(1137,8818588603513530818696),(1138,77380661380308926557708457),(1139,109958210052137),(1140,1607815856854024228),(1142,12544240881519320178708),(1144,99135754527523827993837585),(1145,103367511432038939215175702),(1146,1387155418232823833),(1147,1376313),(1149,128107467563177),(1150,31131537131188361877389316),(1151,6287802019076534844872670589353988),(1152,1387141124581662756),(1153,316950433490434828759296966704),(1154,11806492698715963498513),(1155,132503030800542),(1156,11474437817130834722832),(1157,1013430327178879174),(1158,1085496718383702214),(1159,8892235968219517862033),(1160,122607426191521),(1161,11363577186163292930073),(1162,563003285439946777),(1163,89464311135656095007449124),(1164,1711438235534458979),(1165,940942028977764203123557834788),(1166,4722929492200654307376),(1167,68727060521016),(1168,11437445230550160130089),(1169,208915733127269),(1170,940942028867007175288410570788),(1171,2629913),(1172,3514649),(1173,140754602934335),(1174,77380144848943669944123561),(1175,224856637816865),(1176,102762421346446116274118676),(1177,1441214009675546641),(1178,7221379649562506678158901750562836),(1179,102762421346442267177754644),(1180,1148557009174143198),(1181,107598567396306945705582628),(1182,10330573020586223763473),(1183,2924841),(1184,1387155418232823837),(1185,185270796533776),(1186,3246865667546287382536),(1187,11437373172956122202137),(1188,316950433158370914134779363376),(1189,391859900986597401),(1190,316950433490340241070950596628),(1191,309521886043754414385807376404),(1192,1387137824704372756),(1193,1697253590914048327684),(1194,169328549208100),(1195,12544339963460102823956),(1196,11843201542577732337689),(1198,3800475185030400983044),(1199,1441222253663920169),(1200,1035951623917723847),(1201,11806479210458009501725),(1202,11437512781245834379286),(1203,32644797613768523796258852),(1204,1265581867793776672),(1205,316939248491340398847466848264),(1206,1523775),(1207,3579051185408393289736),(1208,4686036000205145833520),(1209,14020102025497549430813),(1210,316950432383517580598654181401),(1211,227807566732857310913233305620),(1212,1148550411634417862),(1213,1148550411634417830),(1214,37782916796572979830325280),(1215,446489017697841258085495519626279550263364),(1216,1022577162761920213714421088281),(1217,1482852),(1218,103367511405016791560798230),(1220,126035239624308497970798660),(1221,20669964329),(1223,995415928669397190),(1224,12544200349122673451028),(1225,999917878961709203),(1226,1015860),(1227,9445818464107210014865),(1228,9298154428528259072029),(1229,15200531496286605164612),(1230,77380661380308376802107568),(1231,115457138711705835902058558),(1232,1396172513494868009),(1234,1153061708111863998),(1236,1148548761964437694),(1238,77380661380305079072645321),(1239,13134568226422339821604),(1240,140203706007647),(1241,11068532855527891509265),(1242,1071984270166909129),(1243,93394242494713510253731860),(1245,633902377437140877206304964765),(1246,8707908163812029923461),(1247,2072676),(1249,1148550412170936464),(1250,107598235323386772274618404),(1251,1876052),(1253,2190757759251544668352068463411268),(1254,33853834064321745101848592),(1255,13134568225872584024105),(1257,1744948),(1258,2941237),(1259,126035128867282862048190532),(1260,68625776815223577904447807984459251762),(1261,38687692501722660323229728),(1262,12544222869320035377172),(1263,13134590746069945851940),(1267,7099685189522523655457626275430420),(1268,973123633484091255527666499604),(1269,102762421292397422382063641),(1272,4722929482856751865924),(1275,89464347826477860678557704),(1278,12987070831177568526361),(1281,1148550411701772454),(1283,3726688208735562776580),(1284,1153061708514549982),(1285,33854018603831622046941233),(1286,106390194929469984315006999),(1289,14056833363716612964420),(1292,28412966877252668013035545),(1294,309521885896220996392001904713),(1295,13134644787616005505065),(1296,1391682661991022651),(1299,486445391383298089),(1300,26374201348),(1303,72846340934460285912645768),(1307,25692367197719545222733846),(1308,15704875175),(1309,855787295844049043),(1312,886458763938104537795170598953),(1315,51509978373941334535538124302714028036),(1317,1441222256012754975),(1318,14056968488198980911154),(1319,11400637341584805478450),(1320,132507057823962),(1321,2810197),(1322,111225898279995991730724912),(1323,316941969644381728381832921117),(1324,534854781291756143354450206856),(1325,13134969048988400787554),(1326,59155027327946957275708018381730652258),(1330,732894659137843769623208861734),(1332,14020102025498287956060),(1333,881506399244266231986234236964),(1334,6247120823229078816654041624477700),(1335,2596457948433374528594861323845661),(1336,11806492721256488837137),(1337,792320314680017686342433964080),(1339,119697676243873787523448929),(1340,1711438235534319645),(1341,1711438235534368859),(1342,1769961385082691605),(1344,103367511405016790554009622),(1345,871548477895258300936567914521),(1347,77380661380311127124738249),(1350,1153061708514517151),(1351,1148550412104376535),(1353,103370499912668569821438037),(1354,1085496718383702182),(1355,14020102025498287939661),(1356,107598382910851808959569961),(1357,881506399096678750455733854244),(1359,1711438235534458931),(1360,114859316634268655239495733),(1361,7221379650771543236786418746949652),(1362,105015105847459),(1365,1153061707440677054),(1366,1603343596663906357),(1367,13134644792563942072356),(1368,1153061708514181295),(1369,106692057435979169445617686),(1372,1067478470241067140),(1373,1787958191607398404),(1374,812120101642945084477869203524),(1376,2924887),(1377,111225898279995991998603281),(1381,14020088508102336061532),(1383,257508455088413780173075562532),(1385,14020102025497818177613),(1386,1067482317055295675),(1387,986392784616775837),(1388,9445872508951938695356),(1390,9445818464106941358256),(1391,12544200349672429264915),(1395,141295700803680),(1396,1711438235534549100),(1399,1071983719270121638),(1401,138554573095021),(1402,83568588398613),(1408,20669964324),(1409,62129320009781),(1412,93696104703964225967661075),(1413,89464348029142592689324040),(1415,11437445230550160056342),(1417,21762361988639290457923588),(1418,9445872506202488266909),(1419,124825317342716425280978979),(1420,14020102025498623320093),(1421,93696104703964225900666902),(1422,14020102025498623443021),(1428,106390194929471083827011616),(1429,747653619948109896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2486810,get4 s2486810 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2486810 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2263f581b51005 0x8203cc0790182 0x251a010c0790c0e 0x36441d875d1502) (w 0xbbc32e80aa80f3 0x200c09b880e811b 0x137c52d408f8fce 0x197444781728157)) (q (w 0x16941b984948183 0x1e843b780c110da 0x184354899f0c7a 0x5840b682530f9e) (w 0x96c07789710f82 0xadc30d865d1246 0x200c30982ef0042 0x3060f184ad101e))) (q (q (w 0x22444cf876b13cd 0x6e40d387d30cfa 0x90c321805f01ae 0xc7405f86b1016a) (w 0xbbc15b865d082e 0x29b202fc08d0c26 0x3b40b0816d0c4a 0xeac18681b9034e)) (q (w 0x1be438c8b01105a 0x17c3fa841b13b2 0x1fac04682710ff2 0xadc17786130182) (w 0x19743f88021011e 0x12b440788030c36 0x23e15b802080bf 0x1ffc0b782b704b5)))) (q (q (q (w 0x84401805f017f 0xf344a6405f901e 0x15cc3a140c1889e 0x4de31a80ed8b0a) (w 0x1faa0c5c44b01d9 0x364207808d0c12 0x1fe401082ef056e 0x13f2046c80f00be)) (q (w 0x125446341a78b1a 0x1aa4345876f01da 0xc340b0816d04a6 0x186c422865d061e) (w 0x113c412871d0373 0x1fac13889750f8a 0x203c32e84170c12 0x184c1778021056e))) (q (q (w 0x2343f883eb138e 0x236302805f80be 0x1d6c38181b51225 0xaf43f883cb13d6) (w 0x36407e41f78042 0x1fd2117c7011252 0x17c0fb82438c06 0x200c04687eb0ff2)) (q (w 0x25120fbc05f0c02 0xbc616e87e30352 0x1b1c27581170f01 0x82410586410356) (w 0x1a3c16682cf041a 0x5940b0883b0e22 0x103437d86f90dfe 0x1fbc174862704e6))))) (q (q (q (q (w 0x17c01a82bf05e2 0x1fc420b82bd0006 0x1fac01087f5016a 0x183c3224117811a) (w 0x21dc14082531416 0x118429384f70ae2 0x24d42fa85f9079a 0x20bc4f583e5090e)) (q (w 0x1bfc35f87d31096 0x190c01680310e02 0x6d418e89450516 0x105c19882bd0006) (w 0x26fc0d5c165016a 0x1fc401082dd0fc6 0x17c04687eb0fea 0x160c2344117822e))) (q (q (w 0xf942fc83cd09ee 0x105c0da831d13d6 0xb7c09189bf016a 0x1fd43f88629041a) (w 0xb343f784ad0fd6 0x1bfc388884b105e 0x9cc20686f90e02 0x45c3f782e90c4e)) (q (w 0x17c31c87f5085e 0x8404687eb0006 0x163a08bc05f0c06 0xb7e3388b1508e2) (w 0x7dc16f81ab0fc5 0x1fc43008803057e 0x1fd4198880b0042 0xc31c842f00be)))) (q (q (q (w 0x163a0d5c08d0fd6 0x44422386370ef6 0x1c4442582cf07ca 0x9cc20686f90e02) (w 0x6ac3f782e90c4e 0x19c43008803063a 0xcc420b80b51016 0x8431c87f5085e)) (q (w 0xc0fb87f100be 0x180c08b808d0fd6 0x4a43f3405f80be 0x18e428a83a305de) (w 0x1e428482a8811b 0x21b43e0883b1302 0x364177865d116a 0x102c04681e30042))) (q (q (w 0x14541d180210ff2 0x236a03cc80f0c72 0x9ec5148a7d064a 0xf342d284df0f5e) (w 0x18f40dc8373089e 0x1f3c39186910f46 0x1f043e687c70d16 0x94c0b0816d0c82)) (q (w 0x197412d88b512e2 0x8415b83310c36 0x1e41f582ef0c26 0x1e63fa8803101e) (w 0x1a1c3e687030915 0x5840b682530566 0x225a046c3ab061a 0x20ac2578913003a)))))) (q (q (q (q (q (w 0x117c046871b103a 0x2d420580c112ea 0x94c2cf8686811b 0xc340dc816102da) (w 0x186c04680030756 0x1cfa046c0210cba 0x122c456844f08be 0x1c6c40e884111be)) (q (w 0x8405a865d011a 0x1e63048078811b 0xadc03c808d0fd5 0x203c3fa802105de) (w 0x1f8c1e084d480f3 0x5740b2880b0906 0x184c12d80ef133e 0x22d43e087cf05de))) (q (q (w 0x1e4213865d0042 0x200c047880f00be 0x8405f80790c0e 0x1e43038803101e) (w 0x17a42a687e680f3 0x1fe2046c25104b2 0x1014210870501b2 0x2fe3028078811f)) (q (w 0x163c487846d1175 0x3ac247808d0fce 0xa8c0e383c10ce2 0xa0404786f91076) (w 0xb1c04482711602 0x59405780bf0fd6 0x8415b80eb0246 0x184c28f807905de)))) (q (q (q (w 0x2fe198880b00be 0x1274185858f0119 0x1c7426e84d302ba 0x2c043fc88250842) (w 0x18143f580891296 0xf0405f87e308f6 0xbbc309851f0ce2 0x1e402f8021056e)) (q (w 0x18043fa83311016 0x17ec27b402180f2 0x1e4301802080bf 0x1e60da821c8043) (w 0xa940e981d112a5 0xb6c3ee40898546 0xe64240408d8fda 0x3062a685e6817f))) (q (q (w 0x69a077c0bb0515 0x68c1414117865a 0xa2a094c6810ee2 0x4a40d3c0bd0366) (w 0x6660eb81988357 0x1a6a045c0450115 0x117c58e41b98c3e 0x7de33788ce83af)) (q (w 0xa640f6819b0591 0x18741c38684843b 0x6e431886351312 0x249c160425b9082) (w 0x186435e427b927a 0x113c21f428181b2 0x15fc31a42c18c3e 0x6e42b7887f08be))))) (q (q (q (q (w 0xfcc2fa86108593 0xba6009803a85bf 0x1f943f081f70fbd 0x23616582db011a) (w 0x1aac35186170b51 0xf6453e8a2909d2 0x2b9c32741f78166 0x61c124881105df)) (q (w 0x14fc114801112a6 0xbc610380fd0202 0x13a407d829d0d55 0x1a94514867d10be) (w 0x13842728b2a853b 0x14fc008822885eb 0x185c355829701f6 0xa7417a86a30b52))) (q (q (w 0x7dc178841707aa 0x81c2a8861d1472 0x234169874301da 0x117c227845705c2) (w 0x4634587a30d4a 0x4416a8111012d 0x4622b82e1011a 0x1bdc00885c70e2d)) (q (w 0x1f1c3e4875d0d2a 0x117c25987c10f9a 0x9840108457089e 0xbb412c823104be) (w 0x694177880683ef 0x1640c382290492 0x1a5417880b314fa 0x8a610386a50dee)))) (q (q (q (w 0x61c14bc24905dd 0x25c16986a50cfa 0xb8404682d50222 0x2cc361429d8f82) (w 0x1a443e68229053a 0xb8404682d30f8e 0x165417742299022 0x187451c82f50d46)) (q (w 0x81c3e487430aa2 0x1f2c08882c101da 0x204417087730932 0xa9a177c68b082e) (w 0x20420c7c5ed031e 0x1541c6429d853a 0xedc177829d0646 0xb040768229082e))) (q (q (w 0x1dcc3a681110932 0x23434582d505a6 0x204202ac7cb05c2 0xb6c3f142298caa) (w 0x1a2c0dc8136853b 0x924114413780aa 0x126c4ee8a7d030e 0x1a2c35284830ee6)) (q (w 0x1f2c34887791506 0xbbe20a82e10f8e 0x12cc178c5850c69 0xbbc16942f58372) (w 0x15602a829d05c2 0xf7407f80b30699 0x36430c899107e2 0x1a4402a83cb0816))))))) (q (q (q (q (q (q (w 0x1f343e3875d0d2a 0xbb40fb82f50f82 0x8c412f82610042 0xa5c169405584b2) (w 0x46c3f141f7853a 0x440358069052f 0x7dc10982d50d82 0xb8414e82d31022)) (q (w 0xf8c00e82228023 0x17d441380b3009a 0x21ec31881370b0a 0x25c0fb81870022) (w 0xb541698111040e 0x1c7438c82e11022 0x6e441586f10e3e 0xc5438d8841115a))) (q (q (w 0xbac010829d00aa 0x96c2a9401185da 0x4420a84571506 0x1c843bc802105da) (w 0xc5438d88410372 0x51c2a9401180aa 0x105422b8a8304b6 0x1c9422f825a826f)) (q (w 0x1c5c24b876b0ede 0x21040dc802105da 0xd2c40c42238816 0x2cc39f87290652) (w 0x13044c485850b02 0x88c22b897d08ce 0x1d7400883cb0816 0x6e439087790e32)))) (q (q (q (w 0xc5438d8841115a 0x27c10e401180aa 0x1b8c075827b12d6 0xbc0f183150e3a) (w 0x7b40ce8688843b 0x3ec03f8299009a 0x87420b83db075e 0x21fc04b8749005e)) (q (w 0xb5408887430e4a 0x1c641708021011a 0x1c7437186c10e3e 0x117c17682eb062a) (w 0x210400888ad0372 0x13602a83150e36 0xcec29c81cd0a21 0x3cc10e85a7082e))) (q (q (w 0x21fc39687970f3a 0x17ac2f987250e7e 0x21ec31885850b02 0xbac1768097009a) (w 0x1c7437187190f1e 0x44400888ad0372 0x1c6c420808d05aa 0xb840108055062a)) (q (w 0x2b9c46787f8809b 0x8409b804c811b 0x21040dc87210ef2 0x13602a83150e36) (w 0x25ac3b7802f0d51 0xbb438b80d9092e 0x1c643ae802105d6 0x21ea017c3150816))))) (q (q (q (q (w 0xba079c45f0b0a 0xc5438d88410372 0xbe026801100aa 0xca401a835113ed) (w 0x3b4344873f0e52 0x130456f89890b02 0xac017845712fa 0x20ac008804d0816)) (q (w 0x1de438e86e30d82 0x210445681b90e42 0x15407983150e36 0x1ffc4d487f88023) (w 0x173c2ca802b9022 0xbac176805900e2 0x89400a871f0e6e 0xa741698207044e))) (q (q (w 0xc5438d86f105c2 0xdd424b402f8042 0x841768717009b 0x15f44be802f00b3) (w 0x6e445680f30022 0x1c6438d875d1082 0x254a008c055062a 0xec07d8299162e)) (q (w 0x1d641f184170652 0x1b1c51486990cc2 0x1a2c35286930e56 0x88410f805300ae) (w 0x49c095813f0436 0x1f1c34a86d30d22 0x118c05787c10f9a 0xba41f1402f8462)))) (q (q (q (w 0x105c360869101f6 0x4ac34f82df0d9e 0x17d411080ed0286 0x6e4432863505ea) (w 0x118c05782cb005e 0x964118825f0022 0xf8c20b873a805f 0x219402985f512ae)) (q (w 0x20ac420812b0372 0x1c6c2c085730d9a 0xbc18a80f310f6 0xadc0088463015e) (w 0x89c00a82248023 0x1f3404b86f70d02 0x1adc31a402f8f82 0xee01781b9115a))) (q (q (w 0x3b40dc82c10f95 0x44410381870076 0x204416a82d303ee 0x9240154055853a) (w 0x444103803b030e 0x15f414e82d505a6 0x1aa43b7849900aa 0x58433986410d16)) (q (w 0x840b2816f02da 0xbc5148b1a8057 0x8943398641002a 0x1f3441d86f7044e) (w 0x1f5c31a40158f82 0x58400a81b9115a 0x63c3d7401582da 0x113c0598a7d1452)))))) (q (q (q (q (q (w 0x16430786410c3e 0x1d7434a86910e2e 0x1f043e687c71076 0xbac181816f02da) (w 0x186406c840b0796 0xbc0dc887e805f 0x81c00a85850ae6 0xa7416a82d30222)) (q (w 0x3640b2816d02c2 0xc0c175802b0c32 0x461708011060e 0xa0200ac45f05e1) (w 0x20fc1e5840b0906 0x202c046821300d2 0x4bc09687ff0016 0xb4c51d809f019e))) (q (q (w 0xae16d82d50236 0x5dc03484790269 0x7dc109821506f6 0xb4c56b81230ffe) (w 0xac16d82d50236 0x1842015c2e10042 0xf2c205802f81b2 0x843f187ff011a)) (q (w 0x199c32b82e10056 0x204418483050cca 0x22a008c0110042 0xcb41ce402b920e) (w 0x46008896c8077 0x75c43f82b90e81 0x15e0dc80558ada 0x194432784a31385)))) (q (q (q (w 0x11e441f40598cde 0x23d43f4407182ee 0x1c0c3e0875d0e2e 0x233c32884830f9a) (w 0x10c2045c2e10cde 0x5dc02d879f0056 0x194425188cf00b2 0xef4337864f0b6a)) (q (w 0x16b4555837b0fc6 0x18c4223866f0c9e 0x1f641e9808b10ca 0x25e170801101d6) (w 0x16c401803b0fe1 0x1f9c3f182c90db2 0x1ac256808d1012 0x2aac02c83c706f6))) (q (q (w 0x19bc32785b10b5a 0x18c431784470ad2 0x8404b808b10ca 0x4407587d905c2) (w 0xee17582ed1016 0x2d447a840b045d 0x12b43f5808d00b7 0x8401d83090117)) (q (w 0x4407587d905c2 0xc243eb89748077 0xbac176840b02da 0x843f5808d0116) (w 0x4407587d905c2 0xec30e861f095a 0x1c743e380568077 0xbb43f588f5104a))))) (q (q (q (q (w 0x1f64332801105d6 0xee01d801101d6 0x15e3f589150ffd 0x1444286834f0675) (w 0x4401d80568117 0x23b452986b48023 0x1c743e380548077 0x1563e381b9057a)) (q (w 0x4601080111021 0x203a04bc5ad06f5 0x4446540b38022 0x116409340118fd6) (w 0x17d42fc83ac819f 0x1c3442f801307c2 0x2774080849b097e 0x1ffa009c6a90ede))) (q (q (w 0x23443ff40f382de 0x14cc0d681ee8237 0x4b6027885e824f 0xaf401082650025) (w 0x212c49486f9016a 0x4e0b787010ef2 0x2ca045c7310115 0xe82097c2e10236)) (q (w 0x6d4270831d06ae 0x180400988030766 0xaf447a82d3040e 0xb7403a86930e8e) (w 0x12fc59484490fc6 0x1dcc08c849b019e 0x1d4352868b0d8e 0x1bec01083150fde)))) (q (q (q (w 0x1c743bc86d104e2 0x35442589dd104a 0x23d4380892901fa 0x22a009c2bd016a) (w 0x1ac43f868b09ca 0xdec404806906fa 0x16542d685b10b6a 0x193c40584a50952)) (q (w 0x4c32b86691256 0x212c07e89dd0532 0x1be4380878f1252 0xbb413888f50df6) (w 0xaf400182e305d6 0xb840598011016a 0x1fe2009c7f9025e 0x4a045c4150236))) (q (q (w 0xb84059808b01e6 0x4c46887f88027 0x16a009c0b305c2 0x16e0098011057a) (w 0x1be441d875d0f71 0x1ffc336827111ea 0x4c0598011057a 0x2042008c05b02de)) (q (w 0x4600880138042 0x2b9a02dc8cf0ffd 0x6e415c408b84c2 0x1c404b40b383ae) (w 0x25e0bb883f08de 0x1dbc4fe80d70935 0x20ec12d8779054a 0x187c38c871b0e42)))))))) (q (q (q (q (q (q (q (w 0x211418785f70bd6 0x44010816f08ae 0x3ce20a87fe81ab 0x211418785f712b1) (w 0x135a08cc01102de 0x208208dc2fb0862 0x29f44f4412f8a9a 0x15740c884970ed6)) (q (w 0xb3c166843b0282 0xc7c38387131056 0x16342a385de826b 0x4663338118826f) (w 0x20ec4208a9f128d 0x15f418687190e36 0x286209fc66504c2 0x36413c82a5026a))) (q (q (w 0x4d6310840b0796 0x4d206ac41501a9 0x51424b41358c32 0xc401680888283) (w 0x1be437d883b005b 0xc05a88f504e2 0xc63f587f11012 0x443fc894b0fd5)) (q (w 0x95c4128054828b 0x1563f5880b11ea 0x1520b6c8f50fd5 0x1ac441280d70e3a) (w 0x107400887eb02da 0x63e325882080ab 0x356333811901a9 0x19bc1e084a106cd)))) (q (q (q (w 0x67633789ac8323 0xdaa0fbc6e503d9 0x5341804215808a 0x87624486868437) (w 0xeaa10fc1b51275 0x8863ff816f0cd2 0x16b43cc839b06f5 0x10c4097854d0056)) (q (w 0x1a448383c70f3e 0xae08d849f0946 0x17f420180d30e09 0x166c3cc411b8022) (w 0xff2097c5690b02 0x1c141a280d3011e 0x128400885fd0236 0x222047c8090c2e))) (q (q (w 0x4bc4a785f700a6 0x1d4441d861700d6 0x4ac23180af07be 0x23c1ef875b0da6) (w 0xbfc4698809120e 0x59400888cf050e 0x226231880b015e 0x1fe4017c3cb005d)) (q (w 0xb408040898112 0x64441d86950fe2 0xf7c0a687510eb6 0x202404783010c2e) (w 0x23454782870b6a 0x2bc0b280110042 0x9e4231880b095a 0x402016c7f90fde))))) (q (q (q (q (w 0x1a54520830b03d6 0x1d6c41d878f0e46 0x4404783df0ea2 0x23e40480af02ca) (w 0x2be201896107f9 0xc3a080c3c51259 0x15d443d411b90f2 0x1a404b87e283d7)) (q (w 0x19bc1a2840302ae 0x1f8a04bc5b50942 0x16d404b819102ee 0x25e3378a8f119e) (w 0x203a0c8c0d50ffd 0x22401640d581aa 0x1455c8a2e805b 0x1a407385e9008a))) (q (q (w 0x55c1e0854d120e 0x101420b83fd0fe2 0x16fc1f583d3005a 0x25c33788cf0942) (w 0x16d40758609050e 0xb6302880f151e 0x35401681911001 0x1f441fe402d8c0a)) (q (w 0x23c3ca84050e1e 0x200c40487e70d5e 0x1284304801108c6 0x2a3c04b8595101e) (w 0x1ffc0168605050e 0x1e0a016c60501aa 0x22fc36e80d30ad6 0x200c1a287f10806)))) (q (q (q (w 0x22640486170c12 0x210415285f70d89 0x23e38c871b1076 0x1e1c462832509e1) (w 0x2cc3e087c71076 0xc3412b81610c82 0xff4069808f061e 0x185c26f80890842)) (q (w 0x2bcc404880b0a4a 0x182430280111006 0x226016841d0942 0x1e1442081d70145) (w 0x1a4455140979056 0x1f1c3e480f5105e 0x58435682c906b6 0x1cd418782570626))) (q (q (w 0x14c44f880970e36 0x1fc420b8011063a 0x10744018af31016 0xfac04484ff03e2) (w 0x128401686090c0a 0x3543ff8605101e 0x8cc41f402d8c0a 0x1e4a038c17700e2)) (q (w 0x34c00887eb016a 0xb42508287015e 0x15202bc02d00ae 0x28da02ac057005a) (w 0x200c0ce87f1063a 0x1c430088290fc6 0x34c50487eb101e 0x55c54785b500d2)))))) (q (q (q (q (q (w 0xa1c057866f119e 0x150c01840578942 0x9443f382030a9a 0x1d8c18581c703ce) (w 0x25bc41d871d0052 0x5b413886f9104a 0x1fac00880eb058e 0x15c07987ff02de)) (q (w 0x2ac2018c02d00aa 0x25fa02bc06911a6 0x14c43f389350336 0x200c28982bf063a) (w 0x10140e386011272 0x203c40582c70fe2 0x1eb420183fd0ec6 0x1ce4425882f015e))) (q (q (w 0x1c0437f80d31076 0x3ac47a86b10df2 0x22625087eb016a 0x22204bc9bf101d) (w 0x15401680310022 0x226110880a80ab 0x22438d881d11e9 0xb400887eb00aa)) (q (w 0x1c4469402d8062 0x282432686510b6a 0x4bc31940318cde 0x1f9c483802b088e) (w 0x17dc1e980eb161e 0x128c02b817f00ca 0x1d9438788410cde 0x286438b875f01b2)))) (q (q (q (w 0x4d43f780310906 0xbc3f18021095a 0xb43fc80110816 0x16c44bd8aee8057) (w 0x71c01580559012 0x1c5c3b2870f0552 0x1f8c3f780310906 0x84017813501b2)) (q (w 0x1fe420584ad0022 0x4643ff402b805a 0xae015802d0ff2 0xb43fc8011027d) (w 0x464ca802b1016 0x4413f802d0289 0x22942f981fc8023 0x2a4a015c5750a62))) (q (q (w 0xadc008402d8eba 0x232008c0211022 0x3f41d580d905c2 0x1c0441289290e3a) (w 0x18e430587eb105a 0xbe3ff80110fea 0x3643fc841b1129 0x25a2038c7f501a6)) (q (w 0x1c401780fd04c2 0x80a017c0110ffe 0x71c0e8802905f2 0x20ec49482a701fe) (w 0x4a434086f90e02 0x1d9a044c2710006 0x2be18780a3907a 0x94412f80890d0d))))) (q (q (q (q (w 0x200c2a482008113 0x2c0455081c70336 0x20ec40e8841054e 0x25ac38c871b0052) (w 0xbac1768089062a 0x9c405080b1015e 0x182c3f582c70006 0x203c3fa80eb1016)) (q (w 0xbc00887ff00e2 0x84403682268113 0xbb40d186eb0d0e 0x2c04094856d05d6) (w 0x182c3f580a1015e 0x3c378881d1082 0x15f418a896b0e36 0xb2c017808904c2))) (q (q (w 0x1ffc038880f0fea 0x23944dd402f8022 0x10443f883c10a9a 0x1fac05782e1011a) (w 0x18e44058ae70c16 0x1ffc03887f508ea 0x1fa036c4050022 0x29b4413838100a2)) (q (w 0x6cc30f80f70142 0x15b417582ed0346 0x2bc580862f105a 0x210430586350fd6) (w 0xc5438d871f103a 0xbc03682610afa 0x1fd440787ff00e2 0x172a017c0110fce)))) (q (q (q (w 0x1461308847100a 0xb8c03880af13a5 0x1fbc00887f50ffe 0x20c43a7402f805e) (w 0x200c2c081b510b2 0x150c2a487f11012 0x228c3cc406d8a9a 0x2aac02c85ad04d6)) (q (w 0x1d3c3f8407f8c9e 0x1642d8890f1012 0xa9c02cc1c70c9e 0x208441d882f0c96) (w 0x216402b86f90dfe 0x200c2518581036a 0x9c403686070062 0x182c3f582c70006))) (q (q (w 0x10743fa865701d6 0x443ff8071101e 0x22610c830a80af 0xb32057c01102e5) (w 0x1c4c38c89550112 0x1d9c383883b103a 0x9e431080af0fd6 0x1c402b87ef05c6)) (q (w 0x443f3880f0ffe 0x63c469402f805e 0x9c4036803100fe 0x443fa860b0fd6) (w 0xb8402c40318ffe 0x20ec41782a5054e 0x6d442c86f90dfe 0x15e13880030b02))))))) (q (q (q (q (q (q (w 0x1c402b80311005 0x1fd43ff860b0fd6 0x28c40a40318022 0x25540d98a6c80af) (w 0xdec1dc87f080b3 0x40c4d285311556 0x9c458181b51012 0x15c17081f30afa)) (q (w 0x1c440780311016 0x1fd43ff860b0fd6 0x271a018c15d0022 0x191c112407f8022) (w 0x1bfc41d86f5054e 0x2c0c0da88590df2 0x19cc36d807f1006 0x22c2be805705d6))) (q (q (w 0xc138803115ce 0x3ac30587eb058e 0x1fd43f3802f0c72 0x443ff8071101e) (w 0x210438c88528063 0x1884383883b0e26 0x1fe4143880880af 0x15c15289470c2e)) (q (w 0x44038891f1016 0xc43f7827905c6 0x7ca018c7ff101e 0x1d9c383881d10b2) (w 0x1c430587eb04e2 0xc418480110fea 0x162017c02f0ffe 0x1d3a018c9550346)))) (q (q (q (w 0xc202bc581036a 0xbac12f87d5109a 0x116c43d405985da 0x29dc30f80ed104e) (w 0x6cc05086810d12 0x255441688ad0346 0x1e6c38d881d1082 0xc2044c66702de)) (q (w 0xc3c06b871b103a 0x94c4848059054a 0xc138808904be 0x199c05787eb0063) (w 0xbe017816f101e 0x2c02045c0110485 0x22c01740a1836a 0x22402c8962805f))) (q (q (w 0x2b441688250e3a 0xd4c4a980fe80b3 0x6941084089834a 0x1a2c027822b044e) (w 0x23c37782eb05da 0x15bc57480710e86 0x114c37888410ffe 0x21ec38d845d08ca)) (q (w 0x1994130891f062a 0x23e2c081650022 0x8ac20880530259 0x71c1018251011a) (w 0xb8417582ed0052 0x1d9c07d80fd054e 0x20ec49486f500e2 0x1be438086ff0ffe))))) (q (q (q (q (w 0x2840da805900da 0xb1c00180ad04e2 0x23c40580af0fd6 0x59403f88030b02) (w 0x4407587e3101e 0x1f9c045802f0c72 0x25cc4218962805f 0x17a202cc66705c6)) (q (w 0x94c186406d8b1a 0x6c40fa407185d6 0x23649f84f880ff 0x9640d685810f62) (w 0x160448d408f8a6a 0x2be29a8a1e8147 0x412058c25d024d 0x2407081c5018a))) (q (q (w 0xbc3ed4005800a 0x2ce0b583148013 0xae2062c27310b1 0x29e4186830f02be) (w 0x160414d40d58cca 0x174c2ce88b681af 0x73456740e78b96 0x3ce0d482710562)) (q (w 0x18d207ac3c50bcd 0x22ac31640f78afa 0x3f6526863281f7 0x1e0207fc3f70685) (w 0x91c2b341198c42 0x17ec03b41278c9e 0x13e203bc1030f6e 0x40e2c1822b0712)))) (q (q (q (w 0x2c6443f82b91209 0x37a094c56d14f2 0x37e15382a30286 0x4b63be85810f11) (w 0x26f2097c0e307fd 0x129402e41358a96 0x17600183f91216 0x22b400a81b90e7d)) (q (w 0x5160728106827f 0x5863c288411249 0x5962ba853109e1 0x21043c281ad0145) (w 0x18c40c5862e8147 0xb3c434862e82db 0x62e192868082ef 0x1ed20c7c113059d))) (q (q (w 0x112c31641918afa 0x96443d419d8c3e 0x99405941b98b02 0xb9438588b0838b) (w 0x115c45841d785ce 0x7c64db882c83cf 0x26ba039c07306b9 0x7f642c81b50af2)) (q (w 0xaa108c6651029 0x161c2ef402b8812 0x9c405d89768443 0x89e34e83dc8447) (w 0x104c33184570eaa 0x14ec404422f863a 0x91e27f83448467 0x2022124c4ff068d)))))) (q (q (q (q (q (w 0x145c404425b8b62 0x9ee28e880884e7 0x2022140c5191011 0x148440442878a36) (w 0x78627f81e08533 0x202214dc4ff0ac9 0x14f440442a98a82 0xafe27f854e8573)) (q (w 0x2022160c5451011 0x16dc40442c98b56 0xb6e2dd88088597 0x202216fc5b31011) (w 0x76440442e58682 0x76e0ed880883b3 0x20220eec1dd1011 0x1eac40442e9933a))) (q (q (w 0xbc6546880885df 0x202217aca951011 0x26d440442f78d92 0xc0e200880885f7) (w 0x2022182c5ef1011 0x2a1c404430792f2 0xc4e4d288088613 0x1fda18fc86f1011)) (q (w 0x1d14404432389fe 0xcc64868808865b 0x3ea19dca031011 0x15d411785f50bf2) (w 0x115c3318531063a 0x8be4ab863281f7 0x8562a683c50429 0x6621a0c23f03bd)))) (q (q (q (w 0x1d458941998426 0x50c48b8b0b0462 0x9c400182a71342 0x22fa03ac1cd0562) (w 0xce430a89851582 0x84e0ed80688287 0x6a44c586e50679 0xa9e03580688463)) (q (w 0xc0203ac32500e9 0x265c0ac88d30482 0xcf6327864d0bc2 0x16fc3fe825b05f2) (w 0xd1e17c8286868b 0x4ba1a5c25b0c99 0x6b43df412f85ca 0x1f1c07883e2869b))) (q (q (w 0x13e43c587871096 0x193a078c31d0a6a 0x2ec14f434f84b6 0xd460208204853f) (w 0x157a08cc2790231 0x17e40b243538a9a 0x5921abc31d07c6 0x5963ab85f3105e)) (q (w 0x6c4297831d0741 0x1d41d0435b89be 0x6c426f835b0a52 0x1bfc34786f91076) (w 0x6c403b40758c76 0xc2203bc5750a66 0x1f4242435b8776 0x1da03ec4c1097a))))) (q (q (q (q (w 0x275435740778cca 0xb9413d435d8c76 0xd7e21387fe84f7 0x1ffa1b3c66d0ffd) (w 0x10a43ff43738ce2 0xdf626187fe86eb 0x1ffa1c0c47b0ffd 0x5f43ff417f82fe)) (q (w 0xe1e23a87fe82fb 0x1ffa1c4c66f0ffd 0x11e43ff438d88ee 0xe7623987fe8737) (w 0x1ffa1d1c3bd0ffd 0x127c3ff43ab8942 0xebe25187fe875b 0x1ffa1dbc4c50ffd))) (q (q (w 0xf043ff43b9898e 0xf061e187fe877b 0x1ffa1e1c4cb0ffd 0x13343ff43c7878e) (w 0xf5626787fe879b 0x1ffa1ebc4c90ffd 0x106c3ff43d98846 0xf8623587fe87b7)) (q (w 0x1ffa1f2c4d10ffd 0x11bc3ff43f388da 0xffe24e87fe87ef 0x1ffa0bcc1790ffd) (w 0x13743ff41818302 0x100e26987fe8803 0x1ffa206c4d70ffd 0x136c3ff440f89b2)))) (q (q (q (w 0x105625684aa8823 0x19da1e4c4ad0791 0x12b423f4417895a 0x61625681848837) (w 0x4ba09bc3bb026d 0x15e410f412f884a 0x10861578940843f 0x88a03cc2af00f1)) (q (w 0xaec0e24223855e 0x5de3108176838b 0xdea094c6650251 0xe3e1b7836d071e) (w 0x100a211c3ab1411 0x1002213c40d010e 0x2bd43fa44298746 0xf2c20483de885b))) (q (q (w 0xc9c394873e885f 0x8861648220864f 0x13da03bc2bb00ed 0x209441787c71232) (w 0x179a164cb010dfe 0x18844274431920e 0x15e4188056887f 0xdba224c3c70821)) (q (w 0xeac1fc4453877a 0xe561ca848088ab 0xe4620683910821 0x2392230c2410b71) (w 0xe341bd44658a9a 0xbc420a446787e6 0xd4403442f18696 0xeb41a54351920e))))))))) (q (q (q (q (q (q (q (q (w 0x3b60768a9688d3 0x1a1c12a82eb0619 0x6aa235ca4b14e2 0x6c14541ab850a) (w 0x76c461401b803a 0x15341de8370803b 0xe7c2e08a5c88db 0x11c62c0863488df)) (q (w 0x2a6a239c00312c9 0x1fa23ac81d0f0a 0x177a019c03304c6 0x222c2494263877a) (w 0xd7c1de840088ef 0x9ee0ec827a88f3 0x11ee12f82530d0d 0x104223ec3c10801))) (q (q (w 0x86a23fc1810782 0x1944240c8d3049e 0x120420644858c9a 0xf6402d864d084e) (w 0x21040d5813e80b7 0x6040bc80688357 0x11561ed84548903 0x432243c45d0c69)) (q (w 0x2712244c0471116 0x79a245c4df0a4e 0x20da0f3c6671426 0x114a247c6810172) (w 0x43a229c0471116 0x15342294491804a 0x1f0421b863288a7 0x10de38a87110d56)))) (q (q (q (w 0xb3c21c843d01f9 0x3641e840fd886e 0x21345654095812a 0x71633481c487a3) (w 0xd3a21bc1cd08e5 0xb0413d44398712 0x9dc00d867884f7 0xa0c54d8a6b04ea)) (q (w 0x9de1c482e88037 0x1cfa13ec27d1611 0x37a21ec61d0c3e 0x124e0e3834307d6) (w 0x125632781590829 0x16b42b382d10c9d 0x125e17682a485a3 0x1052211c3890845))) (q (q (w 0x1f6a0aac44302aa 0x96c19e44198832 0x16b424a8a088887 0x58c0b886a4892b) (w 0xf6e1ed83f88933 0xfe634080dd0d0d 0xde1da8507006d 0x137c18e83210869)) (q (w 0x10d620383dc876b 0x179c120c2410c9d 0x5ac43d449b8b6a 0xdb40438490893b) (w 0x1272248c36f1132 0x5943aa449d88ba 0x10241e5831d07ba 0x1e3c28586b482cb))))) (q (q (q (q (w 0x127e30a83390eba 0x1042250c8d30ca9 0xe2420144a38902 0xbb415944ab877a) (w 0x1ca159c30f062a 0x4e440b407380f6 0x21cc31a407b827a 0x78209cc57d0322)) (q (w 0x22b40eb413d832a 0x209437a87c70aae 0x3c006828b0dfe 0x29ca000c6670002) (w 0x22b40b6861f01da 0x199c18a892f001b 0x1dc414188250f8e 0x1a9434386e90002))) (q (q (w 0x58c538830d0352 0x96415d8667062a 0xaec33380708003 0x199c00640018002) (w 0x3e5108900801b 0x3b62be83d112a9 0x16a0b6c57d0f65 0xef4251405b8756)) (q (w 0xf1402183708323 0x75e3348a568087 0xa2e1c483ab0ca5 0x137c45f849f0f05) (w 0xf462bc87b4861f 0xfb212ec25d14a9 0x9f452343ed8bfe 0xef42a385e884fb)))) (q (q (q (w 0x20b40d7827c8947 0x43a0d7c2710506 0xa0a04cc10d0132 0x43613881af033e) (w 0x51e2cb81470099 0x266a0cfc3d90819 0xf2c26f831d093e 0x7ae13281ea835f)) (q (w 0xf7a13ec3250769 0x1a82053c3cf014e 0x1252012c3e7004a 0x4f4101432586f2) (w 0x23c401b8358827b 0x127c187838b0e66 0x137c2048339035e 0xba201bc527063a))) (q (q (w 0x204042836f0492 0x35e20980d6835f 0x1c4006c92f0019 0xba615a82590af6) (w 0xa2206ec0dd092d 0x1d5c381882f00be 0x17e0da85810eb6 0x17f42fc88890511)) (q (w 0x2d40da805f13d6 0x1b205ac581063a 0x16040b0406d8746 0x1e140fe4161835a) (w 0x93c24041fd903a 0xd66176887e861f 0x1e1450f858114d1 0xf4087438b9082)))))) (q (q (q (q (q (w 0x4bc005403d819a 0x1ac25040cd84f6 0x3d62a680f4876b 0x1662116c16b0459) (w 0x6f445443cf8dee 0x1256199830487cf 0x1f3441d87030219 0xbb406a410d8f82)) (q (w 0x1f1c12b8b190252 0x54416b40d58e3a 0x12b60be87e2892f 0x35a257c0bb1065) (w 0x1741c740d788ae 0x11c2a682f705ca 0x11a4408438f884a 0x9de1de82768963))) (q (q (w 0x12ce4eb877710e1 0x6aa25cc4571595 0x49c03441ab903a 0xebc2c48373078e) (w 0x193c1688300824f 0x17941d7846115b2 0xdcc2d68589024e 0x1f6c00887f485a3)) (q (w 0x94162810f097b 0x108c12482bf06d2 0x244448388570c06 0xebc23080690106) (w 0x16b42c481270bca 0x1814168837d06e6 0x65c02a42bf8c02 0x17944838423057e)))) (q (q (q (w 0xdcc2d68589024e 0x16242d68567075e 0x65e00887da824f 0xdcc2d681270c99) (w 0xdcc242840e824f 0x103a15fc12708ce 0x443ed818108ce 0xafc1b981270486)) (q (w 0xb16222837a857f 0x137c293831d1395 0x1a40a982c485a3 0xf34328864d0b6a) (w 0xdcc15f83a3078e 0x642454153824e 0x1d7c0f28785006e 0x1fc401d83390d6a))) (q (q (w 0x3ac24184050b7e 0x54c1d583231116 0x25c1b986030fea 0x54c1d587f90c52) (w 0x7bc23a86e08033 0x1fd43f887e7063a 0x180c3f58697036a 0x179412880971116)) (q (w 0x1540e383d704b6 0x641a284430a46 0x54c1d583730c0a 0x163c30184bd0c52) (w 0x121200cc153075a 0xfcc01bc40d084e 0xdcc2c7803b875a 0xdcc01d40978032))))) (q (q (q (q (w 0x9042f2403b8032 0x49c1bd41538b6a 0x120425e403b8076 0xe341d1842902a6) (w 0x6404b86030076 0xf643b0401986e6 0x64009403b8902 0x1fc419c82d08033)) (q (w 0x203a04bc8030ff2 0x1fe205ac019016a 0x16c29384df093e 0x1f6c010881108d2) (w 0x20bc2de405b816a 0x12bc02f86ff07c6 0x1f8c05d8581036a 0x203c02d844707ee))) (q (q (w 0x16e3f8831d0032 0x17e37c82710511 0x4a05ac3ff033d 0x149c55e4127875a) (w 0xe7c010881108d2 0x1fe42048127081e 0x1f8c0be83f7016a 0x1ccc02f842d0176)) (q (w 0x1fc418e83d300b6 0x16fc0108ae680b7 0xf841d6803680bf 0x1f6c36c8008806f) (w 0x1fd412384550ff2 0x204423487f100b6 0xda05ac05f0042 0x16c3fa80b506ea)))) (q (q (q (w 0xde010881100be 0xf843f380750fe9 0x222c0c8840308ca 0x17c23483ad01d6) (w 0x16e1de80211022 0x1fd41f0835f0955 0xdc02d87db0022 0xde0108811075a)) (q (w 0x9241b483170741 0x16e0d884df0a52 0x12402d82a90935 0x20440c1806901a2) (w 0x1f6c00887f50042 0xc5c453404983c6 0x924056836912a2 0x9dc29187e309be))) (q (q (w 0x2140d7817f0102 0x100c1d5814f0092 0x17c1de835f08f2 0x1fd40d880211022) (w 0x14b2024c7db0022 0xd431d86ff0d1e 0x2402487f10fb6 0xc4a01ac0211022)) (q (w 0x251c06c82e1086e 0x1fe437c883b04e2 0xdec056842312a2 0xd41c3839d0fc6) (w 0x2400881b10fea 0x84408805f0fb6 0x71c02a4009806e 0x20441708438806b))))))) (q (q (q (q (q (q (w 0xd43b140498042 0x12405086f91076 0x255201ac0211022 0x1fc402ac1b500ae) (w 0x203c0e087e708a6 0xd412480090032 0x6402a880e80af 0x16543274055806a)) (q (w 0x1fc422987e706ba 0x92402b82e100aa 0x84408805f006a 0x228414540358012) (w 0x12041cc85b50bca 0xdec1d184110806 0xd421183d90756 0x8440880370012))) (q (q (w 0x9fc409803580be 0x21fc037822a806f 0x187c30e83850dea 0x1bfc17682eb13b6) (w 0x9841f4816d0592 0x2bcc0da895500f2 0xdc409880b083a 0x9c431484ed04fe)) (q (w 0x1fc429a880280ab 0x16e4a183b280af 0x20616f824b050d 0x21640585331305) (w 0x2b624e80490619 0x11ac0e780a70315 0x9440f4827705e6 0x1f1c3918691015a)))) (q (q (q (w 0x1fe40c386350f9a 0x118c1e9852305f6 0x2b6009825b056a 0xbcc0b5898910e9) (w 0x2b205ac46307a6 0x21430488030b02 0xc2405f8400815b 0x11a41de888b0902)) (q (w 0x18a405686570cce 0x21419d81dd0246 0x2b61e980130a46 0x199c22e816b0371) (w 0x2b60568172817f 0x34613b83410675 0x78c06882b5017d 0x2b43fa86071006))) (q (q (w 0x2fe2918013010a 0x9443fc88f70169 0x178c097865715ce 0xe5c197800b06b6) (w 0x96c2df86390776 0xed44e640b5862e 0x130400a848301a3 0x1ddc3f787c710e2)) (q (w 0x26244f881e70d22 0x2b9c179816b07ba 0x96c2df86390cae 0xf2c2a8846307a6) (w 0x179c450840081b3 0xd8406c8325069e 0xdec17b82ef0ff2 0x48c3148349072a))))) (q (q (q (q (w 0x36618b83d304b6 0x15a424182f30965 0xcf41a586670ff2 0xf4c12d84690542) (w 0xe0c068412788c6 0x219431a84830c3a 0x1fbc3e388710982 0x26240f386910eee)) (q (w 0xf4c1e582f307ba 0x1fe2068c16b08c6 0x195c57380d105f6 0x2d406c8433024e) (w 0x16fc1a48639062e 0x91414340b584b6 0x1fbc3de82d9066e 0x1dd42f586210eba))) (q (q (w 0x129c438802700d2 0x118c24181550c92 0x162013c16b0cae 0x12843f78059856a) (w 0x2b9c179802701a3 0x96c2df86390a46 0x9e3fc801307a6 0xb8424182b50235)) (q (w 0xd2c333816b05e6 0x1fe40138469069e 0x4c12d852305f6 0x9b206cc46307a6) (w 0xbc413b83bd0936 0x1dd401682868237 0x19c43885eb03be 0x2b9c17984150b92)))) (q (q (q (w 0x18e4241811b0cae 0x1fe41e9825b0b7e 0x18e402c8ae6805b 0xb425087ef0b7e) (w 0x2fc05a804301b2 0x96c29181e3015a 0xb41a58013010a 0x2b405a804301b2)) (q (w 0x2fc29181e30026 0xfc0054059810a 0x164172812f06da 0x4c29181e3016a) (w 0xfe05f80ad010a 0x22ba02cc3070025 0x193c170816b0cce 0x179c18482510ad2))) (q (q (w 0xad443d40b584b6 0x260a06cc16b08c6 0x195c12880d90b02 0x1a8c11e831081b3) (w 0xca4271820f04aa 0x1d1c39486810d26 0x27341d9861d0e96 0x11341bf80b9091a)) (q (w 0xf741ef80a710e2 0x1f2c39186910ef2 0x196c3e687c70f92 0x3642f185690c6a) (w 0x96c2df852300d6 0x5ac32b83cb08c6 0xb406840a78026 0xd8c05a80a7004e)))))) (q (q (q (q (q (w 0x96c1a4852303c6 0x118c0568013010a 0x10944418405017e 0x21402c803f1116) (w 0x29cc12a887e8027 0x186413c86aa804f 0x188421583cb005b 0x4c02b403f8fde)) (q (w 0x1c6c18640138a52 0x247202cc2590146 0x84c0114085856a 0xc140a58491019a) (w 0xcac02382c31106 0x1fe413d82e50582 0x29e1d588108047 0x2042056ca4d0c5d))) (q (q (w 0xb8c15140b58712 0xa1455d82828173 0x2340f740bf834e 0x200c3f88057063a) (w 0x2b4c53d8026811b 0x3461b38810804f 0x36640186df0fcd 0x204208dc3ad1021)) (q (w 0x1dc0f941279362 0x9a097c0110fea 0x7ca013c56f1496 0xb9c0c740098012) (w 0x1fd40758008829f 0x202a004c2bd0022 0x84408802f025e 0x264078009057a)))) (q (q (q (w 0x203c33382bd0061 0x26045800902de 0x7b2017c0030219 0x209406a40018002) (w 0x1b52018c6650842 0x276c176806f001a 0x2413082110456 0x1f1c37f86f504e2)) (q (w 0x2c04412871d04ae 0x14dc416400d8cca 0x20ec40e81ab054a 0x68c10887190e36) (w 0x9c433280090006 0x10fc05d87f480df 0x191a045c44707c2 0x70c09a40d5846a))) (q (q (w 0x45e2a38116821b 0x72080c26b0201 0x8cc110401d85f2 0x4d6445847e825f) (w 0x3d201ec2c30079 0x10240a140f584d6 0x54e44581908287 0xf420b6c53304b9)) (q (w 0x186406e416f8a66 0x2e613c80b881bb 0x1ea019c2bb0065 0x4403a407b8276) (w 0x5f633281ea80eb 0x11ba07ec61f01f9 0xac4017417f8b86 0x60e33382e8805f))))) (q (q (q (q (w 0x20420c5c66b1021 0x16b4408418f84b6 0x67e2da88108323 0x20420d7c2db1021) (w 0x129440841b98952 0x70e17f88108383 0x20420eec2fd1021 0xebc40841e58596)) (q (w 0x7a6329881083cf 0x20420f5c64f1021 0x193440841ed8ca2 0x47608e87e283e7) (w 0x1f8a08fc11f0fc5 0x30c3f140c98192 0x83e16e87e28187 0x1f8a0bdc17b0fc5))) (q (q (w 0x5d43f140c7818e 0x8461fb87e282eb 0x1f8a109c39b0fc5 0x4cc3f142218702) (w 0x4c609887e28267 0x7aa091c1230309 0x241c0604185833e 0x56e14b815a8183)) (q (w 0x7cc14c80a70685 0xf2c21a424183ca 0x77e0ee81de848b 0x9560d888e91531) (w 0x92212dc2a904c5 0x8541b8825d884a 0x1bfc41784f7062e 0xf143f582c70142)))) (q (q (q (w 0x1fac0da84df008a 0x162c09e88030c0a 0x3d4080818f0ad2 0x241c0ee8069008a) (w 0x63c1a340458386 0x2ec4608936842b 0x9c44ca4263836a 0x1fe420587da84d7)) (q (w 0xef4154837084ef 0x2d4258837a84f7 0xedc0ac84308507 0xa1e17c81f303d6) (w 0xa2602f88f70042 0xf94145c3d50861 0x5e414542a182f2 0x1fac01b880282f3))) (q (q (w 0xa2e15b87da806f 0x11c23b802508d9 0x153414582a11116 0x840f34025855a) (w 0x840f942a18822 0xa8415dc37d056f 0x23dc0bc85e7120e 0x182c4cc80c882f3)) (q (w 0x5e41db82b68543 0x34c0a1417980be 0x182c3fc81090fea 0x1fc440180a70542) (w 0x10441cc85690042 0x176401b80190576 0x9414481790bae 0xab447b83790b0e)))))))) (q (q (q (q (q (q (w 0x12b43058998804b 0xde400c8037004a 0x9614585870732 0x9401bc6090b25) (w 0x9640980190732 0xe642b080371025 0xda012c0250032 0xde2b080190732)) (q (w 0x17c010844103e6 0x7740a987f082f3 0x22c11187ef0812 0x111c0bc87eb032e) (w 0x6440780250ad2 0xf2c108844100be 0x9da045c3e10fea 0xa7c20284110902))) (q (q (w 0xdc0cf87eb04e2 0x6440780250baa 0xfac108844100be 0x5e61f087f50796) (w 0x17c0bc808b03d1 0x1014117408b8882 0x34c42587c707fa 0x25043c98701104a)) (q (w 0xdc17087eb0176 0x22c3fc81f303da 0x17c0128569088e 0xf843fa82110882) (w 0xde0108019101e 0x294440180250069 0x71c120408b806e 0x15c0d6825903de)))) (q (q (q (w 0xc6c4134179825a 0x6dc07e82a50126 0xb8c46a84f1034a 0x137c3a7861704f2) (w 0x5e43f382870a4e 0x154402f80250fe2 0x841cc837b0ac2 0x1b9c3e087111076)) (q (w 0x18cc3e387870f9a 0xdc52888030c42 0x15a42238019101e 0x65c04a86728127) (w 0xa940e9830b0fb6 0x94408c815301fa 0x185c13c82e30172 0x179c26f806703ce))) (q (q (w 0x1f9c2a682870182 0xdec2b0805f004a 0x1f0441d80210732 0x188431987cd0e46) (w 0x203c01b8a511006 0xef42b484470032 0x79c18040958126 0x7cc0f58281047e)) (q (w 0x25409682a90bce 0x1fbc3108093077a 0xdec2b0805f088e 0x8452888030732) (w 0x24e00c880f006e 0x20c13d860b0669 0xdf40ef826d000e 0x7cc0f58281047e))))) (q (q (q (q (w 0x289c1de82a90bce 0x7cc0f380c10fce 0x294440180250ad2 0x84049808b0fd6) (w 0xe6401b837b0ac2 0x14b2003c3bd00be 0x42408388850052 0x3244eb84970dc2)) (q (w 0xc740cb8409053a 0x203c22387f51332 0xdf4053860b0ff2 0x1c3f881f30772) (w 0x8404587eb0126 0x29442b085631006 0x6402f803706f6 0x1e01283990ad2))) (q (q (w 0x7ca012c0a707b5 0x1e1c5354037814e 0x12540664083904a 0x9cc01b83428117) (w 0x2560c781ea8127 0x202c40185310fe1 0x3f60c88566819b 0x7ca08cc0a703d9)) (q (w 0x79c1fd412d831e 0x63c114417987b2 0x88e1b2829883bf 0x164403481dd15a9) (w 0x10040f383930782 0x12b400c888b081a 0x884068820f0c6e 0x8fe157891e845f)))) (q (q (q (w 0x6120a9c1e702a5 0x97c3ea418583ba 0x1c743e380b312c6 0x9b60e180688167) (w 0x1dc4054277849e 0x200c01a87e7050f 0x4ec11d860c8513 0xc5405881f50b96)) (q (w 0x16438d86e10f4e 0x202c20e85330146 0x4ee12c81ad0b02 0x1fe203dc40900f5) (w 0xc2c306807b006e 0x3ac4b38049031e 0x1bdc112823500be 0x1e3441d875d0e46))) (q (q (w 0xc7404784f90f06 0x16043f8808d00ae 0x1f9c09d8259035a 0x96a02bc80301d6) (w 0x1c1bd819112ce 0xef420082110426 0x6b42c084ad1116 0x3ac09d805f04b2)) (q (w 0x17c02b817280bf 0x200c14487eb0fce 0x17e110880e80af 0x29c2e685950445) (w 0x17c200840d073e 0x28202fc533139e 0x87c3f8407b8e06 0x1ee405807b0f1a)))))) (q (q (q (q (w 0x71c405857900bd 0x1a3c417873703de 0x8bc3f780c50dfe 0x1ec445880f01a2) (w 0x200c0d68995095a 0x14cc405405f84b2 0x21843fa407b9006 0x200c01a807b00be)) (q (w 0x15e3f38057132a 0x5ca02fc0090fb5 0x17c3f5808d832e 0x15e47b805700bf) (w 0xdc206830f03d9 0x54a047c0d1014e 0x64401b40c580ce 0xc741138a1c8277))) (q (q (w 0xd414341538b02 0xe434341978fd6 0x3740e582551366 0x44405857904e2) (w 0x23b437a86f91076 0x7bc380884b0176 0x1bfc347825900fe 0x1ec3fc81b101de)) (q (w 0x15c3f58803006a 0x3be0d880ee8073 0x200a01cc0390fe9 0xd641854197832e) (w 0x1144206815d0396 0x15dc2fc83e3088e 0xc7449d803309ea 0x212c05d83d9014e)))) (q (q (q (w 0x277c412871d0e02 0x994532882f0362 0x84e07786ff0d1e 0xe341f9824106f5) (w 0x84c3f9808f155a 0x29940e3882f07b2 0x3bc37f868f04ca 0x79423342138fd6)) (q (w 0x1fc4047848b006e 0xd41ec8213101a 0x3bc37f882f0362 0x36418142138fd6) (w 0xb84127806901ca 0x6c41ec803703da 0x99405381351006 0xd403d82131016))) (q (q (w 0x65c02b88030fd6 0x2b9a01cc7f50072 0x34440787eb00ee 0xe640186830072) (w 0x7bc081834d0761 0x1b843d386f70f0e 0x5a40af87cd0f8e 0x19940be80f70716)) (w 0x9640d684630a66 0x10240a940778b02 0x7b8796 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53175123734153644149342547706613383204),(1,974901),(2,564556274589981885982011711624),(3,132507057758304),(4,434201),(6,37783101313537369706889244),(7,38690238328050166048137252),(8,696345),(9,564555367452737661563838996509),(10,1711438235534270541),(12,16980516960),(13,7221300421399992395799762066382884),(14,8892159402078049992806),(15,31435797993676145474871301),(16,127),(17,564564738398979342783054921814),(18,968391031161602144),(19,7708107969703015773079344343490576),(21,316950433158339379591069114388),(22,15532708003099890565179),(23,14056806322874442104856),(24,4612194971918283481117),(25,89464348029153588610932753),(26,1085423041976401973),(27,1153052360919990368),(28,564564737624157536094192926761),(29,64986551989824697419333728),(30,7969808684294551576709),(31,1042411104720433156380750004311),(33,72846340893919642593206417),(34,5192923329041046857309745306738814),(36,132497997037631),(38,38085074460002242498494494),(40,111230473590450125055836264),(42,68726255517749),(43,1026913082473709596),(44,38690238382116451723444265),(45,33852911664062715025145872),(46,8080646800015084429365),(47,152),(48,222654191878160),(49,103366643687583),(54,77380144830940816575168608),(55,309519164263397677857625047044),(56,175930450837551),(57,99135754527523827993550865),(58,463926292661051433),(59,309519165702423877185526112285),(60,576522881488896053),(61,37782769240638639034769481),(62,479138842422789521373637206837029404786720),(63,732891939054749636707565772808),(64,8892375587506024210534),(65,127243427479589532243238948),(66,4722929492200654241833),(68,25577404960716179935447547257280799585157844697092),(69,8449577170191120539750),(70,1482904),(71,76472675630913454783578208),(73,77380034150460426097049696),(74,1153054008509710438),(75,564565342824666862889179193424),(76,7969822190145161552008),(80,20670357557),(81,15385161086952526356521),(83,122609975935072),(85,13134969048988400803941),(86,316950433490457345657250922546),(87,13134644785966536532009),(88,10920981453923043057702),(89,15495841551394313535517),(90,141303418437728),(92,1396180759630774310),(95,14648101949943616806962),(96,77380144857950869198807198),(97,84122639949852),(98,77380144691290741729640544),(99,84122639835164),(100,99516071190556),(101,139103926198300),(102,131956697792617),(103,85837312243812533516058644),(104,141304223744096),(106,1324114368425951271),(107,316950433490380778415399182372),(110,1396163716999168031),(111,6288235307460345273697799982219282),(115,4103511359879034376757658048343591570592989208),(116,534854781291796676850608128145),(118,37783101264017565216579620),(119,93091014735466093990977565),(120,2535568626033715974157837093077012),(121,468430989652525097),(122,9445818464104860688529),(123,1711438235534499932),(124,77380144857965164930744496),(125,4612194980717128228937),(126,1085497268340342910),(127,122610110759111),(128,9445818463005349060753),(133,65289927187888124550340744),(134,1062975419631083653),(139,1085493418036633764),(140,1153039714858549344),(141,122610244370528),(142,102814740275228),(143,120409073868828),(144,120409141239955),(145,725166411089715229),(147,130854635421791),(148,940931148534653135232004505629),(150,1153054010657194086),(151,9445818462457472614502),(152,6936696432327499284508),(153,8117414157133414563868),(155,9445818464106740031689),(156,38690238422650499650682921),(157,9445818462456532418656),(158,70124486732196820519288935),(159,1783634368238952533),(160,12913288357932669026327),(161,32644797613785568709779478),(162,65289927079805032363884680),(163,3568293477274254329882623098487740366676262936),(165,7969822189595405746312),(167,11585104749883086331933),(168,14362566807),(170,122609909063777),(173,67102393593621030745849884),(176,15385147564608570753065),(178,316950433158339382339982499913),(179,871548477895258300936769216537),(182,13577380161132323184681),(183,13577380161131719032873),(185,1482836),(186,88521357598748),(187,38690238400109409554808858),(188,7932991751842769649760),(189,88520954880028),(190,37783101282031963725963296),(191,59155027310614887743848137278914052177),(192,88520954880096),(193,14020966716626004516905),(194,1153054008308785278),(196,119307279974472),(197,141304224686206),(199,132507191197798),(200,132507192090750),(201,124825206662251983023669283),(202,8560118009301034098824),(204,842269348928454819),(206,14020102025498287939675),(207,132507191599230),(208,7221275663808243264826831928647721),(211,1387155418232823813),(213,15385161086951250919477),(215,131403384602726),(220,122609976205438),(224,122610245099646),(225,105015911112830),(226,11806425167261876953117),(231,1042378157802076468892043608100),(235,279803768465820320134859194397),(236,92919941062758),(237,96218610196582),(238,105015911243902),(239,1085489568738689126),(240,95668720124007),(242,131407411134566),(243,122606217838688),(244,1153052361390276734),(245,140753461821566),(246,140752388079742),(248,316950432383517580598654181396),(249,140753462083710),(251,93391585816761683868418056),(252,51511966255614090670908775577913065522),(254,15385093521413042012213),(263,139100906020892),(264,121510732496924),(266,8892222449174096887910),(269,105015844126881),(270,14610258207774729420816),(271,13134590742770135670837),(276,130856783429758),(278,4722803361173309988884),(279,626466576066553827844569169948),(280,62129319616553),(281,132506789388390),(283,316950433490434823809950883876),(287,68727060521013),(289,2072660),(290,12544222869869724082244),(291,13423403111),(292,14362927207),(294,25691629228868609012572176),(299,1441222257086496815),(301,77380144857966262361047136),(302,977391633413906535),(305,30528955996465790372429853),(307,11806492730052581761041),(309,1015859),(310,860290344843083902),(313,130857454583910),(315,1076465326852538494),(317,72845750530552536670978144),(318,7261382443992048301885083051663394),(320,130857454321766),(321,8892384597999451160672),(322,1387155418232823827),(325,1245241),(331,102815008776220),(333,11476983911),(334,103916399665180),(339,11678236689),(340,132506789159014),(345,940931148645387661563501412384),(348,128108474212454),(352,128106594902118),(377,116554742833239),(378,1085496718383169638),(380,132506788896870),(399,1071982616738316390),(403,32039855012065095822385156),(405,99516675203221),(406,1071984266005733478),(408,1085496718383431782),(415,77380144857950867521085542),(424,596757223422276479373527990425),(425,72845197051658138817953945),(427,7221379655909810011544118534676500),(446,122610379333728),(455,72845713637049546985750581),(456,9445732883617581105248),(468,106390194929469984315351057),(472,4103511359879034376755541690397597659153285136),(478,132505178546272),(479,38689205292383033906102303),(481,122609573568608),(484,941364485729419361),(487,1950152654143750180),(491,122610110832736),(492,119311441272928),(499,70126146939164004134969480),(500,38690238368600704636330034),(502,2474746155116926106275314494128178),(503,96718788413088096477347896),(508,26295833830207998751014916),(513,9445732885817342951520),(518,9445732885817342558304),(519,9445732885816805687392),(523,141304157569121),(524,83569393999945),(525,9298154428528259072097),(526,16107184253),(527,3394597273062768812051),(528,169330495365149),(535,12544200349122673844244),(542,217711691915340),(548,77380144785897670455730272),(553,8892235975916099149920),(563,139103926198368),(568,1711438235534401628),(569,1396146674367512598),(571,60755311598650549368684640),(573,26575511582),(574,77379369995616730553131104),(576,95668317397088),(579,14020102025498287939613),(580,60755311598650549368701024),(581,13134545706773861965860),(583,540415588130492795669312248312710910066704),(585,51513223841771471174822294847513362450),(588,215510788980769),(590,38690238400128650806951965),(593,77380144848955214816215136),(598,88520954478620),(604,14020088508102336061525),(671,2804112281281264459785),(695,1711438235534450789),(711,139104396091610),(738,108203214796077944535818278),(744,13577312605487772540969),(785,250090487439994155861417541637),(797,169331569106985),(813,4612172460519364100125),(829,250091696476507745731731668997),(830,216056316706820),(831,27202085455049552476389380),(832,218255339962372),(833,12080062505),(835,217706389553168),(836,224852409729028),(837,224853215133712),(838,93394242494713510052266004),(839,3481897),(840,3449173),(842,3547417),(843,12080971833),(850,215507366297616),(851,15385134061506068627506),(852,220455168622608),(857,97318457319579),(858,12618036868861838139465),(872,3514653),(873,3547421),(874,29015916919841163728584720),(877,3252519),(881,3449129),(888,3416365),(890,3481901),(891,3547437),(897,3547445),(902,871548477452536443167740338208),(904,3383611),(913,3547457),(916,3252549),(923,3481969),(935,13134568225872584187940),(937,1441222253663723537),(942,3383639),(945,1396149973103845414),(947,1396149973103845398),(948,102762421305909871135793181),(952,218256615301124),(956,3514721),(962,3416421),(963,3449189),(967,3383655),(978,106390194929471083759968285),(983,316950433490457340159290130482),(989,1441222253663944745),(990,103367511432038939215175750),(993,29319661241960341157855261),(1021,29015916919841163728584717),(1033,1474617),(1034,1441222257086545976),(1037,99517145063570),(1038,3416373),(1041,1711438235534458939),(1042,3449141),(1043,3911115109376611991556),(1045,3416405),(1046,169328549208084),(1047,3481957),(1050,1697253593662491852804),(1052,316944084194618862312706277384),(1053,3383607),(1056,3416445),(1061,3514709),(1064,11363649243757330972713),(1066,1711498158918287452),(1069,1387139475112869929),(1070,871548477895258300936769241117),(1072,1745020),(1077,11806492702015035252761),(1085,38690238400125902027882528),(1086,316950433490308698279225212957),(1088,61147084234342491280401618561539637278),(1089,119310501748822),(1090,101716973527080),(1091,37782769240625442277589004),(1093,119310501748832),(1094,101716168220724),(1101,2596457948433448315573356393431088),(1102,38690238463185092367122444),(1110,208915800236139),(1113,102815746965567),(1115,29017208250474767954706456),(1116,1441184319908741152),(1118,38687692501721560006262804),(1119,13134568225872584286281),(1125,1482876),(1130,172631513325594),(1131,2072628),(1134,70124745022643749386526856),(1135,126035239624308495823052820),(1136,4722929483404561219616),(1137,8818588603513530818696),(1139,109958210052137),(1145,103367511432038939215175702),(1147,1376313),(1149,128107467563177),(1150,31131537131188361877389316),(1151,6287802019076534844872670589353988),(1153,316950433490434828759296966704),(1155,132503030800542),(1163,89464311135656095007449124),(1166,4722929492200654307376),(1168,11437445230550160130089),(1176,102762421346446116274118676),(1177,1441214009675546641),(1188,316950433158370914134779363376),(1194,169328549208100),(1198,3800475185030400983044),(1199,1441222253663920169),(1203,32644797613768523796258852),(1211,227807566732857310913233305620),(1218,103367511405016791560798230),(1221,20669964329),(1223,995415928669397190),(1225,999917878961709203),(1226,1015860),(1228,9298154428528259072029),(1243,93394242494713510253731860),(1257,1744948),(1263,13134590746069945851940),(1272,4722929482856751865924),(1283,3726688208735562776580),(1286,106390194929469984315006999),(1317,1441222256012754975),(1319,11400637341584805478450),(1320,132507057823962),(1324,534854781291756143354450206856),(1330,732894659137843769623208861734),(1335,2596457948433374528594861323845661),(1336,11806492721256488837137),(1341,1711438235534368859),(1357,881506399096678750455733854244),(1362,105015105847459),(1367,13134644792563942072356),(1369,106692057435979169445617686),(1377,111225898279995991998603281),(1385,14020102025497818177613),(1390,9445818464106941358256),(1395,141295700803680),(1408,20669964324),(1409,62129320009781),(1429,747653619948109896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2486810 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xbd412d83970b25 0x7340c782a904f6 0x1ec3f8888b01b3 0x7bc0fa81c70052) (w 0x118c31481610dc2 0x200a072c803035a 0x245c02440138026 0x3c444381250616)) (q (w 0x160412c81ad063a 0x1b8438d80771016 0x1fc2024c46302c2 0x71c014804901b2) (w 0x1fe40f781f507b2 0x4c0b080e50dc2 0x6b412c80771016 0x15c23186291006))) (q (q (w 0x11f2009c0390fea 0x794240806908ce 0xe2024c88b035e 0x203a009c0131196) (w 0x34405a880b00ee 0x200c3fa80570026 0x1fd400887db056a 0x2140d082248027)) (q (w 0x1f343e386f70f0e 0x8e403081290dda 0x99c18a80b102be 0x164051871b0dc2) (w 0x9942ba8665035a 0xd440540398a66 0x200c30580390fd6 0x218415a801300ae)))) (q (q (q (w 0x1222009c7e70026 0x93c10d830102ae 0xd6053803703da 0x29c01b827703d9) (w 0x15602a880e8073 0x5e202bc1810891 0x47440d4061848e 0x1de14e828f0266)) (q (w 0x2b404881b7140d 0x18841718177046e 0x117c03b87ef04f2 0x1ec01589f1088e) (w 0x1fc4066831d0812 0x160425680c908ee 0xf2c33285bf1006 0x2964244402b8c32))) (q (q (w 0xb02042c0471116 0xdbc1b485230156 0xc4414983f5066e 0x2140ae83c310f6) (w 0x222c30c848303ce 0x5fc4a440ab808e 0x148c47d84df0b8a 0x7ec10281c703b2)) (q (w 0x3a440d806704de 0x11dc04c80850656 0x1fe430c85bf0b02 0x8a2042c0471116) (w 0x1cdc02880d98b2a 0x199440184710f92 0x148c471822881cb 0x120418882e101ca))))) (q (q (q (q (w 0x11c055808502ba 0x1d743c787230f0e 0x1f043e687c70fe2 0xac231847102ca) (w 0x1fac44687f90796 0x4c130866500aa 0x9ca015c8030b02 0x34c0a1818f05f2)) (q (w 0x63c19f40858212 0x137c19c83ec8157 0x1fbc13c86210156 0xf5c1be890700ee) (w 0x39630c848303ce 0x3a603d85270259 0x103c1cf80970259 0x21407280e9088e))) (q (q (w 0x11dc3f883430812 0x200c2c084ad0192 0x3e2042c7f90796 0x46c0c78331120e) (w 0xd0c291852703ce 0x1fe41a4807b01d2 0x304124818e80f7 0x1fc41de80c508a6)) (q (w 0x2234042846300f6 0x202c57380550fd6 0x203c00988030056 0x240c2f9889a8057) (w 0xec552800a80f7 0x12b4064803b807a 0xea01ec81b07b2 0xc441ab815d013e)))) (q (q (q (w 0x1f1c39186910f0e 0xf423180f70f9a 0x1994130881b07b2 0x36403d403b85c2) (w 0x98433285310076 0xf6418e85811326 0x184180403b814e 0x7b401c819f031e)) (q (w 0x202c5738057006e 0xf6405383490076 0x12b406484768077 0x1d4c0af83b0807b) (w 0xcdc170850f0622 0xc842ca817f0452 0x1e1c39b84f100a2 0x1f1c3e4878f0e46))) (q (q (w 0x3dc4a487c10f9a 0x160413086650a4a 0x146231880309be 0x2b9c02b80390069) (w 0x185c01e80511016 0xec3f88023008e 0x203c02a87eb111a 0x29c00983eb1006)) (q (w 0x1f6c3fa802b07b2 0x1fea009c7f50022 0x8bc3f788b90412 0x284412871d0fb6) (w 0x79c024402b9006 0xd606881ed03d6 0x8d40c680db1069 0xd417082a3054a)))))) (q (q (q (q (q (w 0x1fc40158053009e 0x374112822b043e 0x1bfc41d86f5105e 0x2c0c05082710df2) (w 0x443ed81b5055e 0x186413088030af2 0x202c31487f9132a 0xae00987f50032)) (q (w 0x119c0f28b0311ad 0xac1ec8037011e 0x6440580d11006 0x4c3fa80110fb6) (w 0x200c02a89d28027 0x4e00986030026 0x1c743e38a71004d 0x66333863b104a))) (q (q (w 0x200c009880f0fce 0x8aa013c7eb0d2e 0x7d437b82390a7e 0x1f340b183a50162) (w 0x5f424e81390dc2 0x115c051805908e2 0x19a40d685790a66 0x1f9c3fa880f04ca)) (q (w 0xc32015c8030026 0x63c39181eb05c2 0x160423889670f9a 0x115c3338259035a) (w 0x1f9c407880b0fea 0x23dc40180130056 0xd614e82d28057 0x89417082070fde)))) (q (q (q (w 0x1f3439186f7061a 0x1604238891d093a 0x203c22b8259035a 0x1f9c40187f50026) (w 0x23dc01580270cae 0x1a0c00c87ea804f 0xc9a00cc0131006 0x8ac05784f7002e)) (q (w 0xfbc38d86f10f0a 0x18bc0ce8ad30be6 0x6b412c8667115a 0x81c01a40178b02) (w 0x1bdc3dd822505c2 0xf4c00b87cd0e46 0x199c2c0849d035a 0x24743f7401784b2))) (q (q (w 0x199c12c8581002e 0x9c15a80131006 0x5e3f3880f0032 0x87200cc18b1015) (w 0x17441aa870d0476 0x9d43b888270066 0x277c00d8a650aee 0x1cdc3bc8a9b10a2)) (q (w 0x20743c286e30106 0x1c7c39080a5016e 0x22f441c871b0e3a 0x19a42998265038a) (w 0x1b8200dc1b102d6 0x8f429f807f03fa 0x5b41158163074a 0x1bcc4af831502de))))) (q (q (q (q (w 0x15e4041871d0f52 0x6b412c86690a66 0x107c33d867c804f 0x7240e58499096a) (w 0x257c3b1830b096e 0x20ec38e81eb05c2 0x1d437c8825031e 0x964314826b10b6)) (q (w 0x9c00c87f51016 0x200c00986830fd6 0x9e00b8603002e 0x1d40f5818f1015) (w 0x195c334830b05c2 0x2ec412822d0e3a 0xae0b5825901de 0x245c18582e10129))) (q (q (w 0x1bfc412868f0e3a 0x6c00c880b0142 0x6b412c87eb0056 0x4c0b586831006) (w 0x5c3028017004e 0x199c24340178fce 0x9e21281448037 0xae0bd817500d1)) (q (w 0xce506848d11e5 0xd606380c30015 0x15e4157800d101d 0xde3f58803036a) (w 0x4743e683cf05ad 0x9fc4ca800b0972 0x4c201cc28f0336 0x2274088815d0096)))) (q (q (q (w 0x115c310817711c2 0x1fbc1718279101e 0x66c0df81bb0072 0x15e40098669051e) (w 0x32440187f504c2 0xdc00b81e3110a 0x1b6c26f81d48073 0x1a1c30c803f0556)) (q (w 0x824105818901a6 0x11c166810f020a 0x1c440ae817102c6 0x1f1c47087f11076) (w 0x115c07d86210f82 0xb8c13c880f1046 0x32401c829d0fde 0x19a400b81e3110a))) (q (q (w 0xdc13085790026 0x443ed88030fea 0xde01b860b0fea 0x116c225856f07dd) (w 0x20941f4871d0f8e 0x1fac40980a104e2 0x106c03b40398cce 0x85c034837702f6)) (q (w 0xb5416b81c303ba 0x206c0dd8121023a 0x78c44280c9051e 0x80c0e382aa8077) (w 0x3843fc89070c32 0x11c2a680d301c6 0x35c08887f1013a 0xb8c13c862102ee))))))) (q (q (q (q (q (q (w 0x66c40d803b0fde 0x22142c0880b051e 0x20ec0f180390192 0x199c22b84710f82) (w 0x58c470403b901e 0x2440db82190cfe 0xc7449880d713e2 0x5dc3e386910826)) (q (w 0xb8c166820b0b02 0x1f0438882790c42 0xf6333845708e2 0x186426f80d50555) (w 0x62401f80d30db6 0x58c08781050d0e 0xb8c442815d02e2 0x1f201fc7ef04f2))) (q (q (w 0x12617982450642 0x1243fc81890215 0x238412882051036 0x1fc4023854d007e) (w 0xb34104820d007a 0x1fbc17182790c42 0x1a443bc803b053a 0x1f1c3e5883b0e22)) (q (w 0x1fd422b84710f82 0x32444286671016 0x182c40781e30072 0x5c01b880f0072) (w 0xe404688030026 0xde0098803101e 0x83c112820705a5 0xb8c37f87ef0dea)))) (q (q (q (w 0xdc03c80a105c2 0x200c2bc87eb036a 0x202c13080130cd2 0x3fc02081068077) (w 0x2b7410a83c9010e 0x241c06981c70156 0xd40ac87670ec6 0x25419681f305c2)) (q (w 0x1fc424582f9031e 0x1ef419b8080807b 0x120c0ac806905e6 0xe3c0f980f50ff2) (w 0x1fd4001818f012a 0xb840f5403f8a9a 0xb5408f858e8083 0x1040c880cb0c6e))) (q (q (w 0xb8417187ef041e 0xbcc3de40418316 0x13cc0e085050ff2 0x241c2f085690b1e) (w 0x7ac0f9848302b2 0xc2a024c4df0316 0x1a0433e847b0932 0xf2c06e80db0c46)) (q (w 0x209438e827105e6 0x28437c883b0ece 0x404034404b855e 0x62c0e081b90b1e) (w 0x1240cf83fd00a3 0x74402587f90312 0xd242a6803f03a6 0x6d400187f5007a))))) (q (q (q (q (w 0x1bfc417875d0316 0x1043b380d30ec6 0xabc05086f91076 0x5c009803b0c06) (w 0x1f6c40187eb006e 0xdc30287eb0012 0x61402881ec806f 0x23f201dc54d008a)) (q (w 0x2e4089811504a6 0x13c01d87ef1172 0x1fe4067812b00a6 0x20ec368871d0fe2) (w 0x1c0441282630f86 0x9c440580190df2 0x5ac1578b031602 0x2ec22c81b50006))) (q (q (w 0x9840eb40198fd6 0x1fc43fc838f1016 0xabc13882630f86 0x6612187eb0032) (w 0xdc00c8039101d 0x1f6c4018013002e 0x272004c7eb0012 0xa3440d80050292)) (q (w 0x15341018201120e 0x6600b82c3008e 0x23fa01cc8dd0279 0x2acc25d403b81ba) (w 0x120c202888301a6 0x7a404c8105073e 0x19c0cf81230182 0x4f4146881b00ca)))) (q (q (q (w 0x11c30b82c306a6 0x206a01ec4590a9a 0xb0c00c820101c2 0x6600b854d008e) (w 0xfe1b8825d06d5 0x1060ab814d0209 0x1fba022c6050011 0xa6c47083111166)) (q (w 0x444100825103b2 0xcac06781bb032a 0x199c161816b013e 0x11ea024c80f08ba) (w 0x97c1058115091e 0xb3446a814f04a6 0x1884470827905c6 0xb0c01c803c8097))) (q (q (w 0xf6405854d008e 0xb640a886b30209 0x1040a5829b084a 0xf413489070032) (w 0x153439180490586 0x12c3f780471016 0x1f0438887cd0da6 0x199c22e85810036)) (q (w 0x5c022880f1006 0x2401b801302d6 0x7407a826c8033 0x1200ec18f012a) (w 0x61409e890700c6 0x7400c828f1036 0x153439180490586 0x12c3f780471016)))))) (q (q (q (q (q (w 0x1f0438887cd0da6 0x199c22e85810036 0x5c022880f1006 0x2401b801302d6) (w 0x48c04d8104800b 0xa6c032806705b2 0x80c09e80391036 0x153402382c306a6)) (q (w 0xc5c12240199016 0x17740a5803f1106 0x11c1618019120e 0x16a00cc80b0a9a) (w 0xb84188875304a6 0xcc3b484830452 0xbcc1e587a50cb6 0x640c780230c32))) (q (q (w 0x12402587ef000a 0xd24004816b07a6 0x199c405854d008e 0x1f043ae871108ba) (w 0x1a443e686d30e46 0x6c3e587790f8e 0x5c4078581006e 0x5cc0098803008a)) (q (w 0x187c05640058012 0x13c444081a504fa 0x15e426f8525155e 0x7b424187a48033) (w 0xa5417680190046 0x1de418882e10522 0x1e3c39187870e6e 0x1f343e387c90f96)))) (q (q (q (w 0x105c00d849d0f82 0x5ac00b83d3101e 0x16fc0228009006e 0x4c33488030af2) (w 0x240b9800504c2 0xd42002c009011a 0x66c11481c303ba 0xbe40c787ef0906)) (q (w 0x22fc025885d039e 0x199c0b58413063a 0x1b4c3e0871108ba 0x1de43e387870f9a) (w 0x5cc2c0801b0f96 0x203c3f8880b0586 0x13c400f80888033 0x77c26f85270e9e))) (q (q (w 0xea403882e10906 0xa2c435865b02ce 0x1de400c87db0832 0x1f2c39186950f0e) (w 0x6c22e87cd0f8e 0x1fc440786670b02 0x29ba00cc16b1016 0x3343f8880f074e)) (q (w 0x15e433482610b7e 0x200c02280050032 0x2401b8013002e 0x36c1fc40058042) (w 0x4e27680048013 0x1200bc6070009 0x182400240198c02 0x762a480048037))))) (q (q (q (q (w 0xca200fc4fd0009 0xccc00240238026 0xde27d80048067 0x2caa01cc1bd0009) (w 0x4dc00240138026 0x1060868004807b 0x12022c2330009 0xc7c00240498572)) (q (w 0x13e09780048097 0x12028c4a30009 0xf9c002405394a2 0x15e036800480ab) (w 0x1202cc1170009 0x79c11440058116 0x74405405b80d2 0x12e0ed804a803b))) (q (q (w 0x12a030c57d0971 0x1ca4011404b835e 0x63c02282808047 0x1ef4170812680c7) (w 0x9cc0e383370ec6 0x196001818f00c6 0x292c07689330499 0x199c22b81f100e2)) (q (w 0x19c032880a80cf 0x1c1c38d8049080e 0x204c33381ab0ebe 0x12600b87f50fd6) (w 0x71c3f3802f0305 0x1243fc8013000a 0x841a481ab0e36 0x443ed880f0cce)))) (q (q (q (w 0x204c3f580170fea 0x1aec2498272800b 0x1aa40c7804500c6 0x1c403383a91016) (w 0x1c6c38387771496 0x1fc4209841f0356 0x204c0018271000a 0x4401084570fd6)) (q (w 0x203c33380170fea 0x16a002c0190036 0x2d404940138b2a 0x13c141402f831e) (w 0x2d401783bd007a 0x1032017c18f008a 0xc201ec11b0422 0x2b0a022c7eb1026))) (q (q (w 0x1b54025806b0026 0xc5417082ed0fce 0x6cc03781a900e2 0x6ac006871b0f4e) (w 0x1fac409857d04c2 0x84017841d1016 0x5c3fa8011101e 0x112008c01b000a)) (q (w 0x1fd440780110036 0x84017880b002e 0x2612002c019000a 0x1b8400040118282) (w 0x7dc4c540018e36 0x140d482b1039a 0x54011813e8027 0x4600887bc802b)))))))) (q (q (q (q (q (q (w 0x10341c8898f1331 0x8e01280a707b2 0x2ca012c0eb00bd 0x8c4002402f904a) (w 0x5e00b87f4808b 0x114c20180a70491 0x1405a83bd1116 0x1c028404980be)) (q (w 0x2d40628049120e 0x2ec00b400780be 0x12e23180168093 0x12027c52b0009) (w 0x73400240518672 0x18e123800480b7 0x12032c5030009 0x41c02f40678a22))) (q (q (w 0x1be1ee801680db 0x5a03ac0bd002d 0x11c02f40778152 0x1e62048016808f) (w 0x5a03dc413002d 0x101c00b407d88ae 0x206071805e80ff 0x12041c5010009)) (q (w 0xf2c00b408583a2 0x2262278016810f 0x12045c45f002d 0x1394002408d89ce) (w 0x24618c8016811f 0x5a049c88300bd 0x248400240958d1a 0x2664ae8004812f)))) (q (q (q (w 0x17a04dc87d002d 0x25dc00b40a183f2 0x2964db80168147 0x1b52054c99300bd) (w 0x1ad400b40ab804a 0x107c00b40af800a 0x2ce01288b68163 0x1205ac285002d)) (q (w 0x1205bc02501ce 0x9406f40bb81e6 0x17602e805e817b 0x12060c1f1002d) (w 0xa6c00240c38492 0x31e4738004818b 0x17a064c1e10009 0x108400b40cb9116))) (q (q (w 0x33e1ec805e819b 0x5a068c42f002d 0x10c02f40d5834e 0x9601281468087) (w 0x5a06bc1ab002d 0xc400b40bf817e 0x366256805e8063 0x17a06dc245002d)) (q (w 0xec00240df82f2 0x17c01f80048077 0x9e013805e800b 0x17a01fc061002d) (w 0xac02f4035806a 0x5600a80168057 0x17a008c011002d 0x21405e40178046))))) (q (q (q (q (w 0x1aa435286bb0cfa 0x1ddc52580710752 0xc06b871b0e0e 0x30403a80b104e2) (w 0x199c03e881300f6 0x31407e40238fd6 0x241c029837b03fe 0x11c05481b90382)) (q (w 0x8402c83eb0126 0x176c2ea81f280b3 0xcc02980050382 0x1601080470082) (w 0xfac011c0230fe1 0x1fbc091811c8067 0x66c01b800f0086 0x164036809d0372))) (q (q (w 0x1400580810152 0x1fac01980470126 0xfac03e86671026 0xac05040058042) (w 0x2e01c805503fe 0x9a4483802b004d 0xfac04980470016 0x2c01780cc8017)) (q (w 0x204c00180d70e0e 0x1433387eb04e2 0xfac00e880b0046 0x18742c283ee800b) (w 0x1f1c53d86310c6a 0x237c416871b104a 0x1f433388130fd6 0x8a40aa82d88017)))) (q (q (q (w 0x2e40cf824b0fde 0x840e380c50192 0x1be41038192801f 0x2340d1808505b2) (w 0x1a1c33e8297017e 0xb8c0b884990fde 0x241c186831505c2 0xc00781ff04a2)) (q (w 0x1fac525804704e2 0x5406d400f9026 0x1c04412884b0f8e 0x1c4007819b12aa) (w 0xd2406b871b0e0e 0x1d403e86671026 0x1fac00580770092 0x18742d3400f8ff2))) (q (q (w 0x2143d187af00ce 0xea4004868b011a 0x1d7c3bb807107e2 0xefc06b871b0f22) (w 0x204c00187f100a2 0x1d403e866704e2 0x1fc04387eb0016 0x11ec18a40098042)) (q (w 0x1a0452580710932 0x35c0c3871b0cfa 0x143fc8009001e 0x2c04f807500ee) (w 0x199c40987eb003a 0x96400040059016 0x199c3f580d70352 0x204c00287e700b6)))))) (q (q (q (q (q (w 0x2fc3434001901e 0x24cc52582570e06 0x35c01f871b0f9a 0x199c3f582711026) (w 0xdea000c001101e 0x29c09d803d0722 0x3644058ae7019e 0x15cc05640058042)) (q (w 0x1fac001808f0c3a 0x22c04480248013 0xa9c01d400b8042 0x8417081c303ba) (w 0xc32007c02103da 0x1fba00ac03b04be 0x1d400a82e3001e 0x120c004800b0182))) (q (q (w 0x1fe40438079015e 0x1fc45738271000a 0x1d7c383880b000e 0x1fac06b871b00e2) (w 0x5a004c0211026 0x1e415987f902ba 0x29430f80910f8e 0x12c04d8095104a)) (q (w 0x1c6c0048049019a 0x1fac138881301ae 0x1fc40318ae7101e 0x26010880b000e) (w 0x1a9c05a80d50131 0x9c44098003103a 0x293c05f400b8fd6 0x44026876d011e)))) (q (q (q (w 0x1c1c3af80dd015e 0x22c044862b0016 0x1fac13888130006 0x840288079010e) (w 0x7c21e88548017 0x1bc0cd83170122 0x20ac4208b01017e 0x1fac1388813103a)) (q (w 0xb438a82ce802b 0x1cc00880830876 0x97c34488b90ee6 0xb8c05c803b010a) (w 0x120c00787ef0c42 0x1c1c3af8735015e 0x2c403a80150e36 0x1e4028800b0146))) (q (q (w 0xc00287f9010e 0x2b9c3f582711026 0x202c00387f1003a 0x241c02b40038042) (w 0x4ec06f805d06f6 0x212c06887f9019e 0x124066804b0e02 0x18c3f880090006)) (q (w 0x203c3f5801d000e 0x84405800115ce 0xdbc08c80c28007 0x25c1de80cb05c2) (w 0x20ec29180c70052 0x96437c80bb0026 0x202c00187e710b6 0x1fac138881315ce))))) (q (q (w 0x56a001c0210002 0xd40cc806903ce 0x11c06580d300da 0x13c03287f108e6) (w 0x2ac05b85cf00d6 0xc5417082ed0166 0x1e9c0cd8257102a 0x1f9c006871b0e0e)) (q (w 0x114130857d01ae 0x199406c823f0fde 0x203c00080030062 0x6401088130fd6) (w 0x36 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h3 h22 h30 h32 h33 h58 h60 h91 h122 h124
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4151,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1020,(R Z2221 u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u71 Z365 71),(R Z1309 u30 30),Z2380,Z3322⟩,⟨Z572,(R (R Z1600 u91 91) u96 96),Z2598,Z3569⟩,⟨Z802,(R u37 Z1907 37),(R u22 Z2771 22),Z3774⟩⟩,⟨⟨(R u65 Z63 65),(R u22 Z1092 22),Z2254,(R u57 Z3112 57)⟩,⟨Z443,(R u27 Z1362 27),Z2414,Z3372⟩,⟨Z644,Z1729,(R (R Z2646 u113 113) u123 123),Z3618⟩,⟨Z868,Z2022,Z2817,Z3824⟩⟩,⟨⟨Z184,(R u71 Z1163 71),(R u101 Z2304 101),Z3235⟩,⟨Z462,(R u32 Z1411 32),Z2461,Z3434⟩,⟨(R u7 Z720 7),Z1799,Z2679,Z3666⟩,⟨Z905,Z2054,Z2862,Z3873⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u32 (R u22 Z1197 22) 32),Z2347,(R u32 Z3274 32)⟩,⟨Z520,Z1553,(R u57 Z2493 57),Z3509⟩,⟨(R u32 Z764 32),Z1845,(R u101 Z2729 101),Z3721⟩,⟨(R (R Z969 u67 67) u91 91),(R Z2141 u58 58),Z2907,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4159 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1025 22),Z2225,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u71 Z370 71),(R (R Z1313 u30 30) u58 58),Z2386,Z3327⟩,⟨Z595,(R u32 Z1616 32),Z2613,Z3575⟩,⟨(R u1 Z814 1),(R u37 Z1912 37),Z2781,Z3780⟩⟩,⟨⟨Z141,(R (R u22 Z1101 22) u30 30),Z2262,Z3158⟩,⟨Z450,(R u27 Z1366 27),Z2427,Z3386⟩,⟨(R Z677 u30 30),(R Z1735 u33 33),Z2651,Z3635⟩,⟨(R u22 Z875 22),Z2029,(R Z2831 u39 39),Z3828⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1171 71),Z2330,Z3247⟩,⟨Z478,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2466,Z3445⟩,⟨(R u71 Z733 71),Z1818,Z2686,Z3690⟩,⟨(R u27 Z919 27),(R Z2059 u103 103),Z2880,Z3877⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1215,Z2353,(R u32 Z3284 32)⟩,⟨(R (R Z545 u67 67) u91 91),(R u32 Z1557 32),(R u57 Z2506 57),Z3519⟩,⟨(R u32 Z772 32),Z1866,Z2753,Z3746⟩,⟨Z983,(R Z2165 u105 105),Z2911,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4166 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1049 u5 5),Z2232,(R u57 Z3011 57)⟩,⟨(R u1 Z392 1),(R u27 Z1342 27),Z2394,Z3337⟩,⟨Z599,(R u32 (R Z1630 u30 30) 32),Z2620,Z3589⟩,⟨(R u1 Z830 1),(R u101 Z1933 101),(R Z2802 u86 86),Z3786⟩⟩,⟨⟨Z159,(R u7 Z1137 7),(R Z2273 u124 124),(R (R Z3181 u30 30) u58 58)⟩,⟨Z454,(R u27 Z1396 27),Z2442,Z3401⟩,⟨Z699,Z1753,Z2659,Z3651⟩,⟨Z879,(R Z2033 u39 39),Z2837,Z3835⟩⟩,⟨⟨(R u22 Z263 22),Z1182,Z2336,(R (R Z3260 u123 123) u125 125)⟩,⟨Z484,Z1475,Z2477,Z3456⟩,⟨(R u71 Z742 71),Z1830,Z2700,Z3707⟩,⟨(R u27 Z932 27),(R Z2086 u33 33),Z2884,Z3881⟩⟩,⟨⟨(R u7 Z338 7),(R u57 (R u27 Z1239 27) 57),Z2365,Z3304⟩,⟨Z551,(R u32 Z1562 32),(R Z2562 u58 58),Z3528⟩,⟨(R u32 Z778 32),Z1870,(R u22 Z2760 22),Z3756⟩,⟨Z994,Z2194,(R u57 Z2922 57),(R (R Z4111 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u22 Z1077 22),Z2241,(R u57 (R u27 Z3015 27) 57)⟩,⟨(R u65 Z415 65),(R u27 Z1358 27),(R Z2407 u39 39),Z3351⟩,⟨(R Z625 u5 5),Z1723,(R (R Z2642 u113 113) u123 123),Z3614⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1939 101),Z2808,Z3801⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1146 7),(R u37 Z2285 37),Z3211⟩,⟨Z458,(R u27 Z1402 27),Z2456,Z3425⟩,⟨(R u7 Z710 7),Z1773,(R Z2668 u60 60),Z3658⟩,⟨Z884,Z2048,Z2847,Z3854⟩⟩,⟨⟨(R Z269 u5 5),(R u32 (R u22 Z1193 22) 32),Z2342,Z3266⟩,⟨(R u27 Z503 27),(R (R Z1499 u89 89) u125 125),Z2485,Z3477⟩,⟨(R u71 Z751 71),Z1839,(R u37 Z2712 37),Z3713⟩,⟨Z947,Z2124,Z2897,Z3942⟩⟩,⟨⟨(R u7 Z342 7),(R u57 (R u27 Z1248 27) 57),Z2370,Z3317⟩,⟨Z564,(R u27 Z1571 27),(R Z2567 u58 58),Z3563⟩,⟨Z791,(R u101 Z1901 101),(R u22 Z2766 22),Z3762⟩,⟨Z1004,(R (R Z2217 u105 105) u123 123),(R u57 Z2926 57),(R (R Z4144 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4155 u60 60) u124 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1021,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u71 Z366 71),(R (R Z1310 u30 30) u58 58),Z2382,Z3323⟩,⟨Z583,(R u32 Z1612 32),Z2601,Z3570⟩,⟨(R Z805 u96 96),(R u37 Z1908 37),(R u22 Z2772 22),Z3775⟩⟩,⟨⟨(R u65 Z65 65),(R (R u22 Z1097 22) u30 30),Z2256,(R u57 Z3116 57)⟩,⟨Z444,(R u27 Z1363 27),Z2418,Z3382⟩,⟨Z652,Z1730,Z2647,Z3619⟩,⟨(R u22 Z869 22),Z2023,Z2824,Z3825⟩⟩,⟨⟨Z185,(R u71 Z1165 71),(R u101 Z2317 101),Z3236⟩,⟨Z467,Z1434,Z2462,Z3437⟩,⟨(R u7 Z722 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2680,Z3670⟩,⟨Z906,Z2055,Z2865,Z3874⟩⟩,⟨⟨(R u71 Z320 71),(R u32 Z1199 32),Z2348,Z3278⟩,⟨Z523,(R u32 (R u27 Z1554 27) 32),(R u57 Z2497 57),Z3510⟩,⟨(R u32 Z768 32),Z1849,(R u101 Z2736 101),Z3722⟩,⟨Z970,(R Z2142 u58 58),Z2908,(R (R Z3977 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z4162 u60 60) u124 124),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u22 Z1028 22),Z2227,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z386,(R (R Z1314 u30 30) u58 58),Z2388,Z3328⟩,⟨Z596,(R u32 (R Z1627 u30 30) 32),Z2615,Z3577⟩,⟨(R u1 Z821 1),(R u37 Z1913 37),Z2790,Z3782⟩⟩,⟨⟨Z155,(R (R u22 Z1102 22) u30 30),Z2264,Z3161⟩,⟨Z451,(R u27 Z1367 27),(R Z2430 u103 103),Z3388⟩,⟨(R Z678 u30 30),Z1749,Z2653,Z3641⟩,⟨(R u22 Z876 22),Z2030,Z2833,Z3829⟩⟩,⟨⟨Z247,(R u71 Z1172 71),Z2332,Z3257⟩,⟨Z479,Z1447,Z2470,Z3446⟩,⟨(R u71 Z736 71),Z1819,Z2689,Z3691⟩,⟨(R u27 Z922 27),(R u57 Z2067 57),Z2881,Z3878⟩⟩,⟨⟨Z334,Z1227,Z2356,Z3292⟩,⟨Z546,(R u32 (R u27 Z1558 27) 32),(R Z2511 u33 33),Z3521⟩,⟨(R u32 Z774 32),Z1867,Z2754,Z3752⟩,⟨Z989,Z2170,(R u57 Z2919 57),(R (R Z4031 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1060,Z2234,(R u57 (R u27 Z3012 27) 57)⟩,⟨(R u1 Z398 1),(R u27 Z1347 27),Z2401,Z3338⟩,⟨Z602,(R u32 Z1631 32),Z2626,Z3591⟩,⟨Z833,(R u101 Z1934 101),(R Z2804 u86 86),Z3789⟩⟩,⟨⟨Z160,(R u7 Z1139 7),Z2276,(R (R Z3183 u30 30) u58 58)⟩,⟨Z455,(R u27 Z1397 27),Z2448,Z3412⟩,⟨Z701,Z1754,Z2660,Z3652⟩,⟨(R u22 Z881 22),(R Z2034 u39 39),Z2839,Z3837⟩⟩,⟨⟨(R u22 Z264 22),(R u32 (R u22 Z1184 22) 32),Z2339,(R Z3262 u123 123)⟩,⟨Z493,(R (R Z1495 u89 89) u125 125),Z2482,Z3458⟩,⟨(R u71 Z745 71),Z1831,(R u37 Z2703 37),Z3708⟩,⟨(R u27 Z935 27),Z2117,Z2885,Z3882⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1242 57),Z2366,(R (R Z3312 u96 96) u124 124)⟩,⟨Z554,(R u32 Z1563 32),(R Z2563 u58 58),Z3530⟩,⟨Z780,(R u37 Z1885 37),(R u22 Z2762 22),Z3757⟩,⟨Z995,Z2195,(R u57 Z2923 57),Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u22 Z1079 22),Z2250,(R u57 Z3106 57)⟩,⟨(R u65 Z424 65),(R u27 Z1359 27),(R Z2408 u39 39),Z3352⟩,⟨Z628,Z1724,(R Z2643 u113 113),Z3615⟩,⟨Z864,(R u101 Z1941 101),Z2811,Z3806⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1148 7),(R u37 Z2291 37),Z3232⟩,⟨Z459,(R u32 Z1405 32),Z2457,Z3427⟩,⟨(R u7 Z713 7),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2674,Z3661⟩,⟨Z892,Z2049,Z2850,Z3861⟩⟩,⟨⟨Z288,(R u22 Z1194 22),Z2343,Z3267⟩,⟨(R u27 Z509 27),Z1532,Z2486,Z3501⟩,⟨Z754,Z1842,(R u37 Z2716 37),Z3715⟩,⟨Z950,Z2130,Z2899,(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),(R u57 (R u27 Z1250 27) 57),Z2371,Z3318⟩,⟨Z567,(R u27 Z1572 27),(R u122 Z2587 122),Z3564⟩,⟨Z795,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2767,Z3763⟩,⟨Z1017,(R Z2218 u105 105),(R u57 Z2927 57),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,Z2223,(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u71 Z368 71),(R (R Z1311 u30 30) u58 58),Z2383,Z3324⟩,⟨Z593,(R u32 Z1613 32),Z2604,Z3572⟩,⟨(R Z808 u96 96),(R u37 Z1910 37),(R u22 Z2773 22),Z3776⟩⟩,⟨⟨(R u65 Z70 65),(R (R u22 Z1098 22) u30 30),Z2258,(R u57 Z3117 57)⟩,⟨Z446,(R u27 Z1364 27),Z2420,Z3384⟩,⟨Z663,Z1732,Z2648,Z3620⟩,⟨(R u22 Z871 22),Z2025,(R Z2829 u39 39),Z3826⟩⟩,⟨⟨Z186,(R u71 Z1167 71),(R (R Z2325 u105 105) u125 125),Z3237⟩,⟨Z469,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2463,Z3439⟩,⟨(R u7 Z723 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2683,Z3677⟩,⟨(R Z915 u86 86),Z2056,Z2869,Z3875⟩⟩,⟨⟨(R u71 Z321 71),(R u32 Z1200 32),Z2349,(R u32 Z3279 32)⟩,⟨Z526,(R u32 Z1555 32),(R u57 Z2499 57),Z3512⟩,⟨(R u32 Z770 32),Z1850,(R u101 Z2742 101),Z3724⟩,⟨Z973,(R Z2143 u58 58),Z2909,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4163,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u22 Z1032 22),Z2228,(R (R u122 Z2998 122) u124 124)⟩,⟨Z387,Z1331,Z2389,Z3333⟩,⟨Z597,(R u32 (R Z1628 u30 30) 32),Z2616,Z3578⟩,⟨(R u1 Z823 1),Z1931,Z2791,Z3783⟩⟩,⟨⟨Z156,Z1129,Z2267,(R Z3179 u58 58)⟩,⟨Z452,Z1394,Z2435,Z3390⟩,⟨Z679,Z1750,Z2654,Z3644⟩,⟨(R u22 Z877 22),Z2031,Z2834,Z3830⟩⟩,⟨⟨(R u22 Z259 22),(R u71 Z1174 71),Z2333,(R (R Z3258 u123 123) u125 125)⟩,⟨Z480,(R Z1469 u30 30),Z2472,Z3452⟩,⟨(R u71 Z739 71),Z1822,Z2692,Z3696⟩,⟨(R u27 Z926 27),(R u57 Z2070 57),Z2882,Z3879⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1229 u86 86) u96 96),Z2358,Z3293⟩,⟨Z547,(R u32 (R u27 Z1559 27) 32),Z2541,Z3524⟩,⟨(R u32 Z775 32),Z1868,Z2755,Z3753⟩,⟨Z991,Z2191,(R u57 Z2920 57),Z4057⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1067,Z2236,(R u57 Z3013 57)⟩,⟨(R u1 Z402 1),(R u27 Z1348 27),(R Z2404 u39 39),Z3339⟩,⟨Z605,(R u32 (R Z1632 u30 30) 32),Z2639,Z3593⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),Z2806,Z3792⟩⟩,⟨⟨Z161,(R u7 Z1141 7),(R u37 Z2278 37),(R (R Z3184 u30 30) u58 58)⟩,⟨Z456,(R u32 (R u27 Z1399 27) 32),Z2451,Z3413⟩,⟨Z704,(R Z1763 u97 97),Z2663,Z3653⟩,⟨(R u22 Z882 22),(R Z2035 u39 39),Z2841,Z3840⟩⟩,⟨⟨(R u22 Z266 22),(R u32 Z1187 32),Z2340,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u27 Z496 27),(R (R Z1496 u89 89) u125 125),Z2483,Z3469⟩,⟨(R u71 Z746 71),Z1833,(R u37 Z2706 37),Z3710⟩,⟨(R Z940 u3 3),Z2118,Z2888,Z3883⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1244 57),Z2368,(R (R Z3313 u96 96) u124 124)⟩,⟨Z557,(R u27 Z1564 27),(R Z2565 u58 58),Z3531⟩,⟨Z785,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2764,Z3758⟩,⟨Z996,Z2196,(R u57 Z2924 57),(R (R Z4137 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u22 Z1080 22),Z2251,(R u57 Z3110 57)⟩,⟨(R (R Z436 u89 89) u105 105),(R u27 Z1360 27),Z2409,Z3353⟩,⟨Z631,Z1726,(R (R Z2644 u113 113) u123 123),Z3616⟩,⟨(R u22 Z865 22),Z1957,Z2813,Z3820⟩⟩,⟨⟨Z181,(R u7 Z1149 7),(R u37 Z2294 37),Z3233⟩,⟨Z460,(R u32 Z1406 32),Z2458,Z3432⟩,⟨(R u7 Z714 7),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2676,Z3663⟩,⟨Z894,Z2051,(R Z2858 u103 103),Z3866⟩⟩,⟨⟨(R u7 Z304 7),(R u22 Z1195 22),Z2345,(R u32 Z3268 32)⟩,⟨(R u27 Z512 27),Z1536,Z2487,Z3505⟩,⟨Z758,Z1843,(R u37 Z2719 37),Z3716⟩,⟨Z956,(R Z2138 u58 58),Z2905,Z3972⟩⟩,⟨⟨(R u7 Z344 7),(R u57 (R u27 Z1251 27) 57),Z2375,Z3319⟩,⟨Z569,Z1594,(R Z2590 u113 113),Z3566⟩,⟨Z797,Z1905,(R u22 Z2768 22),Z3764⟩,⟨Z1018,(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4157,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2224,(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u71 Z369 71),(R Z1312 u58 58),Z2385,Z3325⟩,⟨Z594,(R u32 Z1614 32),Z2607,Z3574⟩,⟨Z811,(R u37 Z1911 37),Z2780,Z3778⟩⟩,⟨⟨(R u65 Z71 65),(R (R u22 Z1100 22) u30 30),Z2260,(R u57 Z3118 57)⟩,⟨Z447,(R u27 Z1365 27),Z2424,Z3385⟩,⟨(R Z675 u30 30),(R Z1734 u33 33),Z2650,Z3632⟩,⟨Z873,Z2028,(R Z2830 u39 39),Z3827⟩⟩,⟨⟨Z187,(R u71 Z1169 71),Z2329,Z3245⟩,⟨Z477,(R (R (R Z1443 u91 91) u96 96) u124 124),Z2465,Z3443⟩,⟨(R u7 Z725 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2685,Z3689⟩,⟨Z917,Z2057,Z2875,Z3876⟩⟩,⟨⟨(R u71 Z330 71),(R u32 Z1202 32),Z2351,(R u32 Z3280 32)⟩,⟨(R (R Z540 u67 67) u91 91),(R u32 Z1556 32),(R u57 Z2503 57),Z3515⟩,⟨Z771,Z1865,(R (R Z2748 u113 113) u125 125),Z3739⟩,⟨Z976,Z2161,Z2910,(R (R Z3996 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4165 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,Z2230,(R u57 Z3010 57)⟩,⟨(R u1 Z389 1),(R Z1335 u89 89),Z2392,Z3335⟩,⟨Z598,(R u32 (R Z1629 u30 30) 32),Z2618,Z3579⟩,⟨(R u1 Z827 1),(R u101 Z1932 101),Z2793,Z3784⟩⟩,⟨⟨Z158,(R u7 Z1135 7),(R Z2270 u124 124),(R (R Z3180 u30 30) u58 58)⟩,⟨Z453,(R u32 (R u27 Z1395 27) 32),Z2439,Z3395⟩,⟨Z685,Z1751,Z2657,Z3645⟩,⟨Z878,(R Z2032 u39 39),Z2836,Z3833⟩⟩,⟨⟨(R u22 Z261 22),(R u71 Z1175 71),Z2335,(R (R Z3259 u123 123) u125 125)⟩,⟨Z483,(R Z1470 u30 30),Z2476,Z3454⟩,⟨(R u71 Z740 71),Z1828,(R Z2697 u124 124),Z3701⟩,⟨(R u27 Z928 27),(R u57 Z2074 57),Z2883,Z3880⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1232 u86 86) u96 96),Z2359,Z3298⟩,⟨Z548,(R u32 (R u27 Z1560 27) 32),Z2554,Z3525⟩,⟨(R u32 Z777 32),Z1869,Z2758,Z3754⟩,⟨Z992,Z2193,(R u57 Z2921 57),(R (R Z4062 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1072 u69 69) u86 86),Z2238,(R u57 (R u27 Z3014 27) 57)⟩,⟨Z410,(R u27 Z1353 27),(R Z2406 u39 39),Z3341⟩,⟨(R Z621 u5 5),Z1712,(R (R Z2641 u113 113) u123 123),Z3613⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),Z2807,Z3794⟩⟩,⟨⟨(R Z162 u3 3),(R u7 Z1145 7),(R u37 Z2281 37),(R Z3208 u125 125)⟩,⟨Z457,(R u32 (R u27 Z1400 27) 32),Z2454,Z3424⟩,⟨(R u7 Z707 7),Z1765,Z2666,Z3656⟩,⟨(R u22 Z883 22),(R Z2036 u39 39),Z2843,Z3841⟩⟩,⟨⟨(R u22 Z267 22),(R u32 Z1191 32),Z2341,Z3264⟩,⟨(R u27 Z499 27),(R (R Z1498 u89 89) u125 125),Z2484,Z3472⟩,⟨(R u71 Z748 71),Z1837,(R u37 Z2710 37),Z3712⟩,⟨Z944,Z2122,Z2896,Z3886⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1245 57),Z2369,(R (R Z3316 u96 96) u124 124)⟩,⟨Z561,(R u27 Z1566 27),(R Z2566 u58 58),Z3534⟩,⟨Z788,(R u101 Z1892 101),Z2765,Z3759⟩,⟨Z999,Z2201,(R u57 Z2925 57),Z4142⟩⟩⟩,⟨⟨⟨Z61,(R u22 Z1088 22),Z2253,(R u57 Z3111 57)⟩,⟨Z440,(R u27 Z1361 27),Z2411,Z3359⟩,⟨Z635,Z1728,(R Z2645 u123 123),Z3617⟩,⟨Z866,Z2011,Z2815,Z3823⟩⟩,⟨⟨Z182,(R u71 Z1161 71),Z2299,Z3234⟩,⟨Z461,Z1408,Z2460,Z3433⟩,⟨(R u7 Z719 7),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2677,Z3665⟩,⟨Z904,Z2052,Z2859,Z3868⟩⟩,⟨⟨(R u7 Z314 7),(R u32 (R u22 Z1196 22) 32),Z2346,(R u32 Z3273 32)⟩,⟨(R Z515 u3 3),(R (R Z1547 u86 86) u96 96),(R u57 Z2490 57),Z3508⟩,⟨(R u32 Z761 32),Z1844,Z2722,Z3718⟩,⟨(R (R Z964 u67 67) u91 91),(R Z2140 u58 58),Z2906,Z3973⟩⟩,⟨⟨Z360,Z1288,Z2376,Z3321⟩,⟨Z571,Z1595,Z2594,Z3568⟩,⟨Z799,(R u37 Z1906 37),Z2770,Z3767⟩,⟨Z1019,(R (R Z2220 u105 105) u123 123),(R (R u57 Z2929 57) u58 58),(R (R Z4150 u60 60) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
