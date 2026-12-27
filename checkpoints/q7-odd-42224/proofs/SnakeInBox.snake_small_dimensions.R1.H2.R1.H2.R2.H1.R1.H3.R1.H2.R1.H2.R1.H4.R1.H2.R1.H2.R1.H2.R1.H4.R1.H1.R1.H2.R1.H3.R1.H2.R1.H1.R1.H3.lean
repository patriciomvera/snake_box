import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s630774 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 6376104027) (lf 141839281831940) (lf 141839281831940)) (node (lf 119307280507017) (lf 3547567) (lf 119307280507017) (lf 119307280507017)) (node (lf 10920940892388331929636) (lf 3383707) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 499771)) (node (node (lf 110512261177481) (lf 1603340847951675428) (lf 110512261177481) (lf 110512261177481)) (node (lf 87971467575436) (lf 3522857) (lf 87971467575436) (lf 87971467575436)) (lf 3288719399) (lf 175926021685280)) (node (node (lf 11879587985) (lf 15638012073) (lf 11879587985) (lf 11879587985)) (node (lf 2214830105) (lf 3490121) (lf 2214830105) (lf 2214830105)) (lf 11879686313) (lf 99135754527523827993837576)) (node (node (lf 1237015) (lf 25233784920) (lf 1237015) (lf 1237015)) (node (lf 303109) (lf 3244399) (lf 303109) (lf 303109)) (lf 1396149973036711958) (lf 1531274456746983444))) (node (node (node (lf 4630814725) (lf 1567303803656044572) (lf 4630814725) (lf 4630814725)) (node (lf 7969822190145161576596) (lf 3260687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8560081976655523119240) (lf 102265050841116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1564735)) (node (node (lf 95118293049477) (lf 130857454854342) (lf 95118293049477) (lf 95118293049477)) (node (lf 2214846487) (lf 3424565) (lf 2214846487) (lf 2214846487)) (lf 11745452199) (lf 4899512325)) (node (node (lf 82814444134824463330082835) (lf 7449927727) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 88521357631641) (lf 3391829) (lf 88521357631641) (lf 88521357631641)) (lf 483379) (lf 181426532859980)) (node (node (lf 47832447049751) (lf 1007675) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239321546787) (lf 3252619) (lf 30239321546787) (lf 30239321546787)) (lf 104465954168998) (lf 12617996333166656897046))) (node (node (node (lf 13221798021) (lf 1576312102422495262) (lf 13221798021) (lf 13221798021)) (node (lf 10404369013426501148690) (lf 3277079) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1400875) (lf 1490998) (lf 1400875) (lf 1400875)) (lf 516151)) (node (node (lf 1187857) (lf 1908841) (lf 1187857) (lf 1187857)) (node (lf 12819112095) (lf 3424567) (lf 12819112095) (lf 12819112095)) (lf 3288719405) (lf 56630687899719)) (node (node (lf 1946329107) (lf 1007667) (lf 1946329107) (lf 1946329107)) (node (lf 93469629776035) (lf 3162463) (lf 93469629776035) (lf 93469629776035)) (lf 3691405331) (lf 14027399313)) (node (node (lf 118207768879251) (lf 210014908956734) (lf 118207768879251) (lf 118207768879251)) (node (lf 10847144912193109418018) (lf 3449251) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 101717107875993) (lf 122060220711062))) (node (node (node (lf 92918464454789) (lf 811043) (lf 92918464454789) (lf 92918464454789)) (node (lf 1286173) (lf 3178785) (lf 1286173) (lf 1286173)) (node (lf 90671650296583557193433100) (lf 1884262) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 105015911309471)) (node (node (lf 3288473609) (lf 860201) (lf 3288473609) (lf 3288473609)) (node (lf 14966841503) (lf 3522881) (lf 14966841503) (lf 14966841503)) (lf 97318524526761) (lf 14362935495)) (node (node (lf 237589) (lf 1666398938913718322) (lf 237589) (lf 237589)) (node (lf 3020234789) (lf 3514795) (lf 3020234789) (lf 3020234789)) (lf 169328146415636) (lf 5570600981)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 127005875298467) (lf 3187075) (lf 127005875298467) (lf 127005875298467)) (lf 105015911211163) (lf 729161)))) (node (node (node (node (lf 10872832132) (lf 14967070875) (lf 10872832132) (lf 10872832132)) (node (lf 119309428007061) (lf 3162383) (lf 119309428007061) (lf 119309428007061)) (node (lf 10920940892388331929608) (lf 3441023) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 4094124077)) (node (node (lf 110512261243017) (lf 1892455) (lf 110512261243017) (lf 110512261243017)) (node (lf 86321998758028) (lf 3522861) (lf 86321998758028) (lf 86321998758028)) (lf 7449485359) (lf 175926021586976)) (node (node (lf 7674638256168252833928) (lf 15973834922) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2214830097) (lf 3162443) (lf 2214830097) (lf 2214830097)) (lf 11879686289) (lf 99135754527527676485877768)) (node (node (lf 30238247673875) (lf 25233784920) (lf 30238247673875) (lf 30238247673875)) (node (lf 95119098552483) (lf 3285391) (lf 95119098552483) (lf 95119098552483)) (lf 1396149973036613654) (lf 1761367))) (node (node (node (lf 10000343173) (lf 1826911) (lf 10000343173) (lf 10000343173)) (node (lf 7969822186296669536392) (lf 3391763) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8560118005452542083208) (lf 1277980) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4228341807)) (node (node (lf 112711552966797) (lf 130857454854310) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228128799) (lf 3522869) (lf 4228128799) (lf 4228128799)) (lf 12819226791) (lf 565253)) (node (node (lf 84672462880915) (lf 1648378493627318318) (lf 84672462880915) (lf 84672462880915)) (node (lf 88521223381137) (lf 3359063) (lf 88521223381137) (lf 88521223381137)) (lf 417827) (lf 15705260236)) (node (node (lf 10256632915856673923090) (lf 8255168575) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 30239724216359) (lf 3375481) (lf 30239724216359) (lf 30239724216359)) (lf 104465954168982) (lf 12617969311018801217558))) (node (node (node (lf 7231862348606289805445) (lf 14967062686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815008792731) (lf 3522841) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816082665643) (lf 1523770) (lf 102816082665643) (lf 102816082665643)) (lf 516143)) (node (node (lf 2214731789) (lf 860263) (lf 2214731789) (lf 2214731789)) (node (lf 12819095707) (lf 3359035) (lf 12819095707) (lf 12819095707)) (lf 3288719401) (lf 179227241021511)) (node (node (lf 172051) (lf 811091) (lf 172051) (lf 172051)) (node (lf 1351717) (lf 3211615) (lf 1351717) (lf 1351717)) (lf 4093943829) (lf 712787)) (node (node (lf 100615985504407) (lf 210014103650366) (lf 100615985504407) (lf 100615985504407)) (node (lf 100616656707747) (lf 3473785) (lf 100616656707747) (lf 100616656707747)) (lf 12416630952) (lf 1777753))) (node (node (node (lf 92919001325701) (lf 7181492323) (lf 92919001325701) (lf 92919001325701)) (node (lf 85835946946058649289785356) (lf 3277089) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 96768634470540) (lf 105015575691422)) (node (node (lf 3288604689) (lf 7047028777) (lf 3288604689) (lf 3288604689)) (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (lf 11879702701) (lf 15436677319)) (node (node (lf 172037) (lf 25233784920) (lf 172037) (lf 172037)) (node (lf 2751766533) (lf 3391845) (lf 2751766533) (lf 2751766533)) (lf 169328817504276) (lf 1531274456747098180)) (node (node (lf 10330573015638421454868) (lf 3252619) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 127005875364007) (lf 3219847) (lf 127005875364007) (lf 127005875364007)) (lf 12752216234) (lf 729113)))) (node (node (node (node (lf 1089541) (lf 6241869853) (lf 1089541) (lf 1089541)) (node (lf 119309428072601) (lf 3211535) (lf 119309428072601) (lf 119309428072601)) (node (lf 10920940892388331913224) (lf 1245208) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 499757)) (node (node (lf 86321394720901) (lf 13208364209916567371814) (lf 86321394720901) (lf 86321394720901)) (node (lf 87971467526284) (lf 3375413) (lf 87971467526284) (lf 87971467526284)) (lf 7449468967) (lf 175925887369248)) (node (node (lf 1543675923) (lf 1957999) (lf 1543675923) (lf 1543675923)) (node (lf 2214797329) (lf 3244363) (lf 2214797329) (lf 2214797329)) (lf 11879653521) (lf 128107668906181)) (node (node (lf 30238650343447) (lf 1007723) (lf 30238650343447) (lf 30238650343447)) (node (lf 95119098552453) (lf 3482023) (lf 95119098552453) (lf 95119098552453)) (lf 105015777091735) (lf 52232641372183))) (node (node (node (lf 13221568645) (lf 6376087639) (lf 13221568645) (lf 13221568645)) (node (lf 7969822190145161576584) (lf 3211543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8560118009301034123400) (lf 1376296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4228341791)) (node (node (lf 148437157003280) (lf 127558852591782) (lf 148437157003280) (lf 148437157003280)) (node (lf 6375612447) (lf 3359031) (lf 6375612447) (lf 6375612447)) (lf 16040583343) (lf 112713432342661)) (node (node (lf 1220629) (lf 1007715) (lf 1220629) (lf 1220629)) (node (lf 2617548835) (lf 3244381) (lf 2617548835) (lf 2617548835)) (lf 417811) (lf 6241755205)) (node (node (lf 10256777031044749778962) (lf 7449862207) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 56628540153895) (lf 3408249) (lf 56628540153895) (lf 56628540153895)) (lf 101167352037526) (lf 12617996333166656798742))) (node (node (node (lf 1122313) (lf 843875) (lf 1122313) (lf 1122313)) (node (lf 102814874558611) (lf 3244315) (lf 102814874558611) (lf 102814874558611)) (node (lf 102815948431523) (lf 1638472) (lf 102815948431523) (lf 102815948431523)) (lf 516127)) (node (node (lf 3288473613) (lf 7047274569) (lf 3288473613) (lf 3288473613)) (node (lf 14966579355) (lf 3408193) (lf 14966579355) (lf 14966579355)) (lf 3288703017) (lf 179227241136199)) (node (node (lf 204821) (lf 811059) (lf 204821) (lf 204821)) (node (lf 2751766563) (lf 3244383) (lf 2751766563) (lf 2751766563)) (lf 169328817618980) (lf 745555)) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617059377319) (lf 3506553) (lf 100617059377319) (lf 100617059377319)) (lf 12416630936) (lf 729175))) (node (node (node (lf 92919001391241) (lf 6913024035) (lf 92919001391241) (lf 92919001391241)) (node (lf 720662262378037388) (lf 3211559) (lf 720662262378037388) (lf 720662262378037388)) (lf 95119165653132) (lf 4228358177)) (node (node (lf 5436088337) (lf 15638257833) (lf 5436088337) (lf 5436088337)) (node (lf 2214846493) (lf 3227975) (lf 2214846493) (lf 2214846493)) (lf 11879702697) (lf 15436792007)) (node (node (lf 86321931657363) (lf 3080296) (lf 86321931657363) (lf 86321931657363)) (node (lf 335909) (lf 3457381) (lf 335909) (lf 335909)) (lf 1499191) (lf 1531274456747098132)) (node (node (lf 10330573015638421438472) (lf 3285391) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1035923583082487970) (lf 3416479) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 12752216218) (lf 119311441666201)))) (node (node (node (node (lf 2483101701) (lf 6241755165) (lf 2483101701) (lf 2483101701)) (node (lf 6789122479188201341064) (lf 3244303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6789194545579406164104) (lf 94568469331996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 499741)) (node (node (lf 95118293082253) (lf 13208337187768711561254) (lf 95118293082253) (lf 95118293082253)) (node (lf 2214846491) (lf 3391797) (lf 2214846491) (lf 2214846491)) (lf 12819243183) (lf 598085)) (node (node (lf 3422740499) (lf 7449960551) (lf 3422740499) (lf 3422740499)) (node (lf 10625473221738958618640) (lf 3260747) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 450611) (lf 128107668971721)) (node (node (lf 47832446984211) (lf 1007707) (lf 47832446984211) (lf 47832446984211)) (node (lf 1368103) (lf 3359091) (lf 1368103) (lf 1368103)) (lf 855785096552431766) (lf 12617996333166656897094))) (node (node (node (lf 11074183301) (lf 6376054815) (lf 11074183301) (lf 11074183301)) (node (lf 7969822190145161560200) (lf 3227927) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8560118009301034107016) (lf 1409068) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 516155)) (node (node (lf 11678236816) (lf 130857387475110) (lf 11678236816) (lf 11678236816)) (node (lf 6375596055) (lf 3408183) (lf 6375596055) (lf 6375596055)) (lf 1450033) (lf 13691846853)) (node (node (lf 1677893651) (lf 1007699) (lf 1677893651) (lf 1677893651)) (node (lf 11476983971) (lf 3277149) (lf 11476983971) (lf 11476983971)) (lf 3691405347) (lf 7315628109)) (node (node (lf 100615582834835) (lf 210014909087806) (lf 100615582834835) (lf 100615582834835)) (node (lf 10846928735012546469922) (lf 3424633) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 104465886920854) (lf 118761685827734))) (node (node (node (lf 40134926016521) (lf 876643) (lf 40134926016521) (lf 40134926016521)) (node (lf 120409073885339) (lf 3522845) (lf 120409073885339) (lf 120409073885339)) (node (lf 129205167038635) (lf 1753174) (lf 129205167038635) (lf 129205167038635)) (lf 105015911309487)) (node (node (lf 2214731785) (lf 7047274537) (lf 2214731785) (lf 2214731785)) (node (lf 12819095703) (lf 3440961) (lf 12819095703) (lf 12819095703)) (lf 3288670225) (lf 127008023060679)) (node (node (lf 1946329093) (lf 679987) (lf 1946329093) (lf 1946329093)) (node (lf 303139) (lf 3318163) (lf 303139) (lf 303139)) (lf 169328817618964) (lf 679955)) (node (node (lf 118209782145171) (lf 3195139) (lf 118209782145171) (lf 118209782145171)) (node (lf 127005875314855) (lf 3539321) (lf 127005875314855) (lf 127005875314855)) (lf 94905178124558541550665754) (lf 5973401625))) (node (node (node (lf 110511187435657) (lf 1603338648525766692) (lf 110511187435657) (lf 110511187435657)) (node (lf 87971467575444) (lf 3309863) (lf 87971467575444) (lf 87971467575444)) (lf 96768634421388) (lf 175926021685296)) (node (node (lf 10805715081) (lf 128108608430249) (lf 10805715081) (lf 10805715081)) (node (lf 2214846489) (lf 3293511) (lf 2214846489) (lf 2214846489)) (lf 97318390276241) (lf 1646665)) (node (node (lf 86321931657349) (lf 3080280) (lf 86321931657349) (lf 86321931657349)) (node (lf 368677) (lf 3359079) (lf 368677) (lf 368677)) (lf 1396149973036711974) (lf 1531272257321074708)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (node (lf 1384489) (lf 3359103) (lf 1384489) (lf 1384489)) (lf 12550750362) (lf 14564376776)))))
set_option maxRecDepth 524288 in
private def p630774 : Prog := (q (q (ReplayFast.packedGroup 6 0x5c185805901ba056a00bc1f304be0bdc15c830d02660bac13a822302ba01e400b81ff062e06fc0198337034204dc0ca82a303660a3c022834c806702640f9825f05ee0ae40998289044601e40358283006204dc019819f0312063c189833d02f60c3c08880d90231005e04c81f304be0bdc15c830d02ba01e40f1807503fa0c5400b82850342059418781890626012419e40178476097c17b82b902660bd4143828b00d60a0c09b8017007a0b3c08181c301e206d4155829e80d7097c17b82b902660b9c17582f1032a02b405582730682099416181550496014c17482e0808f061c0c0818506160c4c1878047003e0cf2023c187061606041898185061e07cc12f82f705720c3418a81ff0476078c03a822b01f6009c02380490312068c0978179014101260b580830691011e0c08313030e0c2c0c2830f01f600c412f82ed06420bdc14582e705d60bc403c819d008e02b405380a901560d04127826504ce01ac0a980db01aa073402482a880d703ec0ac804d0691011e02380c704e609c414d8299049e09941338277042604040a981cc808f031c14d829904ee0a841088267059209bc0a98100808b011403580470585015e02b8154845b03dc11e822c80ef01fc03b40fb867603ec0cb816e8457021403bc0cb0439012e03b804b016a0b5a110c0950095074606f830e828705c407b8166827b04f418d401f8286032c0e8400f803e032c047400b8036002c0458041001e041a010c021005d06f611781bd045507e60c38181061107b6073818902cd05960c781810341015e02b815a82c701840f6413b812a05f40b2804a823703b40b1411583f2069c110826081eb051c0c8815e816f02dc07a802e816709540af402b822a05ec0bf80b3005604ec08d402b822a0bcc0158027039605fc059833d033604b4121405780ae0af2179c0970669075e02a81dc809f013c0eb42e981b6035413c42838506031a16ec34105950b66071834a82d304fc0b442a783ea07a20b4c0e5054d03d607a819702d10b5e03b81f0816f05b405b8168817302e40f84019827e0064072810e8433064c124826e81f303e40b6400b8112002c046418d84be06440c64217842e0862091c12302420892169c0f702e20c7a159c05102ad0ac602c81a7064d05060a0811c848b08dc12e4229859603b412a822481d7051c0aa40e981d603a413d410b845a08a4073824505620aca008c0bb010d0036006801102150116022806a85a3061c0d042af802a04bc083417d812a05f20a2c059055d04f60a2813c855f061c0c882ae8527051c0c8816083ef07dc1a741b7862a06dc18b418d852609c20bbc18d02ee0682080c125024604020bbc0a702ed08660e4821904f104ce0998193033d0b3e08280cd0205082e1058270823f0b240ee81cd023d001e08080070205060e0c78182839b07740e681de823f047c1678208831704cc0c5819e817f0004169821080f702fc057807a8593075410081dc8583015419440ab815602b413842bf83020ca40c782ff03410a8e0c9819500590306060830a836700b415181b283af075c0ee42b1856209ba0c1c135030508e611c830c81a3045407180f301a10abe0a382bb02ae0c7415742bd8296053413c42bb828e0582159c14702bd0aae16b82be851f0ba414742a385d20af2000c2fb00010a8617c82d085170aec150428985760a8a024c2fd00910a1e16c82c080930a2c024402d850e00b2010c241004109de144802c800309dc00042a78032041a110c2f305ba0882093c30105650106020812684b30c0412c413b828604ec01741d1803e0742149c2f105d507ee17b82ed05760bf415582c90526055a0edc1fb00aa0a9c17e82ed04bd07660ec81da85070a0c01642e383f20c52141c28305f20a62144c2e3051107960f2822686a307ec182410981a60422172c1f5062d07460e882e483b3094c0ec821e869f074c0ee434d83a607aa1a5c11501a100860a2802102190d2601380cb01490d1e12f82ed05fa0b2402c829305850ca60a4818102ad08760b6816b02560ca210dc21b043a0aa2031c06500c609ea19fc0dd06590a9e15382c902b20a4e12b81dc85030a041494285826a0a1419f42c580ee05b20e4c2c503910d160c48168868701d40b8816a858f01540ef42c38586097a13ec0f302d1098e16182628307060c0cf411f839209f4163411d8056047a08bc11702390c7e03a816c859703b40af42c3863e055a13ac3010595084e13a82c3039106f60de823f0371080e01c8037034502d605a8203042507a60e981e886830944138433f8476098a19ec339067700bc049c093033205f219cc113032e05ea19bc28504bd0cd608a817e866703d40cb81668663097418f832c860707cc0fe8303062d07be0db81ee850b0a140d2432f81e605b2196c14702b10cae0798166824f049c194c0b1005d04f609e802e852f0a0414b42db85fa0b6a193c1f50607074c0ef42ff863a0ad2178c30105fd0bbe17882ee85630c0c17882b085cf0a04155425985ce0962192c027023d0b96013804285bf0c0416f42ad86020ab2142c2ef05e20ada13dc001005a09dc17d828484f3000413d827885bb0b9416e4323828e055a15cc28105710c8617e82c8855300040e4827905d20b1213fc27f05510c7e176831d85fa0a9a0bcc17902350c6e11e80f70219) (q (ReplayFast.packedGroup 6 0x2002c2e30009005e02e809502fa05fc0898017013d00560a38191052601840348089002a02ec09b81a280330c3400c830b03e6097c01a82f6803307cc0058311061a097c17b828b05ce0ae417582ad0322051c15d801903fa0c5c034823901ba0cfc02d8015026e080c082401983e607fc002c07900160c4412f82f705d60c5411d82ed05b60c8417382b9024e064404c8083014e0c4c187802b00960064001800501ba069c08a833f043e014c126818d03b2073c1008216803301c411040178162066a007c097013d001e16f82ad01da08dc007811b01660792000c2df055a064407682cb001e046c114814f02a202bc124806d051a0a440038000802b057c0b0806701d1004601480a4801f0ab417882dc800f09dc09b80068017005c008800f00160054172825e802b002c00a831705ee0bb415c832100320c2c02b805105620c5200cc171004a01cc09e401581ee05c400d801d02da01bc0398003005e01ac13e400f802e0044007830b002a061c0b882e505c6016403a8023011a02ec1a181890082068415a82b7063a0bbc0ad825d01a608c408740158632005c07f815d04be0bb419082f705ce0bac17882df030e00f402c83470586056c103820504a2095412b814b0432077c0048092801f005c008801f05ca004400b801f062e0c640b881d30042083c00a800f00460094039825f05ee0b9c0b88233004e0134025815b01e600640e84027804605c4016825f05ee0ae4047802701760594189400f83020614189830f00560cf4025800e802b004400b81d304be0bd414382eb04ea0c5411a81b103d601840128015034e0702012c17101160234026804b0176032c06482bf065600bc0cb83128043097c175827502e200940f4831500c2008c045808d009a012c05d82bf00420c4a012c23503620092005c0f702e201d41628143065e002c001401f82e2007c02e8036804b009412d403782e201d400f832f00be000a016c06f00ba022a012c2eb04ea058c01b4017802e08e412e4017861a01e417582f7024e0ae4173828b004a0c2c0418313002e0c3c015804b0059005e1868239002d00d615c82e7004900ce018833c805b0d2419e4025830e0094022814d05650096099802d0342011c0d2401f80ea022c044803f043900660718107027204fc017401180220c6400f81f304be0bac17b82ed04ea0bc415c82e7052e0c84012806100ea01bc03f8081062e07fc0e982a7041a083c00c830b030e016401e83290586056c18182510296002410c827904f60a540168091034a00d404d401983e6097c17b82b905d60bc403c809900320c4c134818f0302059410c8032803308cc0f98019004f026412f82f705720bac0b8815d00f2009c00180d1061e010c0c4827c808706840cf803b02620a0a013c09905be03fc0028027032609b4135821504b208940a5814d0091009e0d0819f00760a0c10a8122803305c40c2830f01a20cf4013813f0006010c0e38018804b07cc12f82ed06420bdc17382eb05e20b7c18c80ff02ba009418b8087009a0ca418981ff0606074c0ee81cd0042012c1858187007a0814161815b04a209540a580090432024e13c800103920a7412380ef04660892025c05f009500860b8833301e60cac0cc8020810f0c5c0f9825f05da0c8417b82e705720bac16f817103fe008c04381d301760594189833300ee0c2c0c38059068e06840d283030586056c0e68205031204bc0048255057a034c0b3810f0392039c1188247044901de03b80928093000414e80ee806f0bc404e402583e6097c176832105ee0b9c15c82eb05e20b7c18c817103fa0cbc0dd8315046a0094026832906260ccc1a18199005e0624018803703ba077c0e681a900920c2c0c3803d040a06840cf8263043602f4091814b04f50126024804b80ba000a012c171065e012c001801b010e02ec1a1802503120b44185409d84ea0b7c0f3824f04a609c40f68226812703240174077803a032c043404980be009201bc24f041607c2012c07502e205ac0b680770256021c00e80b9005d007e00881f3004a01d4186825f05ee0ae4173803703e6097c17b828b05720bac093830d063208dc03c80990106005c00f8312804b00440f9830d04be0bdc15c82e7004a00de1858187007a01140998048804b07cc12f82f705160ae41758127061a0c6411b80790132020c1898025002e007e187833d003e07fa00bc185026a029c06c8017026606540828037050500960128093061d020e1348149030205940c581770506063c01d819e804b08ac0fe8339005603f40b68083027600940014093861a060c0538313031202ac05040258376024c0508197005e009404e80b503e102ae0b780cf02f5029e0c28135033d02860b7817b025203f2035c12d0379005e09a81a48023005c0b880f703e6097c17b82b90022015c028831f014100460f9825f05ee0ae400b806b00a20044050c1b9045900460b880f700ea0b140a180f90312000c0d0805f00360042035c17101ee06040c2831305a60c3c0ff816d05b20cf411f806f0032000a02bc17101ee061c0c281f9060e05b416c80b700de05a4001405182e203dc011823f021a04bc1a2819e809300b419b81a1008f04dc151402d817a030c016404585d2015a01ec14d00a20b0a019c19f00760a0a00bc1f304be0bdc173830d008e) (ReplayFast.packedGroup 4 0x600583110002000c1898181001a008c120800504be07d412e8269037e06441198319036e042a001c00d00160c440a3800700060c2c02c8145030e0b0c0ab806105ca0c74176825d046607bc18c400380160c440c8800100f20264001830f030a037c07582a504fe0ab415b82bb034202a402140038046005c015804b000603940148117002606b40e58097014500360058311028e0644000807905c6097c17582ad057603d40088187030a0604185830f0626005c015804b0006006c0728029002605040d74007800e078c0ff8001004607cc005831104be0bac156819100f2051c15d80f501ce00440c3818503020c2c18783130056005c025800301ca00a40098117038a06b40e5800f0019001e18b81fd03e6002c188825f05d60ab40c8800100f2051c15d80f50022061c0c28181000e0c2c18780170625004612f82f70572067c0d082c3024200ec05480590505001e0c3818503020c2c18783130056000c02f801100fe017c072801b0052004c0038010801f02140074007810a01dc0d78139023900160c882eb05ee0ab415c82e701ea067c07580e7025e0422000c07900160c441868001063200640b9823901ba097419882eb05ee013402c805b055a0ae41858293002a018418b81ef000900060c88237048a0bac17b80070516))) (q (ReplayFast.packedGroup 3 0x37c1518033061d000e000830506a2097c17b82e705820c4c176832105020ae417582f1055a01540c3818506160c3c001800501a6038406b80dd061a001c0ba8311032203d414980e700160314031812504de09cc1278265023d002e03e82af0345001e06e830d01a60cf409f8324800b0c2c160831300aa0cb40ac831104a2095c19e81cd058e00c40d582bd059a0a8c104820104e1000e000830506a2097c17b82e705820c4c176832105020bac17882ad00aa013c0ed81d703ee078412781d50012000c18880f5052601940c680cd017d000e0c2830f030e0c2c0008305067a00c406b827905aa0a8c138807b0421) (q (ReplayFast.packedGroup 1 0xbb417882b905ce0a0419082c10626000c161832302b607ec12b8311039a0b1c00482bd000a03040d0833700fa00e41514005859a026410482010682) (ReplayFast.packedGroup 0 0x830500aa0d4412f82eb05ee))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok630774 : (runProg 5 (evenMask 217) (s630774,get4 s630774 0) p630774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  intro h28 h48 h120 h122 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u118 := (R u128 (R u126 (R u122 Z3195 122) 126) 128)
  have u110 := (R u128 (R u126 (R u122 Z3196 122) 126) 128)
  have u94 := (R u128 (R u126 (R u122 Z3197 122) 126) 128)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3925 u48 48) u112 112)
  have u67 := (R (R Z3926 u48 48) u112 112)
  have u26 := (R (R (R Z4027 u48 48) u90 90) u112 112)
  have u32 := (R (R (R Z4072 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4089 u48 48) u112 112)
  have u97 := (R (R Z4090 u48 48) u112 112)
  have u39 := (R (R Z4118 u48 48) u112 112)
  have u103 := (R (R Z4119 u48 48) u112 112)
  have u42 := (R (R (R Z4133 u48 48) u106 106) u112 112)
  have u50 := (R (R (R Z4147 u48 48) u112 112) u114 114)
  have u60 := (R (R (R Z4150 u48 48) u112 112) u124 124)
  have u63 := (R (R (R Z4152 u48 48) u112 112) u127 127)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have good : Claims4 f s630774 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u37 Z2278 37),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z581,Z3339,Z581,Z581⟩,⟨(R Z992 u28 28),Z3881,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u32 (R u26 Z1501 26) 32)⟩,⟨⟨Z186,(R (R u50 Z2567 50) u58 58),Z186,Z186⟩,⟨(R (R Z702 u94 94) u110 110),Z3515,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u7 Z1135 7),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨⟨(R u71 Z368 71),(R u120 Z2692 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z770 32),Z3658,(R u32 Z770 32),(R u32 Z770 32)⟩,(R u120 Z1221 120),Z1842⟩,⟨⟨Z493,(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),Z493,Z493⟩,⟨(R u50 (R u26 Z884 26) 50),Z3821,(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,(R (R Z1364 u28 28) u59 59),(R (R u42 Z2143 42) u58 58)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2353 u48 48) u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z595,Z3386,Z595,Z595⟩,⟨Z1019,Z3964,Z1019,Z1019⟩,Z1553⟩,⟨⟨Z290,(R (R Z2641 u113 113) u123 123),Z290,Z290⟩,⟨(R u7 Z710 7),Z3566,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z1167 71),(R u42 Z1727 42)⟩,⟨⟨Z410,(R u63 Z2824 63),Z410,Z410⟩,⟨Z785,Z3708,Z785,Z785⟩,(R u57 (R u26 Z1242 26) 57),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨⟨Z512,(R u63 (R u57 Z3118 57) 63),Z512,Z512⟩,⟨Z919,Z3854,Z919,Z919⟩,(R (R Z1389 u89 89) u123 123),(R Z2193 u59 59)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2404 u39 39) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z625 u5 5),Z3427,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1023,(R (R Z4043 u48 48) u112 112),Z1023,Z1023⟩,(R u63 (R u32 Z1560 32) 63)⟩,⟨⟨Z334,Z2647,Z334,Z334⟩,⟨(R u71 Z739 71),Z3575,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u32 Z1184 32),Z1773⟩,⟨⟨(R u26 Z446 26),(R u57 Z2925 57),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z859 u89 89) u113 113),Z3750,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u57 Z1251 57),(R u120 Z2056 120)⟩,⟨⟨Z523,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z523,Z523⟩,⟨(R Z943 u3 3),Z3861,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1428,(R (R Z2222 u105 105) u123 123)⟩⟩,⟨⟨⟨Z179,(R u57 (R u50 Z2497 50) 57),Z179,Z179⟩,⟨Z652,Z3469,Z652,Z652⟩,⟨Z1097,(R (R Z4148 u48 48) u112 112),Z1097,Z1097⟩,Z1591⟩,⟨⟨(R u7 Z340 7),(R u60 (R u50 Z2662 50) 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z751 71),Z3619,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1209,(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨(R u26 Z875 26),Z3763,(R u26 Z875 26),(R u26 Z875 26)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u42 Z2126 42)⟩,⟨⟨Z546,Z3321,Z546,Z546⟩,⟨Z958,Z3866,Z958,Z958⟩,Z1487,(R u60 (R u42 Z2237 42) 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u101 Z2317 101),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z588,Z3382,Z588,Z588⟩,⟨(R Z995 u28 28),Z3883,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u32 Z1502 32)⟩,⟨⟨Z187,Z2594,Z187,Z187⟩,⟨(R (R Z703 u94 94) u110 110),Z3534,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u7 Z1139 7),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨⟨Z386,(R (R (R Z2748 u113 113) u118 118) u125 125),Z386,Z386⟩,⟨(R u32 Z772 32),Z3661,(R u32 Z772 32),(R u32 Z772 32)⟩,(R u120 Z1224 120),Z1843⟩,⟨⟨Z496,(R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64),Z496,Z496⟩,⟨Z891,Z3823,Z891,Z891⟩,(R (R Z1366 u28 28) u59 59),Z2170⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2382,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z596,Z3403,Z596,Z596⟩,⟨Z1020,(R (R Z3973 u48 48) u112 112),Z1020,Z1020⟩,(R u32 Z1555 32)⟩,⟨⟨Z293,(R (R Z2642 u113 113) u123 123),Z293,Z293⟩,⟨(R u7 Z713 7),Z3570,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z1172 71),(R u50 (R u42 Z1732 42) 50)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z2829 u39 39) u56 56),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z795,Z3716,Z795,Z795⟩,(R u57 (R u26 Z1244 26) 57),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨⟨(R Z514 u3 3),(R u63 Z3227 63),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z922,Z3858,Z922,Z922⟩,(R (R Z1390 u89 89) u123 123),(R Z2194 u59 59)⟩⟩,⟨⟨⟨Z87,(R (R (R Z2432 u103 103) u112 112) u127 127),Z87,Z87⟩,⟨Z628,Z3439,Z628,Z628⟩,⟨Z1051,(R (R Z4058 u48 48) u112 112),Z1051,Z1051⟩,(R u63 (R u32 Z1562 32) 63)⟩,⟨⟨(R u7 Z336 7),(R u60 (R u50 Z2649 50) 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z745 71),Z3589,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u32 Z1187 32),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),(R u57 Z2926 57),(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,⟨Z864,Z3752,Z864,Z864⟩,(R u26 Z1305 26),(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨Z525,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z525,Z525⟩,⟨Z945,Z3862,Z945,Z945⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),Z2223⟩⟩,⟨⟨⟨Z181,(R u57 Z2499 57),Z181,Z181⟩,⟨Z673,Z3472,Z673,Z673⟩,(R (R Z1126 u94 94) u118 118),(R (R Z1604 u96 96) u127 127)⟩,⟨⟨(R u7 Z342 7),(R u60 Z2667 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z758,Z3620,Z758,Z758⟩,(R u120 Z1212 120),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,⟨(R u26 Z878 26),Z3776,(R u26 Z878 26),(R u26 Z878 26)⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R u42 Z2138 42) u58 58)⟩,⟨⟨(R Z569 u28 28),Z3322,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z961,Z3868,Z961,Z961⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u60 (R u42 Z2239 42) 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u42 Z2336 42),Z35,Z35⟩,⟨Z591,Z3384,Z591,Z591⟩,⟨(R Z996 u28 28),(R (R Z3953 u48 48) u112 112),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u32 (R u26 Z1511 26) 32)⟩,⟨⟨Z284,(R Z2616 u59 59),Z284,Z284⟩,⟨(R (R Z704 u94 94) u110 110),Z3563,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u7 Z1148 7),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨⟨(R u1 Z389 1),Z2806,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z775 32),Z3665,(R u32 Z775 32),(R u32 Z775 32)⟩,(R u120 Z1227 120),Z1858⟩,⟨⟨Z499,(R u63 (R u57 Z3116 57) 63),Z499,Z499⟩,⟨Z902,Z3830,Z902,Z902⟩,Z1373,Z2188⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z2394 63),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z597,Z3424,Z597,Z597⟩,⟨Z1021,(R (R Z3992 u48 48) u112 112),Z1021,Z1021⟩,(R u32 Z1556 32)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z2644 u113 113) u123 123),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z714 7),Z3572,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z1175 71),Z1751⟩,⟨⟨Z440,(R u57 Z2923 57),Z440,Z440⟩,⟨(R u1 Z814 1),Z3745,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z1910 37)⟩,⟨⟨(R Z515 u3 3),(R u63 Z3231 63),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z926,Z3859,Z926,Z926⟩,(R (R Z1391 u89 89) u123 123),(R Z2195 u59 59)⟩⟩,⟨⟨⟨Z141,(R u57 (R u50 Z2490 50) 57),Z141,Z141⟩,⟨Z631,Z3445,Z631,Z631⟩,⟨Z1054,(R (R Z4107 u48 48) u112 112),Z1054,Z1054⟩,(R u63 (R u32 Z1563 32) 63)⟩,⟨⟨(R u7 Z337 7),(R u60 Z2655 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z746 71),Z3615,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u32 Z1193 32),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R u57 Z2927 57),(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u26 Z866 26),Z3753,(R u26 Z866 26),(R u26 Z866 26)⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨Z529,Z3318,Z529,Z529⟩,⟨Z948,Z3863,Z948,Z948⟩,(R (R (R Z1443 u90 90) u96 96) u124 124),(R u60 (R u42 Z2226 42) 60)⟩⟩,⟨⟨⟨Z184,(R u57 Z2503 57),Z184,Z184⟩,⟨(R Z699 u94 94),Z3500,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1127 u94 94) u118 118),(R u32 Z1609 32)⟩,⟨⟨(R u7 Z343 7),(R u120 Z2680 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z761 32),Z3645,(R u32 Z761 32),(R u32 Z761 32)⟩,(R u120 Z1215 120),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨⟨Z467,(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z467,Z467⟩,⟨(R u50 (R u26 Z879 26) 50),Z3780,(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,Z1341,(R (R u42 Z2140 42) u58 58)⟩,⟨⟨(R Z572 u28 28),Z3324,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z966 u67 67),Z3875,(R Z966 u67 67),(R Z966 u67 67)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u42 Z2347 42),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z593,Z3385,Z593,Z593⟩,⟨Z1017,Z3961,Z1017,Z1017⟩,(R u32 (R u26 Z1512 26) 32)⟩,⟨⟨Z287,(R Z2618 u59 59),Z287,Z287⟩,⟨(R u7 Z707 7),Z3564,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z1163 71),(R u50 (R u42 Z1726 42) 50)⟩,⟨⟨(R u1 Z401 1),(R u63 Z2817 63),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z780 u48 48),Z3666,(R Z780 u48 48),(R Z780 u48 48)⟩,(R u57 (R u26 Z1239 26) 57),Z1861⟩,⟨⟨Z509,(R u63 (R u57 Z3117 57) 63),Z509,Z509⟩,⟨Z917,Z3833,Z917,Z917⟩,(R Z1388 u89 89),(R Z2191 u59 59)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z2401 63),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z598,Z3425,Z598,Z598⟩,⟨Z1022,(R (R Z4010 u48 48) u112 112),Z1022,Z1022⟩,(R u63 (R u32 Z1557 32) 63)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z2646 u113 113) u123 123),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z723 7),Z3574,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1182,(R (R (R Z1759 u97 97) u106 106) u114 114)⟩,⟨⟨(R u42 Z444 42),(R u57 Z2924 57),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u65 Z849 65),Z3746,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z1250 57),(R u37 Z1913 37)⟩,⟨⟨Z522,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z522,Z522⟩,⟨(R Z938 u3 3),Z3860,(R Z938 u3 3),(R Z938 u3 3)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2220 u105 105) u123 123)⟩⟩,⟨⟨⟨Z160,(R u57 (R u50 Z2493 50) 57),Z160,Z160⟩,⟨Z635,Z3458,Z635,Z635⟩,⟨Z1058,(R (R Z4140 u48 48) u112 112),Z1058,Z1058⟩,Z1590⟩,⟨⟨(R u7 Z339 7),(R u60 Z2656 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z748 71),Z3616,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u32 Z1199 32),Z1799⟩,⟨⟨(R u26 Z457 26),(R u57 Z2928 57),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u50 (R u26 Z873 26) 50),Z3756,(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨Z535,Z3319,Z535,Z535⟩,⟨Z952,Z3864,Z952,Z952⟩,Z1470,(R u42 Z2227 42)⟩⟩,⟨⟨⟨Z185,(R (R u50 Z2565 50) u58 58),Z185,Z185⟩,⟨(R (R Z701 u94 94) u110 110),Z3505,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R Z1128 u94 94) u118 118),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨⟨(R u71 Z365 71),Z2683,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z764 32),Z3649,(R u32 Z764 32),(R u32 Z764 32)⟩,Z1220,Z1818⟩,⟨⟨Z477,(R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64),Z477,Z477⟩,⟨(R u50 (R u26 Z882 26) 50),Z3784,(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,(R (R Z1363 u28 28) u59 59),(R (R u42 Z2141 42) u58 58)⟩,⟨⟨Z579,Z3333,Z579,Z579⟩,⟨Z970,Z3880,Z970,Z970⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z2270 u106 106) u112 112) u124 124)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p630774 ok630774)
