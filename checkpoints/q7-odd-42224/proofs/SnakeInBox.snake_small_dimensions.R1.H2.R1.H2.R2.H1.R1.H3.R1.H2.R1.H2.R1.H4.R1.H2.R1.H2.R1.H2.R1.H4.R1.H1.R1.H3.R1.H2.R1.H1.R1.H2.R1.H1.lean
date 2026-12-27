import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2296178 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 106114751733905) (lf 46734814781461) (lf 3162383)) (node (lf 29139004465171) (lf 106115288719513) (lf 136904298930329) (lf 3457353)) (node (lf 102265185861787) (lf 139100905971885) (lf 1013431976714698912) (lf 3383707)) (node (lf 29140078370853) (lf 117111747322053) (lf 8121032793) (lf 123157516910646))) (node (node (lf 40134926016521) (lf 103916265447573) (lf 103367511432038939215151174) (lf 3244315)) (node (lf 116558702772373) (lf 9150418326558640242840) (lf 68725987057693) (lf 3408215)) (node (lf 4228128799) (lf 34638576148527) (lf 991337) (lf 102265050841116)) (node (lf 89464347826474012186542088) (lf 114912455614661) (lf 2072701) (lf 139650862661696))) (node (node (lf 95118293082253) (lf 105015777091735) (lf 53332287348761) (lf 3178801)) (node (lf 117658348617879) (lf 33539064504365) (lf 139103053717661) (lf 3539301)) (node (lf 14966579351) (lf 105015911309471) (lf 1941613) (lf 117659019165736)) (node (lf 129754989985965) (lf 1679437) (lf 69826438225983) (lf 136353804124246))) (node (node (lf 3288604689) (lf 66524279136281) (lf 136903762043093) (lf 3522875)) (node (lf 7969822190145161576596) (lf 106115557187757) (lf 1144036915530088606) (lf 3539315)) (node (lf 106113677910173) (lf 106115691421873) (lf 974899) (lf 139649520484396)) (node (lf 1450033) (lf 53331750363153) (lf 3187075) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 3691421747) (lf 12544182333624451366932) (lf 3293455)) (node (lf 46731190542357) (lf 136901614297241) (lf 6241869851) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 9298023808194401632412) (lf 195720318353476) (lf 105563317338136)) (node (lf 2751766533) (lf 5839069255) (lf 16712007864) (lf 139650191573046))) (node (node (lf 92919001391241) (lf 12349513876) (lf 103367511432038389123694614) (lf 3440927)) (node (lf 47830433718291) (lf 94905178124558541550665770) (lf 123709890978005) (lf 3539287)) (node (lf 4228112407) (lf 96114251527134608856825886) (lf 8121032745) (lf 117658213859356)) (node (lf 127555698294953) (lf 114912455598217) (lf 68727732019261) (lf 1638472))) (node (node (lf 385055) (lf 12349530262) (lf 53332287332425) (lf 3391797)) (node (lf 1253401) (lf 68723570860077) (lf 9298154428528259072156) (lf 3506535)) (node (lf 18144022470681) (lf 140200551833775) (lf 8389500973) (lf 138549740404776)) (node (lf 1433647) (lf 5167947789) (lf 140203706269886) (lf 136354475212896))) (node (node (lf 11879456905) (lf 31339638497305) (lf 123709622509721) (lf 3408193)) (node (lf 1269787) (lf 103916399665309) (lf 6510321697) (lf 3424633)) (node (lf 123708011454623) (lf 869299194305118384) (lf 1666398940255895602) (lf 116560312827956)) (node (lf 35737416605737) (lf 123709085556881) (lf 3285391) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 3691405331) (lf 990910679573102740) (lf 3211543)) (node (lf 29139004465157) (lf 101716973658265) (lf 14967070875) (lf 3260753)) (node (lf 121508719730837) (lf 35738356244527) (lf 195720318058532) (lf 123155503644696)) (node (lf 30239724216359) (lf 1646665) (lf 136904768684216) (lf 138550948364346))) (node (node (lf 109961364504713) (lf 30239992635415) (lf 118761685827734) (lf 3408169)) (node (lf 47832446984211) (lf 104466222637210) (lf 139103053766813) (lf 3408225)) (node (lf 10805829787) (lf 106115691405471) (lf 7047028777) (lf 138548935098396)) (node (lf 58827831877675) (lf 7969930299079227113608) (lf 139104127525053) (lf 117661971955796))) (node (node (lf 1433759) (lf 31339772813353) (lf 48933972287513) (lf 3522869)) (node (lf 84628054252200188107194376) (lf 68723839311925) (lf 53332690001951) (lf 3244399)) (node (lf 35736342732825) (lf 1581121) (lf 16913375436) (lf 102266124582956)) (node (lf 7449485359) (lf 15906513101) (lf 8523817057) (lf 2064508))) (node (node (lf 14027202705) (lf 66524816023593) (lf 123709622493385) (lf 3178821)) (node (lf 50029725442067) (lf 139100906021021) (lf 123710025212065) (lf 3539321)) (node (lf 123705863938193) (lf 869298094524989600) (lf 8121147447) (lf 136351522422836)) (node (lf 11215841098488869093392) (lf 6107603027) (lf 3457285) (lf 11215841098488869093392)))) (node (node (node (lf 40133852209157) (lf 11363464596172608782356) (lf 990910679573102740) (lf 3473689)) (node (lf 117108525703317) (lf 136902151184553) (lf 68725718605909) (lf 3473749)) (node (lf 8117414157133615939732) (lf 35738356211743) (lf 1612353545167503398) (lf 139648178307096)) (node (lf 1384489) (lf 99135754491495030974873608) (lf 8523833435) (lf 123158187999296))) (node (node (lf 24740957921293) (lf 93696104730989123407855654) (lf 66526426882133) (lf 3309867)) (node (lf 100615985504407) (lf 35738222026805) (lf 139103322218701) (lf 3391845)) (node (lf 10671579287) (lf 140200686117047) (lf 15638003880) (lf 100066832859176)) (node (lf 59927477755949) (lf 8560262142083443753096) (lf 139104060407996) (lf 138552693194836))) (node (node (lf 3288473613) (lf 35737953558553) (lf 66526963769369) (lf 3506487)) (node (lf 88520954912905) (lf 33538661785629) (lf 140202833862875) (lf 3359091)) (node (lf 53328528744465) (lf 4362592305) (lf 8523735087) (lf 117659287601196)) (node (lf 7449600047) (lf 15906611405) (lf 8389599297) (lf 7449600047))) (node (node (lf 1220629) (lf 101717107974313) (lf 119311307448473) (lf 3211591)) (node (lf 10404368998033204142098) (lf 106115557073053) (lf 123709890961617) (lf 3391869)) (node (lf 123708011454617) (lf 4899512325) (lf 974935) (lf 105565330604086)) (node (lf 106114751783081) (lf 6107586579) (lf 3178761) (lf 106114751783081))))) (node (node (node (node (lf 872488965) (lf 797232803100295312) (lf 51133264076869) (lf 3211535)) (node (lf 46732801122323) (lf 136902151184567) (lf 136903761928345) (lf 3490121)) (node (lf 119857371906203) (lf 139100905971869) (lf 1013431976446263456) (lf 92369177608216)) (node (lf 24741763391493) (lf 13691846853) (lf 13872496543862660726840) (lf 1490998))) (node (node (lf 40134926082057) (lf 103366442524820) (lf 103367511432038939215151126) (lf 3277083)) (node (lf 116560313417877) (lf 9150449853405433495704) (lf 68725718556749) (lf 3424599)) (node (lf 6375612447) (lf 34638576148511) (lf 860233) (lf 105563585773596)) (node (lf 89464347826477860678582280) (lf 128106595147973) (lf 8389615725) (lf 116561655005256))) (node (node (lf 112711552966797) (lf 104465954168982) (lf 66526426882121) (lf 3244337)) (node (lf 117659959230615) (lf 33539064504349) (lf 139103053652125) (lf 3359079)) (node (lf 14966841503) (lf 140200551866551) (lf 8389501035) (lf 123156577386536)) (node (lf 1062952877965025420) (lf 5436448837) (lf 17114710238) (lf 138552827412566))) (node (node (lf 9731940489) (lf 35737953542185) (lf 119311441764505) (lf 3211583)) (node (lf 7969822186296669536392) (lf 106115557187741) (lf 1843297) (lf 3252619)) (node (lf 123705863954589) (lf 106115691421857) (lf 1007699) (lf 100067638165556)) (node (lf 26941189365801) (lf 1513254010118275088) (lf 3195139) (lf 26941189365801)))) (node (node (node (lf 4630618117) (lf 3959857203) (lf 12544200349672429617172) (lf 3326223)) (node (lf 29138736029701) (lf 106115288703145) (lf 6107586587) (lf 3260747)) (node (lf 85837127663781805736230924) (lf 9298010295745849426076) (lf 195720318353444) (lf 109961363914776)) (node (lf 29140078338053) (lf 179226167279687) (lf 16711876792) (lf 105565599039546))) (node (node (lf 110511187435657) (lf 12617949332) (lf 122610110881943) (lf 3178785)) (node (lf 30238650343447) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3277149)) (node (lf 6375596055) (lf 96114251522628260181950494) (lf 7047028777) (lf 123155772080156)) (node (lf 1044936280432255112) (lf 128106595131529) (lf 8389501021) (lf 136352864600136))) (node (node (lf 148437157003280) (lf 12752183446) (lf 66526963769429) (lf 3424565)) (node (lf 84628054252200188107210772) (lf 68723570860061) (lf 9298167940976408625308) (lf 3539303)) (node (lf 53328528793629) (lf 140200551833759) (lf 7315497005) (lf 139649252048936)) (node (lf 3288719403) (lf 7315496973) (lf 8523849849) (lf 138553498501216))) (node (node (lf 14026940553) (lf 66524279119913) (lf 136903762043081) (lf 3440961)) (node (lf 32437673631771) (lf 139100906021045) (lf 106389051217826615441096736) (lf 3449251)) (node (lf 106113677893785) (lf 869299194305118368) (lf 8523817079) (lf 117659824472116)) (node (lf 26941055115281) (lf 123709085524113) (lf 3350935) (lf 26941055115281)))) (node (node (node (lf 78582687194285503361908741) (lf 1482805) (lf 120960776315028) (lf 3277079)) (node (lf 46732801187861) (lf 136901614280873) (lf 122060556427418) (lf 3375445)) (node (lf 121508719730829) (lf 35738356244511) (lf 1603340847951675428) (lf 1245208)) (node (lf 3154452519) (lf 40136939708425) (lf 8523849851) (lf 109964048269376))) (node (node (lf 109962438246537) (lf 34638307581975) (lf 1777753) (lf 3424553)) (node (lf 47832447049751) (lf 12617998490) (lf 123709890928845) (lf 3490145)) (node (lf 10805829783) (lf 140200686117051) (lf 66527500509225) (lf 139648446742556)) (node (lf 1342130966160048171) (lf 8560226109437932765320) (lf 16980476124) (lf 123159530176596))) (node (node (lf 11678236816) (lf 31339772813337) (lf 66526426865689) (lf 3359031)) (node (lf 88520954929301) (lf 35738221912093) (lf 52232909938719) (lf 3285391)) (node (lf 53328528777241) (lf 35738356260913) (lf 16913375404) (lf 105564659515436)) (node (lf 3154468903) (lf 14832738501) (lf 8523817025) (lf 2080894))) (node (node (lf 7674638256168252833928) (lf 66524816023577) (lf 136904298930389) (lf 3195205)) (node (lf 50031738724379) (lf 106115557138605) (lf 123710025179345) (lf 3187075)) (node (lf 123708011454621) (lf 1613893) (lf 1040503) (lf 138550545711156)) (node (lf 11215908654132681342992) (lf 5704933395) (lf 3482023) (lf 11215908654132681342992)))) (node (node (node (lf 40134925950981) (lf 11363446580124630417428) (lf 1761367) (lf 3490073)) (node (lf 117110136316053) (lf 136902151184537) (lf 53332555767885) (lf 3490133)) (node (lf 8117414157133615939724) (lf 69823350956087) (lf 1612353544764571686) (lf 92369446043676)) (node (lf 22542605918217) (lf 99135754527523827993837576) (lf 8523833403) (lf 1572928))) (node (node (lf 24740957888517) (lf 93696104730989123407855638) (lf 48934106603545) (lf 3391789)) (node (lf 118208171548823) (lf 35738222026797) (lf 123709890863261) (lf 3424613)) (node (lf 12819095707) (lf 140200686117039) (lf 7449976939) (lf 105564391079976)) (node (lf 90673421238059478307651620) (lf 181426532859980) (lf 139104060407996) (lf 139652204838996))) (node (node (lf 2214731785) (lf 66524816023607) (lf 66526426767385) (lf 3522871)) (node (lf 119309428007061) (lf 68723570810925) (lf 140202833862871) (lf 3391859)) (node (lf 53330676293657) (lf 4362592289) (lf 1648386740300103726) (lf 123156845821996)) (node (lf 12819243183) (lf 14832738445) (lf 8389402689) (lf 12819243183))) (node (node (lf 15944596496403) (lf 101717107974297) (lf 136903762026649) (lf 3227975)) (node (lf 10404369013426501148690) (lf 139101174472877) (lf 123709890896033) (lf 3416479)) (node (lf 123708011454609) (lf 5704884293) (lf 974903) (lf 109963377180726)) (node (lf 106114751766697) (lf 1744981) (lf 3211529) (lf 106114751766697))))) (node (node (node (node (lf 1409359877) (lf 864788446912544912) (lf 12544200349672429731908) (lf 3244303)) (node (lf 15944596496389) (lf 101717107875993) (lf 8265118743802991411352) (lf 3162443)) (node (lf 119859250970779) (lf 139100905906333) (lf 1013430876934635680) (lf 98966247473176)) (node (lf 3020234789) (lf 14228750533) (lf 136904835801273) (lf 136351656640566))) (node (node (lf 9740205143287027277828) (lf 12617973941) (lf 103367511405016791359471638) (lf 3490077)) (node (lf 1237015) (lf 1531963) (lf 68725718556701) (lf 3473751)) (node (lf 2080595991) (lf 69823216705591) (lf 860201) (lf 109961632350236)) (node (lf 89464347826477860678565896) (lf 110514274869385) (lf 8389615709) (lf 117661166649416))) (node (node (lf 94568470151309) (lf 12752191671) (lf 48934106505241) (lf 3309873)) (node (lf 963870386419859607) (lf 68723570860085) (lf 8265136760400524181660) (lf 3408231)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 7315742765) (lf 1376296)) (node (lf 129754989961356) (lf 6241755205) (lf 17114710206) (lf 139652339056726))) (node (node (lf 10805715085) (lf 35737953542169) (lf 123709622509769) (lf 3277119)) (node (lf 7969822190145161576584) (lf 139101174472891) (lf 6510338141) (lf 3375481)) (node (lf 106113677910169) (lf 106115557171361) (lf 1007667) (lf 102266661453876)) (node (lf 35737416622125) (lf 1513262256791060496) (lf 3227907) (lf 35737416622125)))) (node (node (node (lf 2483200005) (lf 3557187603) (lf 121510599237781) (lf 3358995)) (node (lf 46730922074117) (lf 106115288703129) (lf 14967087323) (lf 3293515)) (node (lf 121506840682651) (lf 1564735) (lf 1603340847951675428) (lf 116558433779736)) (node (lf 3557138469) (lf 1638599) (lf 136904768684216) (lf 117660227125306))) (node (node (lf 110512261177481) (lf 1499191) (lf 122060287959238) (lf 3277089)) (node (lf 47830836387863) (lf 104466222637210) (lf 123709890977949) (lf 3318163)) (node (lf 6375858207) (lf 106115691405495) (lf 8121032777) (lf 1277980)) (node (lf 1044936280432255112) (lf 128107132035209) (lf 8389500989) (lf 138551887888456))) (node (node (lf 1302673) (lf 1515577) (lf 53332287332377) (lf 3473717)) (node (lf 84628054252196339615170568) (lf 35738221977645) (lf 1826911) (lf 3195245)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 13429788191944845393964) (lf 98967589650476)) (node (lf 3288719399) (lf 14027432133) (lf 8523849825) (lf 139653010145376))) (node (node (lf 11879587985) (lf 66524279119897) (lf 119311441666201) (lf 3522881)) (node (lf 50029859676187) (lf 103916399599773) (lf 123710025212121) (lf 3473785)) (node (lf 123705863938201) (lf 869299194305052832) (lf 991351) (lf 123157382692916)) (node (lf 35737416605713) (lf 114912656949392) (lf 3416479) (lf 35737416605713)))) (node (node (node (lf 1122313) (lf 93089501971846011145191444) (lf 118761551593620) (lf 3375385)) (node (lf 46732801122309) (lf 136901614280857) (lf 1810525) (lf 3391829)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 7047012391) (lf 136349643374616)) (node (lf 3691323431) (lf 48933166964745) (lf 8389615675) (lf 116561118134336))) (node (node (lf 109962438312073) (lf 65425170161687) (lf 53332287348821) (lf 3457321)) (node (lf 10256777031044749778962) (lf 12752216218) (lf 139103322218709) (lf 3514795)) (node (lf 12819112095) (lf 106115691372719) (lf 136904835670185) (lf 94569274638376)) (node (lf 1417261) (lf 8560262138234951729288) (lf 16980476092) (lf 1736788))) (node (node (lf 1187857) (lf 66524279136309) (lf 66526963769417) (lf 3408183)) (node (lf 119307280507029) (lf 68723839311917) (lf 12913288357932669026334) (lf 3309935)) (node (lf 53330676293661) (lf 35738356260897) (lf 15906472108) (lf 109962706092076)) (node (lf 4228243495) (lf 15906480325) (lf 8523620417) (lf 138555109113976))) (node (node (lf 1812127763) (lf 66524279021593) (lf 123709622493337) (lf 3227973)) (node (lf 32437673615379) (lf 106115557138589) (lf 123710025179297) (lf 3219847)) (node (lf 106113677861009) (lf 5167980613) (lf 8523800663) (lf 139650057355316)) (node (lf 97318524526761) (lf 6107619411) (lf 3514795) (lf 97318524526761)))) (node (node (node (lf 22541666230281) (lf 11363464594523139899412) (lf 48934106587207) (lf 3522841)) (node (lf 117110136348821) (lf 136901614182553) (lf 68725987057749) (lf 3539285)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 13208400242012188098598) (lf 98966515908636)) (node (lf 26940786663433) (lf 99135754527527676485877768) (lf 8255266875) (lf 136352327729216))) (node (node (lf 42334217805837) (lf 93696104703966975552176150) (lf 53332287348809) (lf 3457325)) (node (lf 118209782161559) (lf 35738222026781) (lf 139103322218653) (lf 3457381)) (node (lf 14966579355) (lf 140200686117023) (lf 7315742763) (lf 109962437656616)) (node (lf 90673421238059478307602444) (lf 1794253) (lf 2089087) (lf 123159664394326))) (node (node (lf 3288473609) (lf 31339772715033) (lf 123709622509781) (lf 3359035)) (node (lf 6789122479188201341064) (lf 68723570810909) (lf 140202833862815) (lf 3424627)) (node (lf 87046201075363972919820304) (lf 96716463925156082222497824) (lf 1958062) (lf 1409068)) (node (lf 16040468655) (lf 8707854109071898083468) (lf 8120967233) (lf 16040468655))) (node (node (lf 29138736029715) (lf 136901614297269) (lf 136904298930377) (lf 3342663)) (node (lf 102815008792731) (lf 139101174472861) (lf 1013431976714764496) (lf 3441021)) (node (lf 7084274890716363292816) (lf 5704818693) (lf 7986667575) (lf 116560447045686)) (node (lf 97318390276241) (lf 48933972369477) (lf 3227913) (lf 97318390276241))))) (node (node (node (node (lf 2483101701) (lf 864788446912512144) (lf 12544200349672429731860) (lf 3260687)) (node (lf 29139004497941) (lf 136901614297257) (lf 1794139) (lf 3195211)) (node (lf 1286173) (lf 7084401006900703232156) (lf 7315726405) (lf 100065759117336)) (node (lf 3557105701) (lf 1630279) (lf 16712007896) (lf 138550679928886))) (node (node (lf 9740205152083120300036) (lf 103366442524820) (lf 103367511432038939215052822) (lf 3522845)) (node (lf 30238247673875) (lf 94902964506261946789871642) (lf 105181121531399715726917660) (lf 3490135)) (node (lf 4228112411) (lf 69823216672799) (lf 8121032777) (lf 116558702215196)) (node (lf 101166882300040) (lf 128107132035271) (lf 68727732019293) (lf 123158724870216))) (node (node (lf 112161729937549) (lf 104465954168982) (lf 66526426882073) (lf 3375413)) (node (lf 117659959279767) (lf 33539064438813) (lf 9298167940976811344028) (lf 3457383)) (node (lf 1318945) (lf 140200551866527) (lf 8389501005) (lf 136350717116456)) (node (lf 1062952877965025420) (lf 7315497029) (lf 17114579134) (lf 1835104))) (node (node (lf 10805715081) (lf 66524816023605) (lf 136904298930391) (lf 3375425)) (node (lf 7969822190145161560200) (lf 103916399665325) (lf 53332690051105) (lf 3408249)) (node (lf 123705863954585) (lf 106115557105825) (lf 679987) (lf 105565196386356)) (node (lf 35737416622121) (lf 123709085556937) (lf 3252619) (lf 35737416622121)))) (node (node (node (lf 4630683653) (lf 3959873587) (lf 120960776315076) (lf 3522835)) (node (lf 46732801155093) (lf 136902151184565) (lf 14832853147) (lf 3178833)) (node (lf 103914654638229) (lf 35738356244535) (lf 195720049623076) (lf 117657945423896)) (node (lf 3557072901) (lf 1753287) (lf 136904768684216) (lf 1523770))) (node (node (lf 110512261243017) (lf 34638441930791) (lf 122060287959190) (lf 3375401)) (node (lf 47832447000599) (lf 12752224443) (lf 139103053766869) (lf 3342687)) (node (lf 86441664369572614550798358) (lf 106115691405487) (lf 8121032745) (lf 136349911810076)) (node (lf 32438747504683) (lf 8560262142083443769540) (lf 14020088513050138345532) (lf 139651399532616))) (node (node (lf 1433745) (lf 35737953558581) (lf 66526426865737) (lf 3506485)) (node (lf 84628054252200188107210760) (lf 35738221977629) (lf 69825498701911) (lf 3162479)) (node (lf 18143888220177) (lf 9371810785588483047582) (lf 139104127393965) (lf 100067101294636)) (node (lf 4228259887) (lf 14832771277) (lf 8523849793) (lf 2031736))) (node (node (lf 14027071633) (lf 35737953443865) (lf 136903762043033) (lf 3547567)) (node (lf 32437539397651) (lf 139100906021037) (lf 123710025212113) (lf 3506553)) (node (lf 106113677893777) (lf 869299194036617376) (lf 8121147479) (lf 1474612)) (node (lf 35737416572945) (lf 5839167571) (lf 3449251) (lf 35737416572945)))) (node (node (node (lf 22541666164741) (lf 11363464596172608782372) (lf 120960574849172) (lf 3408153)) (node (lf 99516339658901) (lf 106115288604825) (lf 53332555817045) (lf 3424597)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 1612353545167503430) (lf 138548666662936)) (node (lf 3691372583) (lf 99135754527527676485877828) (lf 8523833451) (lf 117660629778496))) (node (node (lf 1155085) (lf 93694038668630720082395158) (lf 48934106603593) (lf 3522857)) (node (lf 10256777044239291965458) (lf 1548349) (lf 123709890928797) (lf 3375461)) (node (lf 14966595743) (lf 106115691372703) (lf 16644907176) (lf 98967321215016)) (node (lf 59926672416805) (lf 8560262142083443769480) (lf 16980345020) (lf 136353669906516))) (node (node (lf 1140957193) (lf 35737953558569) (lf 53332287234073) (lf 3473719)) (node (lf 88520954929289) (lf 68723839311901) (lf 123710025195735) (lf 3482023)) (node (lf 35736342700049) (lf 4362592317) (lf 1957999) (lf 116559775957036)) (node (lf 7449468967) (lf 13758931085) (lf 8389599329) (lf 139654889193596))) (node (node (lf 82814444134824463330082835) (lf 106115288719541) (lf 136903762026697) (lf 3162439)) (node (lf 50031738740763) (lf 139101174472885) (lf 123710025113761) (lf 3375485)) (node (lf 123705863905425) (lf 5704851525) (lf 8523800631) (lf 102266795671606)) (node (lf 106114751783085) (lf 5839151123) (lf 3547567) (lf 106114751783085)))) (node (node (node (lf 40133852274697) (lf 11363464596172608667668) (lf 48934106488855) (lf 3195163)) (node (lf 98966516727957) (lf 7084382990303170461848) (lf 53332555767837) (lf 3359063)) (node (lf 2214846487) (lf 69823350956063) (lf 1908841) (lf 100066027552796)) (node (lf 89464347826477860678582308) (lf 99135754527527676485861384) (lf 8255135803) (lf 138551351017536))) (node (node (lf 9887797112474236461060) (lf 93696104730989123407757334) (lf 66526963769431) (lf 3522861)) (node (lf 100066162573463) (lf 68723839311931) (lf 139103053717709) (lf 3506533)) (node (lf 12819095703) (lf 105015911309487) (lf 7449960491) (lf 116559507521576)) (node (lf 103365905588364) (lf 1786060) (lf 8523735103) (lf 1753174))) (node (node (lf 5435957257) (lf 66524279136297) (lf 119311441764553) (lf 3391803)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 140202699612375) (lf 3506547)) (node (lf 87046201075363972919787536) (lf 106115691421881) (lf 974931) (lf 138550008840236)) (node (lf 16040583343) (lf 1712209) (lf 3162371) (lf 16040583343))) (node (node (lf 46730922074131) (lf 106115288719529) (lf 123709622395033) (lf 3408201)) (node (lf 120409073885339) (lf 103915996946589) (lf 1013431976714764448) (lf 3473789)) (node (lf 8264866511433774596240) (lf 11953868503918762827780) (lf 2039929) (lf 117659958689846)) (node (lf 106114751766673) (lf 51132995624981) (lf 3178765) (lf 106114751766673))))))
set_option maxRecDepth 524288 in
private def p2296178 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12544b5864b0c9e1bac35a86fd0d36101c2b185490b5d25b6052842e929309b432486fb0dce114c047864f0d6a1a6c203855f0b06147c232894892d70b6c24a8219043e204c2b085670412060420386930e021a7c2e5878f0f061d143e9832d04fe171c12384cd09b6029446e87be9293140c0a3808f0c92193c37d86b50c2e1a6c4a4840b002a0dcc1dc496984160b1410e45df8de6177c00046758dc619d24b3c0c701c9259605284248bfb1b8c2fe487f84fe21fa4b1c57b0f1103660fd83688063019c06c803092c3119c217495f843220bc203495d889a023c4ab422b85ce08aa4adc27d048d256629288f31236142a4abc0d112ab20d410c495384160ae410c4951841208f24a7c2c304312536257849292970bd4111494984da023c06843ab875600c24a3c5650b5e1874285494587de10dc1bb8409110614224a1c49d080d199e12c830f041e0d74333892e9283158c20348e78412239a49fc0ab127b029c400493b830e24e6104821a90270b14409493784ca087a49ac3770a1124ce10d887d8ace101a31ac87d0c69234e2d788d3080d24c6233858a925f02bc2be823a855b03f4156492d8712146a37fc1ff03ee014a35ec5090c3b1bfc35e45f78bee1872301c60300950856105818704d20854495c83501a124a614d880e924f0a74407492584d6160a477c8ef0b0504f609e8104912b225431a45f38be618d2491c80d0b052486372858290cf15bc1f7858310ce101a319c6eb0c651ae614582248bdb1ae42f686e70b06157c28788830811247e24a840a8d131a241dd46b98d72143a48ec6350dae1862419c8330d29246e43c863089cf139c0654919889a056c06549178126245624f891188922442489c37710e124461bb840a921f02f4123490d8536242e237858a9213114401180d0920f0a24482c4810b15240e0478408920315b422788ff8a4e160a06bc0d7034d1a2e0c181a48bd30eec2f4868a91fb064419082388c371ad430d48fb8582082c41248f9817a092247bc57b032a08e247ac51f0a1123ce2928195033d23c60ca852b034123be3f48216883312d4239841891db023c10f48eb8e021a7a474c32d0561239e16d821691cb05d4100829706dd238e16f82248657012c19586658c0e1b4c3324137826e01b4029468580da077402945e18bc21a141dd48e184160ae410b48df8a76142246ec3ef0845236e1cd805f072d236604784510432159c20448d78b360aa246ac7fb042d234e37e86978dd61a5a1a0c577064a08ea19fc33f00a603f41a082b0867f0cfc15748d1837a15042d9462589ba171a2fac5f50c49233e29a8808919b0aec3c848cb8606089a0a2c0fd028923261a2834700a5231e2eb87c68663136c2e3432f865e0cc20fac1f500a5231626088c385e216da460c053117f0d141574875853a21d245ec4bd0b6d22ee25e88b9860616da3f0c5350fc122de44c8384916b0f9c28248b3898222c617e85b6915f0b3415c8750915b0cec19e805291570cb412348a9905e1022453c343048d229616682d10ebd228e417821c9143120c44fc29b0b152276180822a9137150424a85b291330f541e985b2912f11f42c348958be61bb2449c6ed0ff2222a448c5dd0f8d223e19c82468dff1b5c37f488d9072086a445c5210a1d222619c85c4910f086c442c7fb0a1d0cc6198805291071af436b86989103076c09a805290ff0cd4121487d8be61932313c5f70c4d18f636b863c8fd71fac35c487b83f2014a43cc6fb0d7121de17b822490eb120c2c84873887221c61f7840890df0b7425285ae8c23184430fc6f50c3d18ee37d863a90db1d740fd879a90d71f9c334486985e60892433c7f30dcd2196180822490c711dc2c8c5350b211f8623e87e08d771bac35d486185ee16da42fc09b0831217623f817901c9038e04d847901c511b6241846d0f81216e13e858a90b30a542c54805861e201242bc8030c5d215609e810290a70f4c1c1485188c2162a206c40d0b6d213e32987010c291a1e02583bb0c061bd4343484d848a092409f80c0909712dc20948498fea16da423c4731085211626085b6908712d420946b38d6a1aca420c09b107f0bdc113465b8bee196a374c6eb0dd120f640386e4907703fc24946a3898216ea25dc6eb0d4512b625d84ad077d20e62fb8650906f033441ac64910671bec30b48318672171a417c8150c9d20b621c87a490570a6c2c448298db215a2013c04b004e180437985f8904f0274115460b8af614622f5c04b0bd6182a412c181042d208e0c68216904319442c185f70de1207e0c38216903b0fbc2b4481b88de1e9240cc20b0b5e086440bc5ef0df920562fa869a9027082c10c46f98df61be2408c289101f11ec2c5480d90061b92405c27d0b1120261498588900f1c0436148058af6095c0f4819506ba08e4333c66710071c0432948018002012c2f186f50c05179e00085e58bce17923ffc2170ffb142c3fdc64d0ff31b5c35e47f784120862336c5f70cd91fd625784bf077d1fce37d86948fe30134027834c8fdf00041dd85e50dc61a223f6c2f70b6917be2f7864a8fd71bec37347e98dce1f9e37d86488c83012c0f886010de619023f2c17102c6014a3f1c2f902e60db23f0c2930b191f7e0ca85188fbb15f4057844108491f6e25884c3077d1f66211856704751c1612782590e09) (ReplayFast.packedGroup 6 0x26e631a81a4936f19ec369838b0436145c18fc6810c990c7618e831f0be126d6292850a93670f8c2f0868e9363056c0a8872a935f0fbc2268919084618564758614935b1134044849f080d26ae43c850e93530adc2dd49a784fa08924d2c1dd0ab9268e2e181df0b8d268618180a0933f15ec0ca85250a35139e05783ef089a191c32788eb0c36205434d84e7080d2676298899b86ee143a4ccc6d70435265e00e815901a1265612e80d10196007449f43f987f218124c9c1eb007206f24c8c4670b0d26360478218930311ac2c346198c521862440c1b10fdd21f614f858a90cf064449f4829861a171a402c1af10011c06147858a8df7061428546f5830a2562379c79b051e1dba375c25704b21c0a371c04d04051b860c281a48dbf15dc11c46dd8272031a36dc2090d8e086436bc7e70ca91b4e10685e68d9f0d0c15742ad85c207dc0ff832f055a014a366c1870e351b1e104823a8d6b082411c46ad841e201234dc57d0d350eee35683ba80971ab402546918da61a4233dc6e30cf5000637a80008d4f1bd436646738dea19ca300c6f30c0119de37986ce8cdf1bcc33b40778cde01da31bc66f0c6d18fe337863e8c1b1bac30646098df6182232fc6fb0cbd1a3635a86a68d071ad434140138dae004a340c6d70d8d18a636b86808c0b1c0430245698dbe15a2307c6e10ad1183636e85688c131b6c2b443bb8d1a0eea097c629025d01de30780768c0b183403b404b8c12012a300c601009517c6302804a802717c4009481d8872219a402c2bb10091a6e21d869a8fc714842854341841e0d02387c33906dd1bb626d84fe8d370fbc05784228c0f184c2f1c607009500062f180008cc306540d0465d814a10c2324c6ed0ff2144a312c66f0cc11886380865c8bcb01b4440453389b2171a283c5330b05132640984c78c8e070e3808828833703e400085e50c41028e051875d03360fec2d087e3098e1e6c31285a107f6131c28381c309e2171c4bf41c38b420fec4c0850703862634263849506de093413f897f0d2a13241e7870f0f1e1c4c3a2820b011e08644b786510c9e160c35a85330d361ea4203864907de1efa387c4330872114c28184db0e1d1a5624685c68ca31bc4373866f0df6194434a83db90fa08620e1c2e1103a13241ec83db038526062d083fb13020a04283836e918f0a1412246c38e021b0c28b47e38336231c3cd87e30c4b07dc0ff811300a6172c31287d2931f0a041b547e38fc6141e19c897e895b00bc073433f85da0cfa0cdc8c7033612b43c184950f521cb42278506931b0b74162872093170b141db498986661f4a4c2c333055d25ee1bb8401080925261c384308c57012c30086f30c55199619486650095181e3698606822b04541ed80469183082447b481d891e0ac236cc56f0ae21dfa34fc7010db220720cdc78301461d740cd879a8c9716b4285450785ba024c283464988ca2612283c20904aa15c410c86490c96193c37d86eb0d6a1b9c37e869b0b06101c20585630a0e16ba329c29706e10ede10482550ae214bc0c388ee8337172c2eb87d30f8e25ec2d085d70b961f4c3e38989041209542b88391092a25243df83ef076e11fc389808f015e101c34986950d361c0437d86b50ca61a7c30b864f125e08f446e80cb019a086c0ea812d000e066c02d8026876f16841fd85d70b9625243df87d30f8e262424a898b0e26260428184cd09ba0edc049872d05f22304015804103fe01ca460c8ad00a607dc1b643b793161c4c1f7820904aa15c443384070a3e1a4c34d87010d6a1a7c32784210432204c1c382b70f1e0edc01588c093170fbc12a8571011e02bc43384070a3e1a4c34a87010df61a7c30b8425019a0e1c00a83b69293175c3e385cb0fa6082412a849509b611944c2817902e61c4c396808f12920b7410c498987f610cc21c84530f7e1c4c4c0898492f713bc4bd4987843618d40cf44018802143a4c1c3ef080d26060b58179098d028e051897f8b961f4a4b5c13f00a50f4e1e983cf075d044e19b833500a5028e4b588c70226028c3cd897d0f061d14104857105b612540c088250c8e193c38086b50d3e1a6c389817913061ea423f89850f7e0fbc4bf83eb115a26024c2c4db12f6140a4c1c533089e23ba4c0c209104a193c35a869b0c8e1c0434f81810ae2125423f897f09de171a4bfc503099a136c3df8439084223bc20283870a3e0dcc1d7497d84aa09ac39c4979928e1ffa4bbc2091049217626d842c8147231c42e879b07f6084c19c828102f20dac1b785c70b8a13bc27681dd12f201a40738111014521764b587128227231c4b5811310ba1c2419c827f0b8e13c426e836f11cb080443d485d850a1e6c0bc833911ca0dbc0fc85c709de13b44bc44fb86920d2c0294113918e25ac08987130f3613bc27c84fb036a1684109885d0f360a5c4bb8975809a00a44b3485d89f213ec14b885d040200a4472837101ce0ccc088830a90bb0a5c1e784fb12ea0fb40fc802f10ba02ec029497b87d625da089c96b0e26231c0da879b02f2044c10081f912f213b44bb49798a06137402941138b42084c0bc829706de0dc4199830b022625d4014807292ef22b42e34975852e22b41b749738402014a265c3ef0849131e26583bd098d25c605c824692d71e6c4b588c692df15842af895e92d709b4047845305b6)) (q (ReplayFast.packedGroup 6 0xdc41b4833b15692c261f784a50112234a583c5c7160b29842e14b0393b2091c581855d0b852c0e2c58aeb885609224ecc97306960304124497392b628c42e3470f8a2e109c2ab89d88d9315ec1c480af0d92145a0a0c339048e171c3878aeb156a05041b7470f8b16091c19c85c709ea13744b9870e95d70ce4581804f00a207e457541418402014c0a082429607157444446bd8d7a16ba580c2db031a087257fc2e30f1d2bf62da85b707b22bee53683be90a7214c20a42478692091209cc247027223a257cc32d04892bde03c822895eb0c0c11245118dfa1aec2884af386fa009a578c32d06d11c16382870695cf1e6c132876e95cb2b94573877895cb09945724aef8a6a09342c44aed8f06094c3b74aeb82fe0dba574c44d08761ef2573c76704a61c221c2c385075d2b96382876295c7178c311868701f21674155413982720302570c08b0032034256fc45d10852b7601980e495b72b6c39d82650e052b6e13182690e112b6656b873b049e1ce256bc26304a21de256ac4a5140d2a0e228853115052b4e2ed87d095a30b74167879e959f117425a8a26959b0b1c1554acb83021ce2564c2090ae223ba563c09310392b162b08ab0948b29142074ac3817a118c2184ac1897212ac1df4abf833e22542c14abd957a2aea2f6c377089e17b255ec2b71091177e2ef867106fd2aee25a8ab98826103c03c8373110a087a55bc1d1039a1462289c1870a252ad60b7816100a5045608a81188ca705ac3294ab386720dac1b48a850d0929b6246869514da170a558c7e30fd71fac2c14aaf955e160a41ec83d0a392abe3738aad90f2284a555c4610b192aa62308412954f14d41c64aa5840207e414c88ad06d604de09b85c6906f10ec0578209011e20dc4c64aa38a6a161a550c389084d20060c88800951f200c403823d0a3602944a446a58af602bc22283890d4a10942b3823d1452146a352c57b151e1a9254fca1d0c052a762b38424817f118405f4a9b8a861fba54cc57b015e0e242654a9790f2142203fc07f011a000254ac4730b160a7c04e884a9527220c49a4a918af6065447883930a352a3e340851a951b1a0434c4a15899a2852545c07910952a26132808702a224ac49b4a87926e085c04586d2950b04cc12345bb82de058408985ba95070ddc35f4a818b8e10ac1234a0b94160e7a2c8c46b0b2123d61b988f4948b0dcc2844a17948a09f450b4a7f85e6275a364c6c9084d29f629287de8bff0a0c501833902c216ee37f8368817f10c405f842c8b33153c2dd40bf828202fa01fc6010bfe00fa2cbc5970b3129ee1f784208b3316643434a338a1e00545194a79895e104a53bc3010b692426047890894eb15044dac187136929ce4aa80ca903f082440f4a7187b216da537ca01140d29b619d855c940312542db487b853229ac500811302c221ec1b44a6b82de08041b849cf85ee273a534c3ef080e1084533c7f30d41299625883be94c711cc2c34a6183be157252fc08f0db529760f486f494b7220c2024a59831a087a52bc373081d211e11088468d7f023c35f4a55905e23b2529c4730b1518562118615019529460a980ca94370e2450d46c98d1a1b22527c29512092936335835c923b14c401181a5123a033a429c8530825292e44c8382942b28542e14a49896a16da523c2b5055e0b8c081460d8c1a1bf2522c2d1057e1d9250bc2bf142d290e0ad826512b929063c582cb13ea0b243918a090ea528fe230842c947b157c1f783f30a3628ee000867907150046045800701a2185c3f387f30436004448148a9831e086a003c007001222a251cc209063608ea51bc46710b928d6173822491b31f9c3f988d894670dcc1d84a318282030235fc2690d7d22a6454821a8d7f061c35f4a2f8506162a516c133017d28ae04c841294531a0432b4a278706103a042c017010a03424a7c087129d28962a286fa944709ec12443f587ea0fdc3f744d38d12134c2f84a21815a02a44004a1f82260dba50ec2110001286e295857b032a095c28d86cb0d92196c34688f70ace108250cc28f13fd285e15b82d1044a1d9250ac5570a2d284e2a486fa9423102441980cc941f11f428246ed88ce1bb24ffc2f313fd21c621d8870941b09f41144a0b8c521a62504c2ff134d281e21d8982940b03ac0a4810894070a0c19c836a94030a0c089836a928711344a1432386460c842f849ff86d60dc40ff88ac93fb005c06649fb83ae07440cf48fd841e23f24f4c20f015627a24f7c4db13dd27e643c89f786fa062428749f5857e0b143b349f3841e23da322c04b0c8a07ca4f8c3f1080927be23284fe8d17179c00b868a90cf08e4433823a93db055c2f8467b8cf60e2c28d49eb802e06240d249e9864608ea4f3c27713cb0ce412249e383d606924f0c01d029e03424efc54f077d23762b788dc93bb082c4c649db8ae21d8a4ecc4cd0b85275e13b822493ab00740ab80d093a7041c05045e9939a17a24e8c19f000e068a4e7c277044d273620383c5081117a62f486ab094d18ae047895282bb18ac0ae49cb87e6070a4e4c8850439271e17d89be938b0294186895a892f0fc424b8406840f014402682068d7f143c36086bf1072205410d85671205270e0de81bb007e06c42f085fe93830a0c4dfc37106d60cdc37f49bd85061622484c8ed106a24224ddc3050e59) (q (ReplayFast.packedGroup 6 0xae44fa879e95a31d4c14c828715a22dce15b8a710b6e299457d82cf16e315ec3bc4afb8af61c7a4b1c57b0e9d1d863b082db0fad1d4e3a98afb12c61e3c1628b658af61e1a4b1c0c904261d4c14f857316ca0ccc4b1475395f60a0c50b8b71114a1e7c16d8752942f1e3c50b82b90f3d2dc657d828315a303fc391cad10e620b443914b698d2a0efa57dc2b70192084c5b4829f14e216dc57d8b6f8ae61f4a5b4c57305062da45b6c2b70f4229c42db83bf0d2a12c41a18b6b8e460b0c3c74b69856e15cc16682b90f1e2da4367876096d315cc15c878f059e2d9c1a180ff0e652d9e15c878f16cb0adc1574919811e099448c4a4b9496103a549c45115252d8e22684510f4d2a4e549890295530a1c428488788c21584554840f00f20dcc4434b618f4a2a0c3d84b5f905e086a5adcb5b0f512d7656085b68c2301d407c8611016d15d62ba87be96b72a0c3da46358ac218d40d24b598baa1f1a481c37712051636143858c935726ac3734b5784c224ba5aac2e505612d4e0578a5e96a30e242104b1f830e2c7a5a7c10702052d3604b894a969709ec1144b498302087a5a3c27b044d2d160c981a296870bac11345fd804a17f42f84b41832a08da36fc20f0dbd2cfe17285b49353087c24a89a88c93113c1bb86490b052ca61288958964f061c12881a09183094446047e38fc61932586c1510ccd283e175820692ef09444bb4a09851e08924dbc211014e08f241dc187136a1fee3fd88e08bcb061c46a89b4869f12c441d424f85c629ac1978704847f08241278216840f0a4c11241fd8e8a14bc3e741f58252032a07fc2ed01fe1b3c0fe81f5038b1e6c2e787d281ff0bb459381c501fd07d61768b27038b0ab40df40ff81fe0bb45938b0d037e179410381f5038a03f44db42078e8a0bb459482af033203fc1768b2703c2179410381c50a820f6408e879b0f06025c11f8b3912b1081e07f81fd05da2c9c0e285e503320f641e8879b0f06081c389834f0bb21f3c50487c70dda283c3df8b3d95ce1ea2504c5a115a503fe07f83be90af215c479423f84e2098c12b87cf0ede28243c14237847e158411b4b3b95061dea41ac83501952b5e56b876704ae1d8a57cc28315f107f607f81fd13be1f424dbc3d902350c762b98263034a27ac00e89b7063907f659382ed038907d60df81fd03e92ce63a281870edd2cde3e88b358bb21e6a599c7cf166325fc3e843538afa0d4a597c38f07612cb656987c6965708244974b29964e0bb40df4b2781fe010c1df434f83b60d3a592c5250e892c8e2e687c6869f0ab41a74b218a621ea2538ca710b691b7e19286de81ff0bb407f82b2963f2b1410d4b1d811e101a01ac03500e51f8e3fc87e2911b22343784b0184162c0236ac04b0da90dd62a4837492d31bc4373883912671fcc499481785b615240c6859512d2205c2d74b1b896216da4b5c37106d6076c034896a9633178c30980b6950f0b4454347eb8fd61bea526c84f047518ce3198a4c8dc314c43704a9184a2061c104857b032a08f432a865710f217cc3408a910a1d2c5e2928b16947315dc51c4b178af6065449d831f0a352c5624f809307de10d44af4b13895e16ca588c04f0ab9056600f815894bf094c52f481f84a2207a4a7c26d129d18ae132862a8d170974345486784ba219a548c52b1521056622b81588d93111436445bb85f216ea3ecc57d0fb11f7e2bd87de800f0254003499984a62662577c24f15dd1b0e2bc86c2961f09fc57c49d984fe2762484c26912112a261678a888bff0be42ff4b0d85da0aba564c255159120de1298836953310dc54c4a8586962a1249dc2511275253e105894e93ab09bc4ea4ae784ba2b9a520c5231269285e50b8a4091bb10e446e4b0393be1d7254fc01d002e2a7a4ccc209011e266411e460f925e196c3074afd892a1012546c48d09c118d631a821688130fbc1c4843706ee146c546840887c3070c35b415987c205641ce86198c32033a1a9c525032a082412881870a1e1adc3608803100e20e431b823d0d6a146410b819f034202cc0ec8353058a01743324aef85720c3c36d4a51815e1104528461d8c3a16ba573c1950a561a92539c44514e52b961e683ec952f148c2854a0b87121b0a4ecc70514d6044a496c5390b1104e6196813890f7282c202413985ca04e2434c2fd10f5036617d80d88e131c24129826d0f091c263b882610ec51c161b4836b03f22ad237bc25304d21ce235ec089122915a63c182590f351396291892c8943092409f8244845f2b943828708828308bc389824d0fa2128457e814105ee2bb2250c24d0e261e6c573825916061e0a117c9d9045e1e6c1fac5db0f8d08be126822f161e1c4a117c9d90e26093457788090e0205043e387a90a3e2c34434878f0eba16542a482c9045e1efc23087b5093a0dd61bb86bc845f0934586878f10d21d7416485490f06083c2ca857b0e0210cc404851f071202bc2b484e50a120dd41bc83f5044a06c417a872d094216bc37b8621100e0aa4117851a89cb1adc35d88eb0dfa109c27285ae93b31c4c1268aef13b22c444048701126205043d4851f086611cc3df878310d21ed454c875d06ee1a842a48a9696232764389824d161f050457649d98e262b9c126871312621e6c12c89d90f052c3616f8333161915a6212868d0ad12c3655283689617) (ReplayFast.packedGroup 6 0x5fa3cbca71077d1e563c085db0f0d1e4e0ba816500a51e2628183a707191d8605e88aa8ea7137c2e1474b85de16d239ec72d0eba12c44ef406d80da2dd239dc91b133901b603687ce8e6713ec463406d80da2582393c30d0aae13342e4406d80da0a24485443d887a10d422487a4887b1ec421e87a28e4b00ac029406d80da1c4a390c5db0fad1c462ea87108def17643e846cd860a1f942aa83d10a0118d65b582cf05721c82308c1250c2116162ed87808ac3176c3de455f8a5a1ea2274c34304950e061c083be867f15bc3df406d8ada01b43e7421b9622014a053c9030f5101b62b980a70b16086c0368585067e24c43cc857b0e661e0219fc573019213a4134833e89d3029c2c5857300da16145bd821b0f2e2ddc27482b70e4e2e2c3a9855f0ac21f344c644e98672280c27a85c680db086c053858b0ae603240368269067e2dbc0a0873b0e661bda19fc7c502822df2036c33f00da086c053858b0866258442886350d9a1ccc5b284e917111b363cf84e90f2918d62b987d70f7613a6047849d12dd0cfe03680a70b1603242af8b6f067e050427486cd12c2214431a864f102a1c944818b888e4b0ce444485c7085621fc2ae46cd89d22dbc064833f0282029c036821b0abe1e5c42887950f9a18d2274cb6f01920cfc0a080a70b1214d4036821b0b1610cc3c986cd0e490cfe5b780a70b1613a419f82690dee1ccc5be433f910e0cfa399c33915010cfe2748b6f00da029c2c584330d9a0cfc23587258f4615ec047896f0ef6127c0bf82fd0e490cfe053858b0d9a13a403684331716023c4b7833f093e0bf45c146cd88ee11845bf44e980da086c053858b086603242b08adb0e761e5c428846b0f2a1e4c047802312de13a44ae406d80da15cc053821b0d9a0adc39e817f056e029c10d85730d9a1cf43998b648e7b0adc5b886cf142d1cce162878f066617144d283688d9b0adc3d087d70ec20b742bd87330f1216ee2dd89c080db0adc10d80a70b1616242b980c90b6a29c42db85410d9a217403682690e7a1d2c0a086f706722da23a5c5730abe220a39ec74b02821cf42358b7c8e971ebc29a874a80db15cc10d885d0d9a0adc2da85410b6e29c427180a70b12147c2af806d110e220c53684c510d22a4c5c448838f7629044418902910f0e44053892c90bb2db45b846cd856e086c053858b01921184422879717060b0c3c7813916ed01b615b85730b6e29c4271821b014e1624036833f0a6a1e4c3d78a6d0af613144ec877a867f16dc24a80a70b1610cc2c4833f08d614e219fc55f0ac22e2c5be808f080e061c5af406d814e162c23b806c82ff2acc444406d8ae61ebc10d8793056e029c2c580c908c21b3419c8a0306d22a14036817f108a1eb416282db0f1e0cfc3aa47cd905e240a10dc0a70b16086c3e3846712c11d4e5c387a708ce2dfa393c46114a62dea2c2c7cd08ce1f1211ac7b3097a1c9a10dcad30436029c2c48535046a16143d482650abe18d4327881512061ed231ac561131a08645ca82168b0b029c2c584e30b12086c29a80c9046a12145b782d105721e3c2c28b6506862a022c2c63516de0adc11a80a70b1610cc2af85b50b6e150424a8585163a1a643fc8a408b0b0ae43c78585171118d615c878f06a22dbc16880a70b12086c29a87ad16e616161a18b66846b029c2c5846112c1086e05385890a720994053858b0866162428f855f0ac211ac23b8b8b16fa023c2ed81870436193c32688150ff2101c24a8ad083db04a406740a78abe1584126875316de221c1438635011e26343278815014e250c0f68585110e0a1c31a855f011e15843a9824d131a193c40a80a7128608d2053c887050e2dbc05381ed12c616162c2885c92c7221c14380a7046b2ddc4c88b8c83db14d44b18586814f221c143824d0ea60a642b086350abe023c226895f092a2e5c5b285b716e2157c2b0898d0c9e20544d68afb060a023c2268497139a186c2f7866b0c8e188448c815b120615843bd87250eaa02ac11a80a705e20d743c781e503da2b8a5cbc53513022dda5cac087031a1c9c3ab8b93860a2e465388a650b6d2e3e17e872c971b15ec3c0496388d611f44b14b8b8af21ec25c3c46b08fa2dea443c0c904262e1c14f8351110d2e262bd877c970f221c5c38744920711444814b8796de2e1c1fa8b8512c12e1e5b78753049a18d42b0898d0c9e20542af89610fa217942a085b3092a2c7422687c7170b136c1988b818b860d242ae46358c6a1ed2568c1870a1615042d98ad08c6b18d4443cb7505061e6a3cbc5790f2d18d6443863506a22dbc0648213053e176c5c04b838af21ca25c0c96104821f1a5bfc5790f4918d631a8887850e2dd2366c77b0afa1e9231ac753049a1f44366843308ee084c3a28b390f522c8431a46cd92c2161c28f87d1049a032410986cd1672193444387f90982143c1b9809f08292a262578a4a92c315e43df4635804618d454481e90e5a27d43ae424189b60cc4120896096fb15e43a04b7b8af21ef25bcc4b514951b363a9824d0ac21b325bbc7830afa1efa5bac57b0f052b462bc87c28d9b086410b80870d9921761c6857b0f0221742bc877e92c71ef42be87808d9b258c36689f5860a21124b1c18d030e1cd23e2c5790f891d4e3a98287053227d45b882cd12c527d63a98299050e084c5b98ad10f1e)))) (q (q (ReplayFast.packedGroup 6 0x1b822bac5750f6d212e04388468f470d443b7806d0f460c5449882870ef9211e495821e8f5f11cc5bc468f87ae105a1f2c6010d1e0f922b9c5730f4e15cc22087a48bab02bc40188eb0ba91cc61a885688e2b1ed4388c3150aee1e0a369c0870db5175654e892e8b9f17543a1457388ae11143de44c780da29d436984c686371f3c38985bd06a21c544b2831a8037006c568431b8b9e1c4438985730ede20443a2835115ae16f43d78715030e149418d8847059e2dbc39880991095211e292818710862aec3c34843903e1b5c460431b86362af43c345738ae601b43dbc3150f6915ce38885730ed11c5624087ae8e2315cc54887110e2a1edc1a88a990b7a0d443d7809b10851c4614a870d0e220a542e78717096a211c2db4a918ae616f41a8871315221edc04d87af08ea210e2e788430fa92b9e23d885895232a443894a9988ea1e8a548c351120a1e8a2b9c573062a1f3a543c5470a1101d609280751631293613782650e6d096612c8a4d0ef5192629686488fd715b43f54a7d8af629f2443c435110d25762be895c8d9b12f4366460f8afa183a435c2cd10d51fae29287ea94eb0994543400380ae000a3e2c13f0f89297e131883a8db701b436d48ef80da23ba527c293162125be2be896e947b15f45a94a39857a2c32506c187165126860368aee933314ac54844098af210224c6c06d1331244e0368a5e8c0715e430144e58af213923b0c2810ec1236617a82248d8f01b436346b580da1ad244bc2f70d7120be1468b4c87af0f5c1c147e18052069a3bdc1510112032a2f4c5630bd11a8616b872d05aa0afc3ae80ff0f1d10de21b87f7105e244a18acb5916d21f8418a86a10ef6264429a87a88ef72d6418a88d9131a2dbc3bd8535112d263638988750f5123665ac83150b1a1ea2350cb5916d21f845b789a107220ddc1c6898d11b21a84506878315321efc233837711b2195432e8a38941b1f845ac898d011e114418a8287126216fe2df87be931b2d6418a87130902259614e858a8e532db439447e196d2293c5ac83150fc224c4483c2930edd1f8618a8b59120e1dbc3f087a8920f241c18a89a10f7e1dbc1498783015e2a64354865b12360d043c7490796b20c542c687a9062a0a1c2c584330f7e1dbc452c5bf00f228323bdc77b0f4a0c6c5a945bf87de244c349838911d62594124458d88fa16320abc14d02ad14f6104898c863b10dc48943158e8a2d645b4890713422c9451e8b6f063a1e3c2cd831504162774323864d030e18843fc88d70bca14f445289f70a1e0fc41f9837b0fdd0c765ac8b69147a2dbc483808f04262b9c592839113422db459c872d11da0544327864d102a17cc3fc89b50a8216cc3a584950eba281c0f4886b0b7e0c7251ecb6916b22b9c5928b730f1e0c542cd8b5908fa0e444d0876f10b61e0c107819511ee195432b88790c121a044fb8a3c920f2da45ac8ae7134229d43c7831516fa082c0c388e10e26191c483880311ee1e0a5bec47d16fa1dba53acb6d16e62dbc5bf872d030e024c10f864d0ff21d7453a874a96ff1cb40c08b6f0126087c32685f3030207a4389890711e61e0a5bec8590e252dce5b98b5c96f706d42aa4b7385d61dba573cae716e60fec5ad4ae78f522dcc5ac853913222dec57387be96f71dbc405878290af07a40c286f510ae150410785b505d61e3a5b9cb5916d2293c5b787a90e26241c59082130f062ce45b8c37711092dbe15b8b5c949f2d643898a4f0edd2db625e88c293db05344f6471d8e3a1d325b2c023034526865b2827316da09943b88b6f049a08a4064824d07f626841124b6f96da2d9406485cf16bd2db61a88b650ad209345ac8931019209344264b6b84de1d125b4c5cf0fa12d965b28b678ba61f3a5b2cb59049a24143894ad9817610ba56bcad915ae1cda5a8c02901cd180e1f7843716a1102629184088917149437d440787de10e420340fb89160fcc07d415782ae180a5afc71704e61f5258ec26f04e21c52588c2e904492b6e235858a811b023456d471d81fe1c72320c2eb055d17a62f4894081430284114403f839a1902001c003007d2bee13c8864930314d44c0451983aa146230fc61f0c052b6e00b80d090d709940f4818106ba21ac49b40f987e20fcc07c44a7939a1224253458d8a6a1632499c7e71265284e1068a12915706144554885910a08fa568c0211001215e42b88f695670bbc2db4a93831a08fa542c02f01bd22a604a837d115220bc2054a138106284a454c09511511d7e148822482070abc08182b28ea31d7c15f8750950314741c3842c94b721943ae41038276040a4b6c96d1681285e07f875c9197025c14a88ca94270fcc4af49d9832a14a43054983832a1b7a4b7c19509c91e7604987f68ef325bc3bc825f0f3925be12b82710f09258e2da85b70a82125452d851292bb08e411d80b11001224e48083771125240e1bb888a90bb065442e400f843e085c287850b041a003c48142898512162a452c20b11491ffe2b287fe9287026c429492d8a4a284a48dc2eb0449240e1e385de918f02f4142824891570ddc52d850e914b131c47043db8fce1fcc1ed48898b36082c0e14887893e024c4c148838b2a070a42ec1e9157d1f96452877305aa1d323e2c04d026a00cc06e47af8fa61e8e3e385d50f351e66167821e80db15b4036417f8502) (ReplayFast.packedGroup 6 0xd1410d85c28623083c307424b8dee1f3a0e2c303096222e207dc20b12bd017e04485f701a202240a885f70c4e1dec084810b00ae01d2008c011002b18cc3e94011861a0fec064824b00da099404781c506ae171c266805f08360fbc21d8355002a138c0ad89af062e019c215878f05720c44315820b0c8e193c326895f0022255c58a88eb102a18f424a849b084221c42db85b30726150407d8a21003a26ec39a431780be092c132830d0b8e1334036808f002a19044d7401586b60052033c5c7146213a200ac24b00be10ec1ab830d038a171c26683ef04ca023c036835508361854052806709d21e3c15c83110c56082c323864f0c9a257c008895711d6205431e8495002a108443889cd0b6e16cc1b983930a8203ec3e38533062e0f041df4317877e1d541e8847d165d03ee15c821306a206d41838107000603ec0c681bc81f701740f4802680cf017c1258265011e0fbc036843b061a171c26686410c29017e1ad824b00ce1e3c315864d0c7a193c359861b04160c4c18882b901f608b418681c50b8e133413283e3089a290c48c805f092a16dc2d987bf0f1e137c1df83171605017e50984eb00be2c6218bc31306220ae41098351036a0c1c0c68359062d0f8e1a789f10f790f0625c854f0b650d3e19887c6862f041c1e084c300062342033c7bf061a071434a85c709be02dc03383c1077d02de177875c80cf0c3412581c506ae03ec033844d0d2a0bc415b8317045a171c266808f04ca1cb424f8a1307b6185c35881f51232034427580a5016e017c4538613050e1a443a2834f07c5019e1ab830d038a0d441fd824b04ca023c07d831700ce1f1a1a7c1811211019e34a82ef05e2171c2e282130192138c198853309ba1f342ae83bf069e12e444c84330b66256c45a83d102fa019c597434f8b8a0cc42998695056e084c2ae83bf0e8212e444c81810b66256c42383d108fa005459740fb861a071407d82b70d2903ee07d871d0f1d03ee0e2830d062e03ec3c1431782a2056c18b89b10f7a0d3c1788796862f0cc439440fb84960d44109835707660c344f8824b04ca071418b8319011e08244ab853d0c9e1acc40a85f5054a0c342e384cd055e0bc43e3872d093e26b452684eb01f6017c30f43b3819210cc22684510b16161c14f8535154e1e9451b87a686af0d6c1ab873108760fbc125808f04ca01b418682d70f9e1e0c2e384cd0c2a029444884e90f1e18ac10586470c9e1f9c4ab88eb102a1b9c00a8a7b10e2160c1c3839306e6147c1d987a8876b2b1447743b3876613cc1da47318f7e1cc43e4c5dd0f9d1cc6186833111221f22125c24b0e6209341868244890b2d7c0a0874888570a1c2c4858b0a6a1212125c42b038a092c3b7455d93721572258c4b10f2d092e53a88bb1532092a34ac5b70d2a1e5a125c30d0ade10ec1f785c7099a092c1ad861501121cb2125c30d014a092a54cca7506062a4645e889094eb106c18680c9117625cc3e748bb8c820c3420d8b77117629d43e3872d0b8e022426689ae94eb0c341818783061e0abc3c748bb861a106c5bb843b07de171c45d84cd0e5a054404486148c8302bc3c141c5838a1f42215c7bf0c821dbc186830f08560cc4448442b8f0610ac3e7434f89be0d3a533cad30f95293624f81088c830c340e287d10ede19043c744c991221f3a0e2c633038a1f4a117c0c9028229320e2c3f5061a08bc0e289f104ca171c266806d011e0d6c21d83ef0c2a029453385950991299e274878e946b17643e749f186621efa4dcc287048d07d609081f4919b0c745338602838b07143b7422f845e1c761878782845f08bc1fa4355824204a430a422f8f1e08bc46642d7811e14f421d82d1815e20d2117c1c506a20324117830d06aa0b5c16a82d10ec60cc4414876b099a0fbc21d80af0afa1c7430a495b8ed624de5b08740919b07141a880c9045e0c343b787830662023c41487bf0fee133432388eb0d3520ce4198a0690ab09f449841c58bb20d440e288550f1e0c3c18680c90f9e171c3c1895b146210ae4ad85c70856216a42ac351038a0c3446685c710aa0ad2481c2b10b8e21562488854919b0c3417482ae8f9b1d6c19887588e3b023c38e41b780ba06dc579449989322a6c28447518ea20b5446644c9841613223dbc29110c91e661488a34893312644f8471581261e620dbca41036e240a319c5d3063515d611c823b032e24fa18dc7cf16b22da418d857508fa292438a885b0c651ebe1c0840e8f47061c49b405980b2042a2e7c0c9013d0c6e5ac857508fa2a8c2ba847d16d2173c03683150636099410982b7164a2ce455d87b48b9f1dbc3d1857516d211f418d85cf10b622ec17583010f1e1d143c1872d0eba054435647a38aea11f43b7885b0e290aee01182ba8e230fbc3e6862a8aeb1f3c5ac85750f5e2da2206c2eb081a2d0a2e7c29314a515d62e787110aea1e8c2bb87b68e231c445ac492b8606081a388c5cf052624c42ba46338f6a26e418a45cf8e222da449585cf08ce18cc39b806d062a2de439f463388ce24c453a827d0e7e1ce42bb831485770aec31949b980da1dba388cb5912562da418d84670e222de44dc471188ce24c413e87110f6a29d656f8acf096a103c11083d50b7126e65ad876e925724ac5b44965830e14c44dc88e1830e2382495cb590f5e15d2319c1e90c66)) (q (ReplayFast.packedGroup 6 0x1dbc1058b150f7d017e05080f9045e004607c822d0142029c0f281b700be127c226841b0112086c24f844d01120544008835d0ede0f6c3a28b390c2e07bc0f388ed00ea1dea02fc49f089a106c1168089050e164410d85890a3e017a10dc66907b61dba02fc49f089a02240a8801106ba1dbc3d4806d07b62454362805e83cb028407c827d10b62bac58341b782e21f1a03ac0750c9e17d452640f982e2029c07c8b77036e09043c141b7814e05c407c8ae907ea06dc569878303ca1efa0dbcae90f021ef40f287ca81f302841a8841b01f20ecc07c81710142029c044815100220d4406484b104361ea424f808902a200443b7878316ea06da10dc76d04361e9a07cc0f902e200445968b0709be1e0c3a2885704b21d7207cc1710142029c149859116c60fd43e887c70f061ea42bd808902a2004450789150f1e1a4c34e820f01f10966180879684832ba4044801104b2127c174808902a20044120876a85d320cc5284259869a1db2120c20907b6255c45486690caa0d7402e857480bf2adc02f869c843701b418b878082e305c421d87bf014205c4219843b05d2161c51b84db074e13f410d8ac10fa1086e05081710866161c2c5821b050e28dc1c3885b0a3e029c3b7806d0112054400886330e8a2ce43d187fd0c8e19342f785a30a86201c3fc866b0a2e143c4fb835d03a2156c1fe84c70da1086e0b8843b01421144219858704821efc008821b0e89090629a8aa7146e1e920b8c25902e2029c04480c90482106c1f7834906b6019c3c7876f068a1d121adc7d10692090412c80a70ede0cc459c8a548693090420d825902e20284064858d00ce1e3c3d487110edd0d1652f889b01f50cc60448ad484831efc050817105d211f4120858a85d302841c68a370f7d09660b880a110aa08be06489730696030413e824883cb0224057857d0ef6079430b822f0f1d05c60b88b77014e1efc3c183ef011205440578615099a2c1a0f2c011041e02bc12c41b78412255c1ed865505d10286053810707f603240db824d04ca09cc0508770836f13240f287cf04962e143df81b706622e042e3433189b20efa0dbc56f08a6029c0448151002212e41e085210b661d742c185410fd61b9437886e7100e19b42fb87f310f20d743bd80d110e22adc0db422f8fe60bac53741e5814e022400887cf08a605c436c86f70f060d143df876f015e09643bd820f0c2e1e3c3f982eb1402101a0dbc0ad036d071628a858282e30cc426d8b04826b160c37288070fbd03e640185f705d20342053c0a704e60994137824d019203e42428135028208bc0e2871a826b1dc457a872e81f3029c13780c9146a05043a240a78e5a05c409a84a7069210842d083fb01920d6c3c780a708562e4c315864f102a2ba432385ef0cd6186c310820b011e004407c815b1232290c24b835d00ba126c1f780a9015a273457181e503ce1cd224dc75910d61d0207cc62b0c9e205430d86470c42023c008875b0e862754435814d01f1029e315864f102a186c3238621041608b404780110836126c053849512be25041f882ab0c2224643e344a785e20d0c34a40a7893616dc4618305014e1e3a24dc44d0f8d029e315864f102a186c32386210416106c116808f00221d743e3815b1232125c43586110e8a0aac4c08563014d0d6e1a484c880cf0d0c033434986921cb207cc20b09e60aa415581af0bc6188c35580f9094e257a1a4c17116da138c09a8421011e01b42d0849b0c8e193c40a83490f1e082c1ad87bf07de10ec299435b897a0cc41ad86ec86932db4271808f00da16841a4878f0f9e1efc105845307de14ce0e184f38b3a167c2f44349897a16cc45e833109b60d24366449b8c561e3a1a6ca3d0f7904d6396834d084205c4008849b068a12541a88011026a023c03682130192106c25883b307b619543c187c70f5208241748a42893700442108345084205c446184c3069a1e3c31585ef0cd6193c30d85b7060a0d4400881350426032420d84b107661ea43c187c70eba244c0ad8a4306ba2b8402e81e5127d0d36210817100220d4439684c9026b12f45b685b3026a0d161a28782826b0cc426d849b026a170c0ef834c89870824105877689370cc426d89ef093512c6235898110f91086210876e893714043f883d107d9108639681c502e10f8e2be85d486ab04d41a642078a5a0ddc49a889b081505c63e883f5040e0d5451a876f011e0f8c39687450f46193c32688150ff226d42d58a070f7e10840b884fb06611086233899109b61e2451b43e3811e01b4143858d1262162c21985bf0f510d6e0b884fa86ab081c51a801106a203241aa83570b0a176c3b6853d147a191c2b08803118226043a1435788fa161c2c58535053d0d561fa838d146e1e0c008876f068b28f43df43178a7a0824323895710060ba600f80190ae9081e3e8824b040e0ba41fa880b10b611f40cc853885d31cb418b82070f060044174878f015e2d0432a8879125a285a18bc3f50f7e092c10380110437086c51b878f070e1e0c10788f71452267a188c6190735081e103872c85d3165418842078496081c2ed87c705d210ec42d847d083609f43d4896111490ba62ed87c710aa1efa103c24b062e081c174878f002216543c1831187de0c42103c2070e890c5e2ed87c70f7e092c49882930e89086e19884db068e) (q (ReplayFast.packedGroup 6 0x59437f41038baa212430c40ff81fe040a30cc5510fa21f4c2ae897f0f9e11cc5914615851a2102309ca490f8d123e1ec848f077d18463e7860d87821c4a2eac79b0f1e17544c24601930a1e6a2f4c3d914c917563cd878f05ca0b842a945cf8126129421c83ef12bd16fe22188fe8b770a0c57845a38bae1f421edc2c707b5167612f81850c91163622985828b0b0b645a4457588ee10522b9c52910b9159e04382dd0fed1596252809305ba158c10e864f0bde205437e89410b5d158e2b2856711a515862b5831a8abb0f541ec840e8ab70a642c5453384120954411818d0fc514b612a8ac68a0f0db41b581fb054113ce55f805d034113ae011866089a71c4c3a287bf167a1e0a268c44f0a0d132614b82e507c60dac100832e898f15243fe8947104912ee1b8836b03fe0cba258c2830b750cb617285b6855f0cb415744a784160b1410b449b852e0f8a243c2fd0ca5118e17e85b488af118c20941f588ae008c425412381561bc42fb86e511d6200c06581f502461f62242c0ab0292032a22cc4a506e910ae42c8589090614e2210c04d00d2259a20cc37106d60cdc4724407850a1f8439943fd8282007a168c2610ada149c1c482d0827b124409e43f580da22221e4c3c912590f8e1b8836902ea0cba1edc59b0556235c07580ef10090f262a4861c857b094415e43c192521ed21d9c5cd0fa108e649387b4816b08f411c812901690e4e223858281a7034c516435b8e1202bc369419380da15bc3b54157859a2962097c54b037a0f2428640f583d20d6c00882870c9a1fe42f98647100e17bc160818d041601b429285e50a1e033c51289eb033e0f1c00e81930bbe0dfc33886730cea19bc33b855b0a2e0e2c30081571442134c18980f5025d0d6e011896486af054c275434d810e29421a4c4d101d6109c25d812e868b15c4297882112750c5e297858286231cec47842e98a562d9216ac195168229f411e81d9153d0b4605788eb07c61b0c3938426857b24ec32687f90be614c40c38b1711e20e4c28742b38c1a16ba153c54114890a1e105818d0582085a12cc31b0f76004438c424388b2160a120c45b11fd081e31b88f283e30ef42aa41ed861e27ca0b8c1e90e89048613b8244819f061c0d240bf824207b2056c6d50ab5012637b801e807f083c1878b56803f1d1404580490f9e086c4fa81b506a205c40db878f0c6a02fc105828714a6218c428872d0f7e26c43d48573010e254c0f8895714e6191c2f7830d003e02b4403866b09ca00fc1ae40bf843627d41a881b70c6a032405f87830e5a1efc0678151010e110405341b785de1d2c2db84af13bd05c6045804902e22bec3b741718f9e022c0b8876e81171d143e780c901160a1c0db884c83e3082c53980a5048506de10d808b15521f3a045cb2d03e2022c3c781b70f9e086c2398783040e0904043872c84832a2c103c9a1033702bc3df408b83e2086c3e78207048211cc3ca87cf04360d443918ad308e6084c008872b0336022a120c1f106a2081c39181b70f9e086c12082a715a61cac0438258854f0d4410980c906ae214a12cc9b10f021ef42c380a70a6a15ca120c20703e2084c2e7420781fe01220dbc1b70f9d07c63e7821b03e21dcc1498a5314cd07c63e7821b07ea241c52941cb906a1fda00cc37900320c42024c74503961f3c02480c9050e21320e5c7cf0092086c42882870e89012602487448337054421984730eda021c053404983361f3c024872d0eba05c43c182d3036e033c3b787bf010e08244aa8a50819f086c0a88011019e03e20dbc0c9043602fe2308587154e02fa0b8c0110f060a4c404858b0f6a2dd428f85350866118450787a90f7e1e3c0b880af0712083c49786570cb21a04346870e83371f4402487cf0bb61d743e880110e5a054416a80cf0f6a03e653187c6819f1e0c0648535154e081c3da87a9017e0a4c3df876f015e08240438a7281171ecc23087bc80fb171407c85c68093004402487cf00fa09643a284a70f1e0a1c3ae85890a6a00443da84c10b6615043d4876f031a1fec54b407d8e8a2b4c02487cf050e00441034049820e00440db87cf04b209043ab874f0e6a1d3426088c5115e08242d9878f0a820c3c1598759015e2cac4d086550cb201e4045807d0cbe21e430d85e70c860af43ad815b0882199c58180cf00ba07c424380490396066c15342bd94c623d420c4241802206dc3e78259057a09043c142bd856e0b344228768848300440db87cf04b20d44064821b118a1e3c18782bd04820a7c54988510c8e1d044018b2a84830c3c26082b304821efa15ec01104b21dba159c4611302292a12cc8b9098224ac39f4241965619543f38a92836f2b4c0db422f8a92063454b41b780220d4406487cf04821d440db87c70eba08bc0088293040d09063e78745149e1f943ae87c7045f086c25b847314c6147c3b7818d1571086e00887b4840f1ed40f2ca530f8d06de39f8a950e8505c618688290b8a03e626685570d91029e16887f680eb160c4068b56802301d405380110f1e0af43964075814e01d400882b70b6e29c41fd8b5d098a123c15940a780ea004415b8b90814316d4538855480eb1f44350801080cf14b42c186e70fe621e410340118022005202fcaa7086100460508011019205045b54011814e03240b880f90022017c033878f0f8e) (ReplayFast.packedGroup 6 0x1e2a0d8c02f08f2039a0d7c1b1035e1a1a2f0c7d106061dba119c17906dd008601081ef019d057613f84190e5605a44728368819b032c0ae80cc83ab1d8c46c871e839717842fc405b8466075404387f70c9e186c24280cd0396016c33244bb815e02ac33d85f0837f1e4c073406585c212ec0fd80d9065e01940df46b980da2542304c47310b51396239841289971174209420191ca080407e860883af0bd435c412b87120ddc37286e70dde23ac40388790d06180c26584e50a2e236c09581d711be02b23abc12b03ae0f923aac4b514951d4625a85b28c3f12d42d985410c3d1d3e26d846708591d360c68ac88cd3149c33446a1934a1a84472474389720efa0d2c6f10dce18dc43c8a3303491cee27f83cf0a051cd617b8a088e6314d423e858e8e5f0cf445688e502f60dc2395c11302f61062394c0ef01e61fba1a5c28b06d20dac0b488e481ef0d2c07b472782d205ec37f88ad06d115461de85508e4705a40bd80528e3b136c216471b832a13ac174818303c607ac49f471985c618f60b9836c89630be425843138b2a206207bc4dd0b8d015e240858e8007061c13187ff0a7a082c323864d0c4217cc31e87f9019e06ec0de8513025e00240d7800300ae0c4c4e180f705551c4617084bb06d205ec197470f888e1ec2318c04d0c6102f605e828102f203940158113121d1a2604d828d01c119d625b841286ff0dfc33a868889cf120442c42d780da082c10c8647100627a4273892f05ae20dc190815d80b60572384c08f111a1632376c44f0b051b8e130881c8dab05ec089418b841620e4312821d159a0aa40c580f301de2202369c2f713ad1b462b5825f12461b3612f89828d9310cc28246c380a21b8a16ac97d11dd08c6118851a82471bc42fb86e5100e200c057812305aa033234fc5710d3d1ace0088712826f0a2c17b836906d607e409b46ab82d2014a353c3eb02f6140a250c279048a128408988e5005a069a350c4dd0b911a460bc80e0892712a427f841300de124c04d809d044204c4080898502f901be27f806f09f91a3625c86708d170a3c33ec4670b1519de25a88608ce712d4209467189560efa295c4db0b850d6e23f81790a090b562bd82d480930664024434984260d6a0a5c14b0691131e0c084c683eb09a40fa42d1888a0b42053c253014d03d613180f48397094c0e542bb84de0aea275c52b09d5173e16e85ce868b09441a2466f84ae297206bc29701ad1876238861c8b7f15e42df434d84a60d3216bc25305ad05d614b817487fb03241fe441984fe1062336c253165515861668a928a7b098c47044e384a614f211ac4b504690c562b08314898b138c26245038a061f1a280c5010f8d13fe27f87c689fb13f43e345058a0a1f1a0bbc1770f8d05ee0bd87c682c7058c3e3416782ce1f1a0b4c1690f8d135e26b87c6895712ac3e344a989521f1a0bcc1790f8d13d627a87c688bb11743e3446988d21f1a232c4650f8d11fe23f87c689f313e43e343e987d21f1a27bc4f70f8d0fae1f587c689e313c43e344ef89de1f1a26ec4dd0f8d136626c87c689b7136c3e344b389661f1a25cc4b90f8d0f9e1f387c6896f12dc3e3416d82da1f1a25ec4bd0f8d13b627687c688eb11d43e344b5896a1f1a240c4810f8d119e23387c688e711cc3e3417382e61f1a238c4710f8d11f623e87c68c8724143e3431f903e0c7c53e416585c205920f9c0610c8627b40f946698b7e282c3724597903e19342f986471006061c33485250b2e2212334c1870a562dc2315c9470c55035e3c980d710fd01262d08048845309e411441a38d16068c00e85f08ccf0a2c11442df85be2612330c20f110505d60ba8b508c8301e458043e187c22a5a31ac2db035b1524299406380c606b2318c0b915b918ae3fe821c88570a5421546278b2a188e3c782df14110ff60cc83fc8b3f167c07982aa8c3f0ed4286843314ad18763fa87ae842f082c16182168c331bc441c86e7135224ca304c32f05610abe17282ae8c0f0a5c3f088ac89370b9424d45fb85b229622d4c541167d165e1be85fc87c714941f1455b858608722a6c2fb109114ee19982e512051006428829d833215fc1268299053a1e6c389831b003e1f4a188c09b08ad073e1a8875d10da0be458540b58a8215243f687d080bf0a64052855b00be11ec3df8713015e09243c1409590720a1a02fc46100be2aaa041c4cd099e28fc3df405d84262ce43a2852500ba2a0c1f1405d8e8a149412882131672017449c82bd0c8e193440185f30ff227dc2fe405d8e8a14941098b390106025402e881f0c8e165c3264095832a0944104806d13320ddc188850f00421adc3608803100e18dc460896f11e604a40e786070169017604a8745032a1494128820904262ce403686190be61fe434088f3164e17f44da850f080229f40dc805d0caa14ec1e38609004a16a42fd86a70a99186615b80950e8a14941048213167201b432b85fd0c5e18c443c89b5080215040e185a90b6a1f422fec19504a20824036823d118204a44798b27039e01742fe45978e8a200c460880714fa07640ca8251041201b411e81290a4a084c59c85f30ff223cc59389b50a1e100402e853b078e070c2cb80ac87c70654128820900da023c4c68939162e261c05780ab0c8e19341c588070be619f455b8b27003a17aa0b2c4bb07c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc09a844b0f6a174409a85d70bba10fc22a867b0a52097c2b880e3014a02ec1d2838b0cf20624218c6570d0227620c4c1950a52097c2b8823d0c16287436586c50c6e21e40c481a10012222a1d2c1950a3a1b2c32d8637047a08dc35c8775041e0c341d287670f3e17e434a43a58b8e137c52387910c2a1d92071c1350bae177422a84330cf6065429485711292147436586c50cb618dc43c8431019214a412f80e30dde1dba071c38d0a52026c20a8373074a222c28480e3030a1504146875d14ee1e7a3bac0c90f421f5c37786150ee91bbe0ca8b17030e001600285fc896712cc1df467b8e2614a412f85710cf61b942c687b50cf61b9441a87130dde210422386b70c8e1efc3e88529096a1e2c265837300f2222c284893b030a15043b7875d060216e2420c52904be15c42c146ef8a52097c2b886ef048520d638985d9026a1e6c4bf844708b6175c419c7bf0b4e1ea2412c2e913a228ea09ac25f0269208e4308a7109891cbe180875c86971cbc1a5482182260da240ec75d0602206e34685b6903315043a8480d94821f9435b46ed84161bb2316c76b0f821dfc1db87408bc7119426d86a68257136c095415f8bc618b40af480b88d2250a404c7d3100b0c6c3cd457b8af62a3a33ac4730ce900ce03480328fff007c38147fd85e628223fdc29704651fbe3508672885b083c19288d6874312d420784db085a0e8427e467f938e1d72298c53108a20ddc3f9887913f21fba006c0230a6211441bb887b073e19fc3f9887913f200323f7c00d08091f962bc838911d6201c50a86028fc30a0c4f244fb89b212a403784fb0b8d1f7e170875c8fb7137447247cd89f609123e5c92d0eb91f1e14b87bb0f260cec0fc836885330a645528b0a8f7b0bec3ae47bb86d60dc419e88e48f67021c2fd47a785c20bec3c8462585d6184a1f9c3f307e21fba28cc1d90a31062e160859b0c4a062c04887a68f631d1414e85888da314a436847a78b361ca456644d184d601b426847538ea61ed23d1c7db11611d4e42282fd0f3519963fe82868993199426445a788ca136c1a786a71159128e23f817901cd06fe1308571032a267c4db8a3a80570a3404d802b037d040639184ff0a0a13740804319863208ea24cc45d0ea50b4616886e48437086c282400d87e62a1c24c4005800a00340d04211894614244fb85a7042212620a2c33306da0d3c061c8e5018613740a241358ae214a409a42118422272a3bdc17306e10cde0bc847f017a0dac1b88339066e044c038877b151a14123cac4bf0b651e2e22e840e8f1311c4209476d832a1ae23a9c173096e103c51383cd0a091cae2398a2e87b30cb459f83d90aa91c7e240889e8e3b12bc207469188ea1a421edc20f07b51aae22e842c8ce719cc355836e8ddb0b040c689c88ce705ec1b7461d86de0da40b9830a8ab71524584446d910e024c45140b98172288a0bbc8c70f7d00a6014817701c9115e2408288883305e423a80e68813082c2ad43bd8a46266a1dcc46d10361eaa177c7a908121ed2142c02f08fe039206bc0d708320a1417788e506c225c206bc66501ad0ebe3e783078ba21f4a177c285034e035c0148a1e84cf095436d421b88222b94026806b01ce037c22b8281018d07f6172861282fb2a843df416d88ba1c720b3c475096e28aa0abc17702ce014a095c469069e170c03782ef09fd043e0da8306805b099c03685d30bba1bdc01686130f6a00440878713086611fc23487a90abe1efc0958582821f00b42e986f70bba0044389810f0e3e2c0c098c68d0b71043e0088713021e1cb404985d30fa61774133806d02ae1f9c37381310f52157c376413180da14842c184390f7e136c1a7877b0b86077c56c8052821f00b454886f682030fac029402d8ba61f4c37b85dd04ce15fc15b802d00f204040878305097a0bc43ae878f031a082c143864711d6104c3da80110e2605b427f84cd09b61efc21c88dd11de02940fe8a850abd043e080802d00f21bdc2ee872d012619cc3da4101805a1774080872d0126021c3da84750e25040615b86f7060a0bc43ae878f031a082c3b6402d8dee1774133806d02620ef43f386e70b06157c10d813100da099c37b83bd0fce1b9c2c1855f0afe07f428f85dd0d1a174c3e983510202133426e84db09b21efc1df83af0f6a1d4444c83d107721044282802f005a043c0be43bd92a6055c05b878e875f01b4323864f0fce23ac40a86e714f60c744398583070e1ea41b9851f07ce0eba080c5dd0dee1a3427e8101077e0f442d943558b86171c177c4fb1192077c1aa41018bba1bdc34684ff02021ed400887130dee17742e9871e82030ef408041318bba1bdc34685d30fa610cc3c4861d09fe13f439583bf0ea61ed4080cb1314f225342aa810f02620bbc08047538ba61f4c2ee801108721c4c3df8167069e1d4c0ef80528e570f441f387510e561ea230ec4db09b21efc21c84430f6a18743d44789886601bc26d84d90f7e0efc22383e90e2605dc282478189b61dec27d834e8ef705dc1f585028ee30fac282476d8bba099c21988ef0abe086e23f847104351d6e25e85b68eb3171c3e9421b84361c4a395c44f0f691c7e3e984ab09b213fc03781671346014a256c47f09591bbe372867b900e2762156c72d0eba0ab43c7442387ee02c4211466583f21e4a2fcc2eb05ee) (ReplayFast.packedGroup 6 0x2dd43d487bf087a0fbc1c483770a46101434988e311d6201c3c784250462220a02fc05f0ede00641ec872d01120fec14e80770fa2129403e868b0e621efc4b087a908760fbc50382ef119a0e241bb85230d261a644a288eb100e18a42a384250a2e236c3ab839680fb01dc3e8805f0ede00641ec872d06a201f43d486bd0d321fe452085410a921d7443682f3038101f602f88cf0edd01de02f87350edd017e00c857f00be01dc03e87d100ca062a03ec0770032017c047829d00fa0cc448a87bf0b221ea203ec05f05ba01dc00c808f01920d4434e883909c617343c187d3028217ec476886d086101de03b878f0032017c14e87310f521144047837700fa1f44252840b0d321fe4236822f0eb901f6047857f00ca247c1964077803215fc02f829d0e621ea4228808f04260b0c03b875d06ee01f43e8806505f6036418e815d061a0e343df878315da1b6c233865c80fb1294205869d1072063c2044077853a1cc43d48019011e01da02fc019011e084c1a8829d0e5a017c398824f0f1e01f43c18aed01060b0416b867d0f7d020e1a8875d10da0be43bd407d853a093c3c787a9003212c43ae807786ee148c376405f8426032402f8aed028221a41d987d280bf017c3c7806d00ee1f4417e846305321f4c58d8b03050e063441c808280ef017c3c78019011e0a7424e82c5062617343e98549039d017e14e824e80330a743da8019101e1c4a00cc7b500ee1e0c00c878f08021efc14e805f0fa6218c2c483330f52147c03e405f80321e3c14e824f0e5a1ed4471876f010e01dc5768783041210043df805f06a2050c0818b3f0fa2173416e83750e620c343d4836b028e29ca0a1c0190f1e0a74127872d11c61dbc043807715da1e0c15b82e505c21f443ae85cd0fee1cc432687a90ff208ba03bc019161e1e3a00cc7b508020a7400c878301ae213200cc7b508021efc02f829d045a083c0a18b770e5a0d343e981e510c616242c5892702821ea428f84330e260e24352815302b2065c00c814b0bce03bc03d83f700ee1aa43ee414b8646052c2f8434d82861cb43da829d0afe0c94308834d0b9a07921bac08704a61b6a1a6c4010f7e0a743e888970ede19b4427834d03c9050e3da805f07b204543b7825302860d0432a87e706ea22cc3e84375902601e42e6867482870f643b7829d0fa6162445981cf0a3e1f440c685490cc9045638983c1022a0b8c3c782fd0fa216541ec876f05f21d7415b871301ae1e0c10488750f52050c240849d0a9206341bb85110b5d050e2ca806d053a163c2a4851f031a0ddc1f086ed07fe0dd208ac7130c1a0a7438283d90ede0a643e9816b00da0a74535865310ea07ec47287a90276050c08a8079079e11242e687d1121a1efc1c484cf140229a21e7c4810a0613fc1e783ec87b30a7446c421d8f360f643c1849b0f9e0a6c10e851d110e1efc48b846f09bd147604986930d3a23ac41c890d0f7e133c28e893b0e89147648687bf10ea180c3d4421d843a126c3e7829b110e245c1dc84df8f52163c29a805c843b1f4c10487cf0536024c34e883912761d143e382b7043a06343ae82fb02ca1f440c7878e891f20c43e943d98f36035c3a2818709361f3c14d8093091e1a7441c84090f1e1d840b287bf0eba0f6421a87d1099315242b2449b8e3e1f3a247c91711421ea2236c29d03f60b8438885cd0fa60ccc1b44431831a1d740c7878f05c216ea0c7c6970dfa1a4c0c7806d0b2a082c43781c30a86151c1f940658d3a20e4008879b010e1f3c21882b705b20b0c2db875d0f1e1d2c24788e90f0624ec3a2829d00c910c6008879b0f9e1a643fc869d1072021c2718783137a10c415785350f1e1ea42048a41031a15043ae886d05f60702218c2130e8a2ce4134821e83171af444387a90f7e260456d828300ba1e0a0bec7cf0b7a20240c685410a8a15242a587d1167e1e3c10584630e5a05f441c818b08120c9404980870f061ed4408871282fb15043e785bd101215243e88b3f0f1e082c160818d00da020c3a2817d049a0a0c14387830c8e200c4c1417d8b1605f43d484310f6a11ec239871302a607d2218c6c1133905f623e8adb08ee1efc23687b481071b043548199053a1ec42c58535154e10cc3d483bd0f6a11cc230808300be05f20c4c4c90935038e0f580ac817702ec071818909b619ec234825f069e0c34218896c831306243e981fd8ba61e6a0c4c25f0cf6062405d817901c611a426f84ff166212ac0fe44df8176038c26b867b0312097c59881fd851a05e417b85b506e2150458181e10de906263b7867b0176038c23481950a52097c2b8820903fa174c3e984db031223dc1d2c30d069d07f63cd83a50fa610c42e580bb03321b343e881fd0f1d0e9633d80bb0412038c234819504be15c426d83a5105223da1d2c4db0a52062632b8681150104d6028833d0d8619ca071c135166a038a09ac67b017605e409a80e30ede0a3453e86c512fe21e44ff87ca826b1efc12f85290cf603242b88195074a0012071c0e30fa100160ca8a7d030e1b2c41c865b0c6e001449d40e3817619ec3df80e30ede04d43cd81890f6a11d425a809b14f216cc2a0866f160504d63b780bb05ee04d421c86130f69038e05d80e30c260adc18f41fd83fa01743da43a5871220f42df4189887204d2071c13508721ed205dc135087e)) (q (ReplayFast.packedGroup 6 0xa2c05a834f0f7e035438986a10465035604486e2816b0a2c1a582f30eba1ed400a872d115a02d43df85e308b21ea205ac0150e5a129400c87cf0ae20fbc05a82b2818700643e780150e5a1e3c3da802f0f06035c389852100be1dbc0618339026e1f442eb8066818700643e780150e5a1e3c01780d70e26017c3b787d301860bdc2e8815c81870064599405f80da017a033c27f0672091c3f7405f84da253c3f4858c80a3005439682c705860b2c3ae876f10ca1f42017c79b005e00643e4402f8f3600bc02f803f80321f3c016876f0c261ed4008875f0e2500be00c87cf0f3600b43b7878f005e0934148827904421c4c3c180110ae21ed406184b509961efc223803f10061b94024c5210b0500be00c87cf0f3600b43b780490f6a004431987130fa6030c017824702ae1ccc114840704920354038868d0a0900be00c87cf00921ed43cd80110e2618cc3e980c301b210e42b7802d0ede1e0c12d802f0f5200643e78af700cd00be3c780490f6a1e6c31987d30186004438980d90f06083c18780190f9e10e42b7841b005a1dbc3db802f08fe01440ab81a7071e07740ed88b7076213dc2e4405188fe00bc3cd80190f9e1e0c12d8285014a031c4ba823b00a208140d588030a3e248206cc7bf02ee11a426d834f0256170c3f884b903be0d540298503027e0a141f640c38f36017e00c824a809300643e7879b005a1dbc02f871300920c0437b405f80321f3c3cd802d0ede11d404d8413096a1bda024c79b002a1e3c18484b500be1e0c02487d301861efc22e83a10ea9030e00c87cf0ae20054396815104e6111c01f80af0cb2200c30d86e50196090403c87890f51018e22e842e80bf005418480c9096a16cc2aa83d50f162132024c01916cd005600c87cf002a1f4c0fe80490fa20bf43ad80190f9e0054183404980321f3c4bf80158092017c389810700321f3c00a80630f6a0044229879b01861dbc036826d011e093c0e787bb0f1e06d416082fd13ba1f443f385d701461b9c0ac85830f060b5c3df84db0219030e02f871300c61ed4008813a80c700643e780630f3600b43b780d90bc2030a031c04900c6093c3c7406380321f3c45987d1002a012402f8713054a16540a181b50592051417a876f00da09b410585d7096e04443df844702b21e0c057814b061a0d84456866d04ce195440180790cbe1b94155858301d2147c03181168297012445982a50fa2050c0da814505ea00643e785d70295056619c814b8b8e1f6c30e4145802a01243dd41438092073a00ac0190f9e00543e881430ede00b43cd85d702e5050e00a87d101b204ee0eb879a81870124112401580be1c4c00c87cf01860d441398014818701243cd8ab505fa0cec382407d87de183a024c04900fa1e8c3e8407d81861e3c024828b0ede017c389807d0f6a023c00c87cf04fe1e0c0368351049a041c05182c51026175c16b87e702e625fc3df86e709b61634086c4ff08ca157a061c04905c609fc02f80190f9e030c3e8813b021a0ccc1d7875a821b0b8c15283510c7a0db41d785d50b7204345aa413b85c60802061c2e30bae25fc0b9814480fb012413f835100be00643e7807d054a0b8c08186a30fa2175c4bf84b702e60ccc08880c30e3101f602488b300f9033617e8b1b1606118a03ec78f00920a2c3b7827f0f06082400c87cf00da0d44126805f0e26041c3e882c500fa01e410c86470c9e200c30d89e90bae25fc25b817302221efc057844716ae0c84066407d8f1e1f4403e804905161dbc162875d0fa209fc3c1828b0ede00640d687ce822b0b442df411188ba020e26d84fe80fb012400c87cf03f60be403e84b702e60474020897f115a0db203ec0190105012612680158f3600643e7802d0ede017c38980110f6a209c00c87cf005a017c38985e10092005202fc0190f9e017c148829700ed017e00c87cf00be025c3b7802d0f3601f42eb87d105fa00643e7805f012e1dbc016879b00fa1f1c1d7407d80be025c3b780190f9e00b43cd807d0e0a01f402f80970ede00643e7802d0f36035c3c1820904aa05ac04c87b500f20adc08882e304321e3c3238803022a1ea4142847f014a0d043e9810103f208ca08ac0190f9e00b43cd80d70f06082412a82190fce1b9c480407d80be025c3b780190f9e00b43cd807d05fa0d843e8860712fd01f600c87cf00be025c3b7802d0f361d6c3e887c712fd017e02f879b02d601f43e882fd022a12f4243836b023204ec472411580fa1f4402f879b05fa1f1c00c83ae80fb00643e785d7022a1dbc02f879b01ae1e0c00c87cf02d612b44bf807d0f8d045602f882f0f35017e00c805f0f9d036600c8a348107175c3e7407d805a1e6c3d4855f056e0be43ae874d089e110c3da84990f7d01de3cd802d0edd017e016876f0bb21784111401980321e6c2bf880907fa1c4c11c805f00321e6c2bf880907fa1c4c14e8875121616242c587a90f7e147c219848107de0ddc24e84050fca1a4a02fc0190f3615fc40483fd0e260a740cc87d10f62162c40788751216147c21987b50f521efc1f7880d06ee15043f285b30d262bf200cc57f06a2006402f8713022a1cb410e876f00ee225c3e840778032017c389857f06a20454396821d0ede01dc240870080ef006402f81150e5a1294389857f06a208743b780d70f060fec14e8875121a) (q (ReplayFast.packedGroup 6 0x76400b80af015606fc00cc011011a27440308644802f06544db823d003201fc4fe8000802b09d42b881950a5216343728803136e1bc431b85f7100e23ac05d8453002a00a40d084f313f6005c25d8b41047a287400c4029832a26dc0c180010cf200a411b851b015e0e2a014c195136e060c00081d9003208f4055893f03d6068a00cc1d90cc619e4008820f0a360e2c34d85c1025a0ca200ac195004613ac38d82e903062d040f581e30bce02fc2f8400780521c4c00380150fa200643b782eb0ebd006600a87d100521c4c00c87cf000e00b40c4879a802b00a438980190f9e00c43b7802d0f36035c3c1802f002a1cb416e853300521c4c00c87cf00621dbc016879b052e001c01fc1650eb900c600380190f9e172c3e985a105be2cda017c0290e2600bc3b780310a921d72018c799000d00be014871300321f3c016879b052e001c01787d3066615242eb886d046500be00c85cb0f9d00a600c87cf00521f442e5800700321f3c01f876f005a1e6c00a872d00521f440188087008a1d7417082dd0bae1f4c199834f0d9e00bc3df4045831a17ec2a487e2807f00643e78029166e001c14588e2806300643e78007049a09b4139876f11c61e6a017c0190f9e111c00a872d010e001c15287830fee0d24057805b0c8e200c35c402980321f3c0148007005e00b43b782eb0bba00fa017c7d3000e005429d879a805300643e785d3005200643e7879b05161dbc2e88007055e1e0c17280150e5a006402287ce8053001c0148007005e1e6c157878305ca005439680190f9e00c43e985d1008b16d42db854109562c0c16c853280631e6c1728600805f001c00c87cf005a00a648d876e800f00643e7802f0052001c3c1827f0ba227943e9400780321f3c022876f04aa01b4014878f002a1cb4003894f0fce1b9c2908242800f00643e780290b46006401483af0e2600c402480068063006429087ce800f00bc3e382fb0eba001c00c87cf008a1dbc12a806d0062160c219818d0fea2ae2024c02f0e261f1c17d875d00321f3c022876f04aa1e3c04a86f0808b020c01440318f1e005439682c300a21dba014c02f00521e0c03380190f9e00c43b78521008900c601780290f06019c01880190f9e273c598403180521e0c018802f00ce01243b780190f9e225c598404980321f3c3e9856b0f1e00bc3d480d70e260054396826d129e1f9c3738240806300a40188782808b00bc014878301ae1c4c00a872d00321f3c3c7894f0fce1b9c32687f904da1f4c2b580070b06111c06a4031805e035c00a84a1013d00a6003802f0f1e00643e7857100521dbc1458051112e08943e882f30b2a1d742a485530092026c38982610b961f4c0188471008a12542d786fd0b4e1ba429083930f7d011600a8101009e07e402281a703520eb41d584fd07ba13641df403180321f3c3c780290ede0144017828b000e225c3e8822505e61d74024809b0e2609842e587d30a9216542b887a90062090437386f90b5e125408881150f7d0126014876f0cce00ba018c3670062069a014c02f000e00a403c80150e5a021c3898179052e06c420c80490d2211d40ba80190f9e084c4b5830b03f60dbc4568b30809305e423a84b5043500a600c87cf04aa1e3c00a872d0586083c003802f0432191c40180490e2611d414b817900c61f4c1a080a500520a1459884b50a0a2b9420740638426018c30387fa80c71f1c0bc847503f6239418584dd096a13fa024c0190f9e1e3c1078255002a1cb416182190c8e200c2b8800700921f4c06c80630f7e02bc053823d028e1efc3f386e700321f3c2c1864711d6001c08684cd0a2a109a086c0190f9e043427f84710abd043625484b280c7136c03180a5074a099a06cc02f00321f3c22d84471065012600c87cf0f1e083c12a80150e5a0b0c10c864d0ff215c411680070b7a0c941a4804901ab1efc22e87cf1662160425a82a70b65012610c87e70dce0122061c46909fd020e01780190f9e225c2d14051805e0a2c028878e800f00643e780070fa6174400387d300321f3c01785cb0fa2020c3b780b58d1a2182041c0190f9e1ed43c780150e5a020c389852100bd020e3c780c3000e1f4c192820f00321f3c3da802f002a1cb40bc8297016a1dbc161809304aa099c10c80a50fce0a143738082816b001c3af802f00321f3c17b8b30810724043d4402790c20bdc5368822800f00643e7802f002a001c013876f0b460a2c17b87ed10ca07c441140278f6a00643e7800708960054396849f0f1e030c2b882c3012609543288048800f030c00c87cf0f6a00bc3c780150e5a066404180b50e26114c13080270ede017c29387a9000e169c3df402785160bdc1a5400787de0224107822d0586029c1a48837029e05241908007004d02d63da8083005e00643e780c30ae21e3c00a872d02f20a5c3e3805105ee1dbc12a879d0c8e1f9c40188eb0dce24043d485a7050a1efc052843907de1ae40e2842481071e3c061820f045a1ed401780150e5a00643e787d10b2a020c29387a90b4e1efc05a871302f20a5c142847f01aa137406340d58d4e22b435087fa816b0cc434f869281071f44017878f0186083c3da8351002a1cb400c87cf016a1dbc02f82550146173c38987bf02f211a404140b58f6a005439687d1094a1e3c2ca82cb005e030c10780190f9e) (ReplayFast.packedGroup 6 0x1294049862a82af0bdc050414b82e61cb208bc4b9022d052650b872c828b1e3c0c38216809f02ec1b6402b809e00aa0a0c45f0f5d04fe0f38b4482770a043de867f0f260cd4055836881530a8c112407b815201ec065400f907221e40074135864a210a091c2090f0503fe0c0815305b207d2059c0b3063103ee16282c900a21dba002c5250009035e0c383e2815b17342ed85d70fa602b407f87830f361ed424e85a1008a1dbc003807f16722c9441884cd01f61c4c10e872d01ae05ac16d83c91406165457f40fb893a01fc226808f04d22a0c35f893306f6185c3588af9132e1e3c162831301f6205c2a183f101ae26cc1ab872c81ff1684056804501d71dbc3da805d800e017205fc64d0ff2193c40a807f0f522c844bd8910815b17343e985db0f3624a405680bf08ee001c3f084d2817f02b43df85db0f3624a4389800700fe162c3808a2f0b0e0934379878316ee147c10480af032a2ce411e86550fce21e4325881e815b176c3cd846110a202b451785870de61e0c28f8209016b2144126846100fe06542bd40ad8bb61e6c2308a2f0f062144379807f0c8e1adc4da85ad103d01fe003874480eb15c4130807480a304d43cd80510f6a00443898051008a0a5452d405180a204d43cd405180fe15fc18d80510e42022e397884880ff01fc05a808a80ff01fc110884901172b4c028407f8afe2b9c1a88051044a162c4288a5b00fe10cc23b884d0f1e2c1c266808b028202b2045c5db0f0e1c5c3e187ad061e286c04540ad8dd604fa028c0eb0e5e1f440a280ff03ca0a4c273824d017e03ac028807f0f1e1e6c13e80ad029503fe075872f008903ae40e87d1028a089409187b508e604ec07580ff0f1d04ee26c849281d70524112829504fa0514126829302461ed409d8157015b1e0c15f85950afe1ffc107830f03da195432b865f0d020aa415587130b7a1cb40758a3914fa07bc0f3853f0159055e0a281230f6a08940a5c4730b0e0a4c13e853908e6161c3df874f09b60e9c1d18503085e034c2ba4149817e1e6a091c3fb008902fe0a2828f0092048c05f407d84ba01f20a2c145029201241124149828a1e6c2bf81e50b16120412c41458afe0a3c40441438e5e184a09fc5690e0d04ee25b809d09c9009e1fd87d102761f4c0a1871300221e6c17b85b510c2009c2f4813e804f0fec008879b019a009a0a1c3fb00021f3c3e88295028a050c52d414591961f420a1c0070e8a0fec00087cf052a242c3df83ef10b2120c3d485890a3e10cc396849f115504fe2db8a710b6a04b4262413b8fa20fec00087cf04260c5437985bd10ee202209bc54d0eb904d63fe875c814306d4050412d836a07c2095c7a70eb9048e393875c822f16643ae4115836a1b0a07fc0ff0eb904464df875c821b2acc3ae41018a0e1d7206cc1b70eb9035e2ff875c81ab27043ae40bf94321d7205dc6ff0eb902d644e875c808301043ae40ab83ee1d72053c3050eb9011e0da8046814b06d4101404380861d7204fc54f0eb902560e3875c811b06d41844083836a0c2a03fc2e70eb9019e0ff875c80c70be43ae405b85da1d72028c2ff0eb90126179875c808b1ed43e8802f093a00043e780450c4e01443ae8049056e2822028c7fd0f9d012600383c90e8901163e8802f00632b4c3cd402f80021f3c3da802f00621e6c00884e70e2500c63c180070e8a1c04147868b0866120423e87bf0e261ea41f780af04ba008c1bb8a1100f202244a5872c805f00043e7802f0f6a001c22b827d10b61c4c23380110f3600c444782f3026a0302017c0010f9e1ed43e988090b261a2c3df802f0f0628bc21984810e2600c415b82f505e61cb42ad875c806300044d387ce805f00043e788090f6a00a43898623000e1d1412e868b0f7e02bc14787d3068219543f9833111b21cb2014c4e70f9d00063da8001002a168c014844f08721ea43df802f0f36169c598402f802a1bda014cb370e2600bc37387d1000e1d142978aad005100be3e880070e8a25fc37b879b13ce21043c140298eba0bcc1468224802b005401480b50f3500a600a856d000e1d1429480010e261ed431982710fa6206c180875d02e2061444987a908fe00a43df838f0872160c2b981a50f060fac13d87cc805311fc00387450f0214ac3c180258aae02ea00ac0010f6a005400cc5dd0f350056389857f05ee00543c1817f075d005600387450a5215b4225825f0b061b9c43c89f70fe61bc431b819505ee1c4c1468a5b044e0614512848b00f20ef444581a109e60f1c24b81cb004900063da80010fa2001c3a282750ada14a42c686f10bee1b9440186e700221e6c22989f900321e0c0ca8015136e179c01487d30fda175406688fd13d21cb42f8808913c100a6003874504ea15b43728803032a26dc2f3875d100e267c05d86f10c6e17dc29486d10ab21e3c1158079024626540f9882480330044369879a802f00744f140018f6a001c3a282750a5215b42c686e710f224b43da80110f3600043c18a7f0eb900063da80070e8a09d422985710a52163437286e7000221e43f9853106ee0842000c0070e8a005413a8571032a14a42c686e5100626dc37886370bee201c05d8453002e08dc28d80af01560e2c412867903a200640004017800e1d1400a82750ae20654294858d0dca200c37886370bee201c47580bb08a6)))) (q (q (ReplayFast.packedGroup 6 0xba0fcc2030e2607e4001876e84e71dbc132c0030e250576132815d040607e403b415d84ca057437b879e84e3061c297837713561342132c07f0f36057413281cb164a09c43da8475040a0dcc3e8875102e615043c7820b042109c613281cb0f9e115c0de878284cb1dbc27387d5040607e60fc85b682bb2cd40ae40df89fe037c0df86dc82bb0574130c0290edd05760ae87ce84b7115c3c14259964201fa0aec15d0f6a115c12ac05d0f05093e0f6848e84970a0c33e420d8d4e0832124c47d145d091e0a5898903f60daa0b0c06305060582121c06302d60a6c120c37106d608fe0f180ba847b01e408c423182ce11d404c82308477059c1f483eb144d08be3ac836d03da02ea061c4ab02f2030a10dc0e706d9083607387588383073c247411182221b5405540e182f211fc07084a2805711e4015416f813a08340b3841708e208ba02dc1f70382016c05d805302de0db210cc1db02410586088816102de02ec41040ab86d20dac055872283d70bdc309828f0c86086a062c219045206fc25a8755018a0e9c28040fd81362d2a02dc1eb00b603f41584239837e1d6211bc02304ea090444a86e0846b076c0f8423380da2492118c22f0409089e04e8226841b0274106422f87ae0472115c3d3070908a60df86aa80eb083c03a4225829607dc1b840e783c6077c02940dd81ce037423480c684471e3c160876e844325f439b825f0ec5086e4e9883e843311740df842e842f010408d400f8de2003c3734211830e2354289420d82ce104a102c09902ce10420f9c55d144d058e10085b6820f07cc530875880df13fc037816300a50236083808c8107041c041411b82361cb208cc1190e59029e053872c82c7058c3964203897a1cb20b0c1610e590106020872c82df05bc396416b82d61cb2100c4c10e5907fe178872c83f70b8c39641f986061cb20fbc2f50e59025e04b872c8087010c39640fd81fa1cb20fac5bd09c107ce2e187d283e317143e941ef8b921f4a0f6c4dd0fa507ae1a387d283c70cf43e941df86761f4a0edc3390fa507661a187d283af061c2fe40a980a202a20e8c26b163d06f6008859680eb111c03a40e383a2038a0c0c2c5062505b62bc86688043098c010414d85b6131a09fc5710b39043e1298566816715f405940d79506035a086c281066d04265ad807e81ff09a40de40f784a21db207ac57d084502f623f80bc81e7072c11f40ed800e2ce2068c0510f9d00b622d87a8803f09c403f401788ea217a005c0150edd000e016831b0fa6002c00887b5002e1d442a08265003e04340f481cb0f9e11cc2c3851f000606f4060c64d0ff2122a00bc01700221ed400588c50f1e00b4132831b0fa6007c00580f50219005e0ad802d04ca0c6c3e9801f001604340f480110f6a072c10983510e5a03fc0de85ef0cd60d7400b82a5021e212200bc265005a0c6c3e9800b021a007c0f48011037a19343fc85f30c8e201c043818100da26d429288f30a32152c2a289eb002e143c195837f0bbe04a4076820d07f1002e3e885db0fa228d4005802d04ca0c6c3e9801f033200443da80c904260d44239858703ae0e0429c400b80221ed4005841500221ed42ed84731469002e2ed802d0636076400887b504ca1f4c00f81990192084c1a881e5053e002c3c7834301ee0d3c06084e8801700b418d87d303b200443da84730b0e147c03c8265003e06640e5821312a6193c32685f50ff2034459c89b50a1e151c2a1840f092a12dc39681510212042c079800b06fd0346132807912a600b418d87d3003e00443da84730b0e147c01183910c9a17cc32786830c3600443da838d027e05b43df8445071203444ea839b073a05341e183e483b300b43e741cf89b21f4a086c0110f6a032401681cf1626073c25781d9021a1e3a0ecc5410e26099418d87d31076007a0ebc47303ca13ec14f41cf877e027c3ca41cb85721e3c167872d059a285a0e3c109021600ec39441c5859a1ed4008859700fd070645f87d280b7016c39640038e5a000c11a88c30f1d06fe26d87d2837b021c2c241bb910e245c1dc41a988ea06a208ec11d0e5906de14084a2835f264c0d741b584a2207c36b86de835f06f40dd803d035d06c60008076835b111c3df41ab85b20c7a0c4c2a9055606cc0798188834b0b140d284a6835312a420940c389ae030a099c4530e1d034e04480870ed1031609980d3099603120d3c73903321d8c3be877f04d6130c565843911dd069632386210859068e0cc818709860b520b8c18d0ade111c13683b5158a1c240b841978a4215b4558418f811e10ec1f7856312bd062e000876f005a1dbc3e880a30f69059603689da813b027439640cd89061c02052c18d099101c6036826b062d01a62bf831b0f360a6c10e872d014a1f44066858f0a3e05ac033806900e205f42e682db01ce141403c84950c5503362e68480814b05ac14d800700fe0bf448680cd06d60dc43df81db07de0294038818b086a063c24187a9164205920c7c90d053628bc210418b890212f42824189877618e20c1c75b0e5900fe14d803e82ff24ec40f8079056e039c070c96b01c105de05687d0822f045c33885b6800b0944002409981321cb2031c0630e5905d60048b2682e30b340b84173918a1cb20b8c2d90ea61cb20b3c4b70e5905961bb896282bb059c396415985ba) (q (ReplayFast.packedGroup 6 0x14bc2b88351061a262407380550ede0b7410481450f1e191c3268595100618842f987f905560aa435a86c711fa03bc092804b1002191431c80cf0366002400b405782f21c4a020c3eb06b500a6116800d00520004009822d00520034031814b06a2015c39f87370e06028c1178063029626240f180e703be02ec020837080af018c0a5805706da02ec0f6876f031613fc15684331315015e031814b045a15fc4c481e301ce077c05d83710542062c020c041023a085c06d813d00dd013609081790502076c1b7836b010604540ec81c1169d00fe0bc84750d120134015880b018d00363e787d1007e003403f80130e561e0c009808d0ede015c04382dd03ca09340c3821f0c8e200c07c851f041202d40cd80f680af004c4948712807f1f3c02287d1007e1dbc006801300ae016c03d873f0e720294125843b0e8101ee2a482d904d21e0c3da824b094a063c3df405b801a1dbc01f80570a92063403d8b2502b1015e104805704a601fc2a482d90bc9015e2a4818d0026016c39f870302b20a6c28f805680b708242a482d904a2179201fc76f001a004c02d87490f72061c049803f0f0e076c125828301561f0c09584090c9e205418e82490f5900fe3a480d70e920034049893b0c9a1fe42f9864710062c940098717007e1e3c1618091072227dc0eb40918e92094400987ad121a10dc3e1405b802603ac03f876f05ba061c02d826901a6087c32788150f061ed412584a5140e1efa02dc35100f6011e10e8712806b08743da400d8026052c006803502ce016c0fb809d023a1a3c238850507d60f9c023408d851e079202dc76f00b61f3a040c167029611d404c8281040a141420c83cd07520e0a02dc03500261cac3c18035001a1d1410487d102ce11cc07c851f03ca093416d854914ae084201ac013006a016c109821903aa0a3c3c2405b8f9e01fc3da876f00b600343e8807d84d2063416d88ed0c9a1fe4496405b806a016a03dc70d08ae1df202dc25b0e2500d60228034806707dc0a58097051a0894070836b0f8a00cc06e40358f9e1f443b78035001a01fc10482530a920b6c2f24035801a1f4401a871308fa15243b782db04120634036801302960a6c1238b250f1e142c2ca86b70d821aec0e188390dfa05fc58085af07fe1cfa01ac5490ede0b6c0098259006a0a6c29c8056806b0824381870d0e1609441bb8210801b004c0a58063001a00d4014c0130296018c0b7802900b60a84080823f06e1016e0b38013029611d404c8231040a141408c83a901bd00a6009814b00c6059c23984ff0a0a07b405d823b04350036009800d00c6052c0148785006b076c1b6824f017500a60b0878280372cec39c400d8036004c03d80510f6a1f5402d878f041e165403e800d037e00a2006c07b00a21d1c3ea801b00261ed402d878f041e165403e81bf02961eac00687590026016c031814b03c6039c05d8041006a085c0828551012900d606484f90069003628184ff07be1254006407d8e8e004c3e08063029601f4186822e80b7262402d407b80361dbc03f80d70f6900a6232820c804319b451e86550e7e1f9c40f401f82c21c1a00dc7130026090c3e740178a861422009c00700fe05743cd80290026005c00d802107f6007c38987d1096a1d442a0812d00f611740a081f280f70b4c0f481850a5e05443df81f90ade111c2c186f10dce17dc31f8879010a01ec09785df0a19008600980170f3600a413981430fa1006e3cd8013005209cc00d86090f9d006e3cd80290026057413980170e2600840f4808108e6161c00d87d10c4a03143c78a390f7d02060a887d50f0a1894356878e80ef111448e402180a202a439787d4802f1e6c0148013003e176400b401f849a079458e40178f3600a40098273002e006e3e786090f05005e3cd80170a92297200bc79b0026034413940138052008400980fd0f05004e0ae879b0052006c00f8021013606a42978013096a18943a886130622005c3c7854116060adc3df8373061e083c0c2850d0d6e06bc310859e8027004c3e8402180ee006e014879b0036093413182570ede190c07e87848037098401480130f36072c59287d10f9e1d4400d84570a8207a4506878280371d442a084750036027c3c783bf04161c741b98210803702dc30940138f361764014879b0026098c3b784e701fa1de2009c5a100521e6c0ae801309ce026c06881a903d2008400d87848043026c05c8b47011a2d3c0ec401b81a2152437a401388ea03243b781870f9e20442c387830a3e03cc323880700261efc1148387133d004e0c380f30c9a17cc32388030026075c0ca817506a5004e0c380f30c8e200c10480b30c9a1fe42f9864f0d06008400d81e706b21ad4363895d033a0de404880130a260f2c1f2839f083e0e6200dc8eb0412061c03680cf033e064400d85eb01020fdc05886af0c0a03c426a80f5072a10a2014c79b0f6a1acc0d8802904fd06be10782d303d21adc36088030c7e02cc0d7428b84c61dba13fc7b5036209fa142c1870e2909fe13d84570f9d09ee12a876e83b3076415a427988a609960c3852f00e21bc430c88390a8207420aec07f02ba099400f879a84cb1e6c0ae826f0e261e6c0ae826304c108de068876e83f307a419f823682bb05743cd81f90fa205743cd82650ede09e43da8167013a139451a427987f6) (ReplayFast.packedGroup 6 0x14840cb858305aa152437881b90e92081c3c3401391421f3a001c00300fd004604782788007000c00c800880070084009879b00221ed43e780030ede022c0c281e904de00240ad80310f06216c13e846108ee10343df87a90f1e01dc4e282ba8063000c3b7808b0012056c356878f05d60282010c0090f361774389802100622b9c3e7403180260024010802d8b42009c3da40218f360084004802d0bba0024145876f00621ed438987cf030a07a440887830ac219342f988f280630b4c0aa81e9050a024c24f864f0bde17d43358a4d02160d7401d8039007a049c142864d0ff2191c403806d05a614940de8519144a1ca4195402d8f3600242ee879b00261dbc389802d040202640b985b30f1e150429e864d0ff21f3c23d841111ea161a016c76f00261e6c01685b30b6e15040ff8a5f0f1d00b63da801300121e6c0108713030a125401680310b6a07fc3c7853d0f9e0a242198483017d00c62d880a0805b07143c140218f36002401680210f36004c3da876f006216cc25f8b13077d00c606c878f0a82297a010c79b00120084016c5dd01a100863cd8009051617743b78021050a193c40a87130376095414487ce8043004c00dc0a70b6a1cf42db40178896024c24f89690465004e0188009800e0022006c26b00fd00260048017005a0912004c0130012005c00687bd0036148401980210ea200dc0048013001a0bdc3b740378a8208e40b887be8067004c0048017047200343de802d0e2605e41b78115004211d4210805303ba07c2010c013002e002400682f70036148411c82e50f7a03ac01b401b805a006c010858b0f9d0096592850a804311cc3e7401b8026002400682f7007e1c4c3b780170f7a00b43e7858b08fa015c00d40178012004c00682e505ee2e3c3c787bd056e00b418681db03c6039c0ef836306c200842908165044200cc00b81bf004a160c3788839129e1dba00bc5210afe012c3a884b50a82005c316807502e21d8a019c7130066030c0df84690e760efa019c713006611d425a8505018e01ac072403380fe0b9417b8b8f0f1e1ef401b820f0e26088415b8351030a00cc02087b50ede23bc138882c806700dc3898221092a1ed4019852d0edd00860098009001a0bdc3b787cf0026076c186800d056e00b40f2867d0e3e162c389847d126e008400dc01b0ef90036009802d009a00340f8404d80260024073817b005a0dc40508066809704cc01b80750c5900b6003824d0012004c01681db05060a0413b82390e26012c02782e506ca1e3c026806f0ea22dec1e88505086611c412c87cf0326016a037c7cf0a42064c099805b8b061bc441c82870edd013600484b50099013e00480a1009501360098009091e13bc27681db047214dc1c7822b0f9e0424005404b802600240ed81c1091e1ef40258b030b7100b60168759039e0134004802d009e1e0c02bc01300120bdc3b78b8f03e2155c0d5807e809f1d0c2db404d8012004c01687bd0b6e1d64025c1ed09e2013a01fc49b002500de0d3877705821d8a019c78f041e059406480550e821dac0a281870586024c323864f05aa17b413388030bea10cc3d288fd0e4a0fac0398505006e1254085811f02bd00b60098009005a0d7c050402d86be045a00bc4330ee200b2006c36b06d205a43424009800e1f4403f8017001200340098033091e00340048017037e09d429787bf088e15bc5574033802600fc0198758807f076c073803f004a14bc13a87830ae22aba01fc1db006706fc36c82750a5e06b455740298f0624bc3df401780fe00240068013002e123c009800d0012005c10c876f00260034004801703b607b405d8029037e09d40c382dd010e087c3f386e7035a01c200bc013002e1d643c1857f019207b405d803f0e46072427a84f1028e00a40df86d904ea14bc019876f0096160c37885f7010a0004209807913c2032c242893c809706fc0d6403f86de0db402482a0806700a413a852f030e0b7410481ad11dd005e009878301ce01544c4830d04ea14bc1a88571002e00942c186e50de2200c31b80330f1d005e2b8830d04ea14bc0df81ad0b061b94378880311d618dc00b8033841e27a447e864513d6219a012c4330d4e00b200bc4cd037e1e3422380af0fb100263e8871300fe004c0128009002e00cc02687828067005c012801302f20024006803f00660a041b581f70edd00fe0c2852f002605e42a482db04d625e41da8495086613fc0df878301021ed421c87be806700cc3b140178012005c00940258012009438940298296018c1b640258026005c012848f0f0500960bc81ed01760dbc1408782802f076c3c140098fa201fc00480170e260034014863508ea004c0bc822d0ede009434481ed037e031a014c0010051005e0048713001a15c412f852f061a004c4c480e700aa005c116804b007e1dba025c0e70a921ed409f87a907d6062c1ad40298ede14bc12f85490412053416d83b70422100c3da4017830a152410488e7029a0b6c323864d0b4a1e3c10888030c421fe415583c511fa1b1c512812509121a1a004c7d100260024389804902f20a34120400980fe08b400682210052004c0048017017607b401240178052004c0068057045a0884004876f06da1f7c0a2878f0c8e005c012c02503dd005e403836d056e0edc2b881bf0f7e267c20e86608013))) (q (ReplayFast.packedGroup 6 0x147c4fb802a802300043e7400f80160024017400d841e000c19285770b36001c401862111fa0622005c00100fe066400186330f36001c0058187028a19343fc8025000e000c319879b0a821f443de813080171dbc028804910361f52000c0090f6a003c03f800b04d6001c0008063049a097c08881d48017000c2e587d1001a00040a5800700c601fc001856b0012005400582030b7203b401185411606192406187a90f7e11fc21c84ff068a124411e400d80fe002438987d10022002a000c0090f6a00340048000801b003400980030ad600243898453011201fc29782750b1a1b9c010801d030e24ca010c0130e26000c2b5807f04ea14bc2c686f110720224229800f0012001c24a801d03a2017c2a0812b0b721f42009c0090002000c2e5807f0332003c0038013044209ac09d8772802701fc004801d0042004a011c13b0f05008634687d0803b002c3b94013801e001c04987d10f7a09942dc84391606030c3df4009800600244028009001f07f40014009801224a400787ce801301fc003800f00120084238801d02ce018c0a580130ede1f3c28280d507d61e0c011878f01f600ca011c063054a0cbc156836c803b003c00e872b0f9d00760078007046e001c03f87130f060974001857700120d440c3810f0c8e193440188070be61494460819511e614641938b27003a1912010c00f000e08dc00780070042008c0b087ce804701fc38987a9004609a4010814b000e018c0b3818700da2c8400180090b260d443c18123004e1e3c16284a7064a06940da86470c9a074c40186210be627a415580cf0c8a03a402a806102360464021807907da1b2410a40278042001c0a4402180fe061c5908009001e0d4400382dd0e261ea413480870046087c327864d0bea17cc3fc80cf0342073401380290f1e00b40c38020805b2814322814f00b100a657c87ce804f01fc38987a9010e0af43c140218b56142a009c0070092052c0b7400f8006172c004c0070fa21ef430940078006003c2e58007001e0024017800306361e6c04687ce801f002400380030c661e6c00780010cee1f42007c009000618cc3cd80070fa21f3c0f58012801b172c00140098032000c2e680090e2600340a9807f030a000c18d879b000e1f3c14787d1004e0bdc3f687b510a2150408187bf0882003c4d38782801f0b1c03f822d04ba083c19280290caa196431d865f0c36264c04283da801b001c3e7800306361e6c14781f7001a16841138044801b1e6c0fb87d1004e0082004c00306361e6c00387cf125200b402240078ede002400185cb000e00d416c818d00620024389826d0f6619343fc87d10a4201fc30f800e800f002400185cb0012003401880030c661e6c0bc803505b2063400480070fa2148403f8037050200e43d482710f6a11d425a8a890c6213fc47c81f4807301fc08680bd05ca1efc3c781450416193447787f90872187c3da403780fe00d416c878312ee19343fc8031031a009440c8016806b000c00485cb000618cc00480190f361f445c781828063002400cc5d100050016002879a801300243b7800306361e6c01887cf00fe1ed40be8929003100ce09a8002806300243b7800306360fec03f803502fa006638980c101fd00263b7800306361e6c03f80190a920b6c00487cf0f6a24a43898269015a11cc51781230bc90026001831b0f361f3c3b7807f003200240a583fb05b6164c0cc818d125a005c1e486c100fa0a0c24a88390e261204019858f0a0a07ec29c83ad0f1e19040db401980060c6c3cd87d1171e00843e783fb00321e0c001831b0f361f445c7807f0ede06341418a2f137a10cc28f80330e2609a408486bf15b60dec1be8139006100ce141800302d60dac1b88069022500c63b780030f1e088c47d820b0bca191c2a2802b87e60fd200cc22d002e000c18d879b0fa22e3c0b140098b9a000e00480030bae000c00480ad0f9d0016494803480071f4400280030f7a16dc3cb848d020d005e13d87b4801f1c4c00887b4800b002400785a3000a003c03f81990426005c022400f801e001200bc00306a21f3c37985890b1611dc29c40058012005c00285a2802f002400281770f9d001603f80050006002400b876f05b2149438980ff02a6021c327864d0bea1fe451286fb0a82152c59f85b30f1e12540e340178006004e5c780a0800b0024002801300fe066421585a30f9d004e00181570009003e0ab8002800b002400985a3002601fc3b7818500061484007838d019200241358019002e001411a85570f521ed40b68ac30f7d0016004826b0a420b64001800508aa1fac2d481a280330664001800902d62e3c00c81db131d004e03f8199001e1f3c00185391055003e00780030012004c03f81850b4608643c187ed0a820bdc146825f032e256422581e10f6a0da401580e68027003c00180cd0f9d003e00480030062032403f80330ede0614009852105b209ac00b826b0502076c2908391001e01c421f890f0f7d00ce1c8876f000b0b643c1818d0412207c12880051086191c32685e5100617cc2a280f711e604a40714031800605ac003800900261dbc00c81db0502168c5c7836a803301fc1358783003201745c7802182c61ed200cc521031a048c00c8433087e1e0c31a87490f8606542bd862f0c8e1adc479881f03721bea00cc18d0ada) (q (ReplayFast.packedGroup 3 0x243e8400180320002002c00100061744004800307f618cc00080070f361f3c028876f0fa2006c00287130212019444387bf08d628bc00b400980061734000c00100121ed2000c07f001a001c00880510ede000c31980010f36002c1288269008e007a006c01100160934321400b800618cc3cd800b0e3e0042005c007000618cc3cd800b00220584028827a8017000c319879b000e002c3ef800f002200343c1400f800618cc000800700fe0044028876f01ae011a006c2830221002e00186330f361e3c03f800b094a0b2c007876f012605140c087130c8e19342a1854715061fe400687a90f06004423e82830b1e) (ReplayFast.packedGroup 0 0xa1ed400480070006000409b88048013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296178 : (runProg 6 (evenMask 217) (s2296178,get4 s2296178 0) p2296178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h64 h66 h73 h113 h120
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u50 := (R (R (R Z4154 u56 56) u114 114) u120 120)
  have u51 := (R (R (R Z4158 u56 56) u115 115) u120 120)
  have good : Claims4 f s2296178 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1225,Z2126,Z3382⟩,⟨Z446,Z1426,Z2268,Z3656⟩,⟨(R (R Z646 u69 69) u73 73),Z1544,(R Z2485 u128 128),Z3881⟩,⟨Z875,Z1749,(R u64 Z3069 64),Z4043⟩⟩,⟨⟨Z160,Z1326,Z2191,Z3445⟩,⟨(R (R Z488 u66 66) u73 73),Z1444,Z2345,Z3718⟩,⟨(R u7 Z713 7),Z1564,(R u51 (R u50 Z2649 50) 51),Z3964⟩,⟨Z994,Z1845,Z3158,Z4078⟩⟩,⟨⟨Z287,Z1373,Z2230,Z3545⟩,⟨(R (R Z541 u67 67) u73 73),Z1505,Z2374,Z3783⟩,⟨(R u71 Z749 71),Z1591,Z2753,Z3991⟩,⟨(R (R Z1124 u82 82) u85 85),Z1905,Z3231,Z4144⟩⟩,⟨⟨(R u7 Z342 7),Z1404,Z2252,Z3596⟩,⟨Z595,Z1528,(R Z2434 u103 103),Z3841⟩,⟨Z787,Z1634,(R u57 Z2922 57),Z4016⟩,⟨Z1182,Z2029,Z3318,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1239 57),(R Z2141 u58 58),Z3388⟩,⟨Z453,Z1430,(R u37 Z2285 37),Z3665⟩,⟨Z675,Z1550,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3945⟩,⟨(R u50 Z880 50),(R u51 Z1773 51),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4049⟩⟩,⟨⟨Z184,(R (R (R Z1338 u82 82) u89 89) u122 122),Z2196,Z3463⟩,⟨Z497,Z1469,Z2356,Z3724⟩,⟨(R u7 Z722 7),Z1577,(R u51 Z2656 51),Z3972⟩,⟨(R (R Z1018 u82 82) u83 83),Z1857,Z3167,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1391 u83 83) u89 89) u123 123),Z2234,Z3564⟩,⟨Z546,Z1509,Z2380,Z3791⟩,⟨Z759,Z1597,(R u50 Z2771 50),Z3997⟩,⟨Z1129,(R u37 Z1912 37),(R (R Z3262 u123 123) u128 128),Z4150⟩⟩,⟨⟨(R u71 Z366 71),Z1408,Z2256,Z3615⟩,⟨Z599,Z1532,(R u64 Z2451 64),Z3860⟩,⟨Z794,(R Z1654 u128 128),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4025⟩,⟨Z1193,Z2052,Z3324,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1251 57),(R Z2165 u105 105),Z3424⟩,⟨Z457,Z1434,(R u101 Z2317 101),Z3692⟩,⟨Z697,Z1555,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3953⟩,⟨Z922,Z1818,(R (R Z3104 u122 122) u128 128),Z4063⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1355,(R (R Z2220 u105 105) u123 123),Z3509⟩,⟨Z509,(R (R Z1496 u89 89) u125 125),Z2365,Z3759⟩,⟨(R u71 Z733 71),Z1582,(R u50 Z2663 50),Z3978⟩,⟨Z1032,Z1866,Z3204,Z4132⟩⟩,⟨⟨(R u71 Z330 71),Z1396,Z2238,Z3570⟩,⟨Z572,Z1513,Z2389,Z3821⟩,⟨Z770,Z1606,(R (R (R Z2800 u114 114) u117 117) u120 120),Z4001⟩,⟨(R u7 Z1139 7),(R u101 Z1934 101),(R u64 Z3270 64),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z1412,Z2260,Z3632⟩,⟨Z606,Z1536,Z2465,Z3864⟩,⟨Z799,(R Z1658 u128 128),(R u57 Z3003 57),Z4031⟩,⟨(R Z1205 u56 56),(R u57 Z2070 57),Z3334,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨Z156,(R Z1311 u58 58),(R Z2169 u122 122),Z3436⟩,⟨Z479,Z1438,Z2335,Z3712⟩,⟨Z701,Z1559,(R u51 (R Z2616 u49 49) 51),Z3959⟩,⟨Z970,Z1841,(R u57 Z3117 57),Z4072⟩⟩,⟨⟨Z261,Z1363,Z2226,Z3524⟩,⟨Z525,Z1501,Z2369,Z3776⟩,⟨(R u71 Z742 71),Z1586,(R (R (R Z2696 u114 114) u115 115) u120 120),Z3982⟩,⟨Z1091,Z1870,(R (R Z3208 u125 125) u128 128),Z4138⟩⟩,⟨⟨(R u7 Z337 7),Z1400,Z2242,Z3578⟩,⟨Z583,Z1517,Z2411,Z3833⟩,⟨Z776,(R u64 Z1615 64),(R u51 Z2824 51),Z4009⟩,⟨(R u7 Z1149 7),(R u101 Z1939 101),(R u64 Z3277 64),(R u7 Z1149 7)⟩⟩,⟨⟨Z440,Z1422,Z2264,Z3644⟩,⟨(R Z621 u5 5),Z1540,Z2472,Z3874⟩,⟨Z803,(R u50 Z1728 50),(R u57 (R u51 Z3013 51) 57),Z4035⟩,⟨Z1213,(R u57 Z2083 57),Z3351,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z1231 u120 120),Z2128,Z3384⟩,⟨Z450,Z1427,Z2269,Z3658⟩,⟨(R (R Z647 u69 69) u73 73),Z1545,(R Z2486 u128 128),Z3940⟩,⟨Z876,(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z3076 u58 58),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨Z161,(R (R Z1335 u82 82) u89 89),Z2193,Z3446⟩,⟨(R (R Z491 u66 66) u73 73),Z1445,Z2346,Z3719⟩,⟨(R u7 Z714 7),Z1565,(R u51 (R u50 Z2650 50) 51),Z3965⟩,⟨Z995,Z1847,(R u64 Z3160 64),Z4105⟩⟩,⟨⟨Z293,(R (R Z1388 u83 83) u89 89),Z2231,Z3547⟩,⟨(R (R Z543 u67 67) u73 73),Z1506,Z2375,Z3784⟩,⟨(R u71 Z751 71),Z1592,(R u50 Z2758 50),Z3992⟩,⟨(R Z1126 u85 85),(R u37 Z1906 37),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4145⟩⟩,⟨⟨(R u71 Z361 71),Z1405,Z2253,Z3608⟩,⟨Z596,Z1529,Z2435,Z3854⟩,⟨Z788,Z1635,(R u57 Z2924 57),Z4017⟩,⟨Z1183,(R (R Z2034 u39 39) u56 56),Z3319,Z1183⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 Z1242 57),(R Z2143 u58 58),Z3390⟩,⟨Z454,Z1431,(R u37 Z2294 37),Z3666⟩,⟨Z678,Z1551,(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3948⟩,⟨Z881,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4050⟩⟩,⟨⟨Z185,(R (R (R Z1339 u82 82) u89 89) u122 122),Z2203,Z3469⟩,⟨Z499,Z1470,Z2358,Z3746⟩,⟨(R u7 Z723 7),Z1579,(R u51 Z2657 51),Z3973⟩,⟨(R Z1021 u83 83),Z1860,(R u64 Z3172 64),Z4111⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1393 u83 83) u89 89) u123 123),Z2235,Z3566⟩,⟨Z569,Z1510,Z2381,Z3792⟩,⟨Z762,Z1598,(R u50 Z2772 50),Z3998⟩,⟨(R u7 Z1132 7),(R u37 Z1915 37),(R u64 Z3265 64),Z4151⟩⟩,⟨⟨(R u71 Z367 71),Z1409,Z2257,Z3616⟩,⟨Z602,Z1533,Z2457,Z3861⟩,⟨Z796,(R Z1655 u128 128),(R u57 Z3000 57),Z4026⟩,⟨Z1194,Z2055,Z3328,Z1194⟩⟩⟩,⟨⟨⟨Z61,Z1288,(R (R Z2166 u105 105) u122 122),Z3427⟩,⟨Z459,Z1435,(R (R Z2325 u105 105) u125 125),Z3707⟩,⟨Z698,Z1556,(R (R u50 Z2567 50) u58 58),(R (R Z3956 u56 56) u120 120)⟩,⟨(R u51 Z924 51),Z1822,(R u57 Z3106 57),Z4067⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1358,Z2223,Z3510⟩,⟨Z512,(R (R (R Z1498 u85 85) u89 89) u125 125),Z2366,Z3762⟩,⟨(R u71 Z736 71),Z1583,Z2667,Z3979⟩,⟨(R (R Z1046 u5 5) u17 17),Z1867,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4133⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1397,Z2239,Z3572⟩,⟨Z573,Z1514,Z2395,Z3823⟩,⟨Z771,Z1608,(R (R (R Z2801 u114 114) u117 117) u120 120),Z4002⟩,⟨(R u7 Z1141 7),(R u101 Z1936 101),(R u64 Z3271 64),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z386,Z1413,Z2261,Z3633⟩,⟨Z609,Z1537,Z2466,Z3866⟩,⟨Z800,Z1712,(R u57 (R u51 Z3010 51) 57),Z4032⟩,⟨(R Z1206 u56 56),(R u57 Z2074 57),Z3335,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨Z157,(R Z1312 u58 58),Z2170,Z3437⟩,⟨Z482,Z1439,Z2340,Z3713⟩,⟨Z702,Z1560,(R u51 (R Z2618 u49 49) 51),Z3960⟩,⟨Z973,Z1842,(R u57 Z3118 57),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨Z264,Z1364,Z2227,Z3528⟩,⟨Z526,Z1502,Z2370,Z3778⟩,⟨(R u71 Z745 71),Z1588,(R u37 Z2703 37),Z3984⟩,⟨Z1098,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3209 u122 122) u125 125),Z4139⟩⟩,⟨⟨(R u7 Z339 7),Z1401,Z2243,Z3579⟩,⟨Z588,Z1518,Z2414,Z3835⟩,⟨Z777,(R u64 Z1616 64),(R (R Z2830 u39 39) u56 56),Z4010⟩,⟨(R u71 Z1163 71),(R u101 Z1940 101),(R u64 Z3280 64),(R u71 Z1163 71)⟩⟩,⟨⟨Z441,Z1423,Z2265,Z3645⟩,⟨(R Z625 u5 5),Z1541,Z2476,Z3875⟩,⟨Z804,(R u50 Z1729 50),(R u57 (R u51 Z3014 51) 57),Z4038⟩,⟨Z1219,Z2117,Z3352,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z1232 u120 120),(R Z2138 u58 58),Z3385⟩,⟨Z451,Z1428,Z2271,Z3661⟩,⟨(R (R Z651 u69 69) u73 73),Z1546,(R Z2487 u128 128),Z3942⟩,⟨(R u50 Z877 50),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3098,Z4047⟩⟩,⟨⟨(R Z163 u3 3),(R (R (R Z1336 u82 82) u89 89) u122 122),Z2194,Z3456⟩,⟨Z493,Z1447,Z2348,Z3721⟩,⟨(R u7 Z716 7),Z1566,(R u51 (R u50 Z2651 50) 51),Z3968⟩,⟨Z996,Z1848,(R u64 Z3161 64),Z4106⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z1389 u83 83) u89 89) u123 123),Z2232,Z3550⟩,⟨(R Z544 u67 67),Z1507,Z2377,Z3786⟩,⟨Z754,Z1594,(R u50 Z2760 50),(R (R Z3995 u56 56) u120 120)⟩,⟨(R (R Z1127 u82 82) u85 85),(R u37 Z1910 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4146⟩⟩,⟨⟨(R u71 Z362 71),Z1406,Z2254,Z3610⟩,⟨Z597,Z1530,(R u64 Z2438 64),Z3858⟩,⟨Z790,Z1644,(R u57 Z2925 57),Z4018⟩,⟨Z1184,(R (R Z2035 u39 39) u56 56),Z3321,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1245 57),Z2156,Z3401⟩,⟨Z455,Z1432,(R u101 Z2304 101),Z3668⟩,⟨Z682,Z1553,(R u50 (R Z2564 u49 49) 50),Z3951⟩,⟨(R u50 Z882 50),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R Z3102 u122 122) u123 123),Z4057⟩⟩,⟨⟨Z186,Z1341,(R (R Z2217 u105 105) u123 123),Z3472⟩,⟨Z500,(R (R Z1494 u85 85) u89 89),Z2359,Z3756⟩,⟨(R u7 Z725 7),Z1580,(R u50 Z2661 50),(R (R Z3976 u56 56) u120 120)⟩,⟨(R Z1022 u82 82),Z1863,(R u64 Z3173 64),Z4112⟩⟩,⟨⟨(R u71 Z320 71),Z1394,Z2236,Z3568⟩,⟨Z570,Z1511,Z2382,Z3811⟩,⟨Z764,Z1600,(R Z2777 u56 56),Z3999⟩,⟨(R u7 Z1135 7),(R u101 Z1932 101),(R u64 Z3267 64),Z4152⟩⟩,⟨⟨(R u71 Z368 71),Z1410,Z2258,Z3619⟩,⟨Z603,Z1534,Z2462,Z3862⟩,⟨Z797,(R Z1656 u128 128),(R u57 (R u51 Z3001 51) 57),Z4027⟩,⟨Z1196,(R (R Z2060 u103 103) u120 120),Z3331,Z1196⟩⟩⟩,⟨⟨⟨Z141,Z1309,(R (R Z2167 u105 105) u122 122),Z3432⟩,⟨Z460,Z1436,Z2329,Z3708⟩,⟨Z699,Z1557,(R u51 Z2604 51),Z3957⟩,⟨(R u51 Z926 51),Z1827,(R u57 Z3112 57),Z4070⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1360,Z2224,Z3512⟩,⟨(R Z515 u3 3),(R (R (R Z1499 u85 85) u89 89) u125 125),Z2367,Z3763⟩,⟨(R u71 Z739 71),Z1584,Z2693,Z3980⟩,⟨Z1076,Z1868,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨Z334,Z1398,Z2240,Z3574⟩,⟨Z576,Z1515,(R Z2406 u39 39),Z3824⟩,⟨Z774,Z1609,(R (R (R Z2802 u114 114) u117 117) u120 120),Z4005⟩,⟨(R u7 Z1146 7),(R u101 Z1937 101),(R u64 Z3274 64),Z4165⟩⟩,⟨⟨(R u1 Z398 1),Z1414,Z2262,Z3635⟩,⟨Z611,Z1538,Z2468,Z3868⟩,⟨Z801,(R u50 Z1724 50),(R u57 Z3011 57),Z4033⟩,⟨Z1209,(R u57 Z2076 57),Z3337,Z1209⟩⟩⟩,⟨⟨⟨Z158,(R Z1313 u58 58),Z2172,Z3439⟩,⟨Z485,Z1440,Z2341,Z3715⟩,⟨Z704,Z1562,(R u51 Z2619 51),Z3962⟩,⟨Z976,Z1843,(R u57 Z3123 57),Z4076⟩⟩,⟨⟨Z267,Z1365,Z2228,Z3531⟩,⟨Z529,Z1503,Z2371,Z3780⟩,⟨(R u71 Z746 71),Z1589,(R u37 Z2710 37),Z3987⟩,⟨Z1102,(R u101 Z1891 101),Z3211,Z4140⟩⟩,⟨⟨(R u7 Z340 7),Z1402,Z2250,Z3589⟩,⟨Z593,Z1519,Z2418,Z3837⟩,⟨Z782,Z1627,(R (R (R (R Z2855 u103 103) u115 115) u117 117) u120 120),(R (R Z4013 u56 56) u120 120)⟩,⟨(R u71 Z1165 71),Z1957,(R u64 Z3283 64),(R u71 Z1165 71)⟩⟩,⟨⟨Z443,Z1424,Z2266,Z3651⟩,⟨Z628,Z1542,(R Z2482 u128 128),Z3876⟩,⟨Z805,(R u50 Z1732 50),(R u57 Z3015 57),Z4041⟩,⟨Z1220,Z2119,Z3353,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z1233 u120 120),(R Z2140 u58 58),Z3386⟩,⟨Z452,Z1429,Z2276,Z3663⟩,⟨Z652,Z1547,(R u50 Z2553 50),Z3943⟩,⟨(R u50 Z879 50),Z1765,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4048⟩⟩,⟨⟨(R Z164 u3 3),(R (R Z1337 u89 89) u122 122),Z2195,Z3458⟩,⟨Z496,Z1468,Z2353,Z3722⟩,⟨(R u7 Z719 7),Z1572,(R u51 Z2655 51),Z3971⟩,⟨(R (R Z1017 u82 82) u83 83),Z1850,Z3166,Z4107⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1390 u89 89) u123 123),Z2233,Z3563⟩,⟨(R (R Z545 u67 67) u73 73),Z1508,Z2378,Z3789⟩,⟨Z758,Z1595,(R u50 Z2770 50),Z3996⟩,⟨(R Z1128 u82 82),(R u37 Z1911 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),Z1407,Z2255,Z3614⟩,⟨Z598,Z1531,Z2439,Z3859⟩,⟨Z791,Z1646,(R u57 Z2928 57),Z4019⟩,⟨Z1187,Z2048,Z3322,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1248 57),(R (R Z2164 u105 105) u122 122),Z3410⟩,⟨Z456,Z1433,(R u101 Z2311 101),Z3689⟩,⟨Z690,Z1554,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3952⟩,⟨(R u50 Z884 50),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R Z3103 u123 123) u128 128),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨Z187,Z1346,(R (R Z2219 u105 105) u123 123),Z3508⟩,⟨Z503,(R (R (R Z1495 u85 85) u89 89) u125 125),Z2361,Z3757⟩,⟨Z728,Z1581,(R u50 Z2662 50),Z3977⟩,⟨Z1025,Z1865,(R Z3183 u58 58),Z4113⟩⟩,⟨⟨(R u71 Z321 71),Z1395,Z2237,Z3569⟩,⟨Z571,Z1512,Z2388,Z3818⟩,⟨Z769,Z1604,Z2799,Z4000⟩,⟨(R u7 Z1137 7),(R u101 Z1933 101),(R u64 Z3268 64),(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z369 71),Z1411,Z2259,Z3620⟩,⟨Z605,Z1535,Z2463,Z3863⟩,⟨Z798,(R Z1657 u128 128),(R u57 Z3002 57),(R (R Z4030 u56 56) u120 120)⟩,⟨Z1199,(R u57 Z2067 57),Z3333,Z1199⟩⟩⟩,⟨⟨⟨Z155,(R Z1310 u58 58),(R (R Z2168 u105 105) u122 122),Z3433⟩,⟨Z478,Z1437,Z2330,Z3710⟩,⟨Z700,Z1558,(R u51 (R Z2615 u49 49) 51),Z3958⟩,⟨(R u51 Z935 51),Z1839,(R u57 Z3116 57),Z4071⟩⟩,⟨⟨Z247,Z1362,Z2225,Z3515⟩,⟨(R Z519 u3 3),Z1500,Z2368,Z3775⟩,⟨(R u71 Z740 71),Z1585,(R (R (R Z2695 u114 114) u115 115) u120 120),Z3981⟩,⟨Z1089,Z1869,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4137⟩⟩,⟨⟨(R u7 Z335 7),Z1399,Z2241,Z3577⟩,⟨Z577,Z1516,Z2409,Z3830⟩,⟨Z775,(R u64 Z1610 64),Z2806,Z4008⟩,⟨(R u7 Z1148 7),(R u101 Z1938 101),(R u64 Z3276 64),Z4167⟩⟩,⟨⟨Z410,Z1421,Z2263,Z3642⟩,⟨Z615,Z1539,Z2470,Z3873⟩,⟨Z802,(R u50 Z1726 50),(R u57 Z3012 57),Z4034⟩,⟨Z1210,(R u57 Z2080 57),Z3339,Z1210⟩⟩⟩,⟨⟨⟨Z159,(R Z1314 u58 58),Z2179,Z3443⟩,⟨(R (R Z487 u66 66) u73 73),Z1441,Z2342,Z3716⟩,⟨(R u7 Z710 7),Z1563,Z2647,Z3963⟩,⟨Z992,Z1844,(R u57 Z3124 57),Z4077⟩⟩,⟨⟨(R Z269 u5 5),Z1366,Z2229,Z3534⟩,⟨(R (R Z540 u67 67) u73 73),Z1504,Z2372,Z3782⟩,⟨(R u71 Z748 71),Z1590,(R u37 Z2716 37),Z3990⟩,⟨(R (R Z1123 u82 82) u85 85),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R u64 Z3220 64),(R (R Z4143 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),Z1403,Z2251,Z3591⟩,⟨Z594,Z1527,Z2420,Z3840⟩,⟨Z783,Z1633,(R u57 Z2921 57),Z4015⟩,⟨(R u71 Z1175 71),Z2011,Z3317,(R u71 Z1175 71)⟩⟩,⟨⟨Z444,Z1425,Z2267,Z3653⟩,⟨Z635,Z1543,(R Z2484 u128 128),Z3877⟩,⟨Z806,(R Z1734 u33 33),Z3052,Z4042⟩,⟨Z1222,Z2124,Z3372,Z1222⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296178 ok2296178)
