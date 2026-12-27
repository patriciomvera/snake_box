import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 141841429446662) (lf 65425170161703) (lf 1843297) (lf 3227913)) (node (lf 1252047977422446598) (lf 105565801365676) (lf 136904835915977) (lf 3342667)) (node (lf 125905424130211) (lf 8486466157489704943750) (lf 140203773452463) (lf 1245319)) (node (lf 6936768500368374268044) (lf 121510330785989) (lf 16712130743) (lf 16644636744))) (node (node (lf 882795696314450053) (lf 9076653869361651826838) (lf 15504007331) (lf 3211559)) (node (lf 102265185853586) (lf 106115691405471) (lf 7449976939) (lf 3539297)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 974965) (lf 12215058486)) (node (lf 12819226795) (lf 14430052505) (lf 16980599019) (lf 125358687682646))) (node (node (lf 110512261243017) (lf 136901614182553) (lf 1892455) (lf 3375413)) (node (lf 14966579355) (lf 106115691421881) (lf 68726792429613) (lf 3211631)) (node (lf 89464347826474012186542088) (lf 15906611405) (lf 2056437) (lf 17046896766)) (node (lf 132503030849709) (lf 6241869851) (lf 1139548160517701820) (lf 132503030849709))) (node (node (lf 10805715085) (lf 1548349) (lf 57731273498697) (lf 3522875)) (node (lf 15235063971) (lf 1728707) (lf 8855504637150434525356) (lf 3187075)) (node (lf 10994736874783114616866) (lf 123709085556881) (lf 16980582645) (lf 14228652096)) (node (lf 450611) (lf 139103053717709) (lf 8389533761) (lf 450611)))) (node (node (node (lf 1597573) (lf 93696104703966975552176150) (lf 15101305041) (lf 3244303)) (node (lf 118209782210711) (lf 35738356244535) (lf 132506789388489) (lf 3359063)) (node (lf 774711505958748292) (lf 12101532530700077023300) (lf 1974385) (lf 1695879)) (node (lf 4228259887) (lf 12618104422856248672326) (lf 16577781975) (lf 16107823216))) (node (node (lf 581639) (lf 3825655849) (lf 107598382910851810972958756) (lf 3408169)) (node (lf 221197) (lf 140200686117047) (lf 16846282987) (lf 3457381)) (node (lf 127005338443943) (lf 1925339) (lf 1007735) (lf 1597592)) (node (lf 16040583343) (lf 15101239449) (lf 17114816731) (lf 16644866148))) (node (node (lf 95117487743109) (lf 94902964506261946789871642) (lf 108203214782563847118569510) (lf 3506485)) (node (lf 6509830175) (lf 106115557171377) (lf 139104396091627) (lf 3375473)) (node (lf 128104984289445) (lf 1712335) (lf 2023651) (lf 13892911144)) (node (lf 106114751766697) (lf 14967087323) (lf 140204578824415) (lf 106114751766697))) (node (node (lf 14026940553) (lf 8389107771) (lf 57731273269289) (lf 3195205)) (node (lf 1351717) (lf 1459221259950268482) (lf 62129856897071) (lf 3416479)) (node (lf 837765199746654370) (lf 132506252353681) (lf 16980549845) (lf 1736899)) (node (lf 3959840803) (lf 1826911) (lf 3219847) (lf 3959840803)))) (node (node (node (lf 1597587) (lf 105015777091751) (lf 7181475939) (lf 3211543)) (node (lf 88520954929289) (lf 69823216705583) (lf 136905372803241) (lf 3490135)) (node (lf 1368103) (lf 13490512069) (lf 132507192107217) (lf 15301927012)) (node (lf 7449468971) (lf 14967038151) (lf 1121531563521933496) (lf 14363033686))) (node (node (lf 1630343) (lf 106115288719513) (lf 130307766132963) (lf 3391789)) (node (lf 4228112407) (lf 140200551866543) (lf 62129722712165) (lf 3408231)) (node (lf 6715398561535624495238) (lf 7315497029) (lf 1007715) (lf 1736856)) (node (lf 62125695688749) (lf 16711950537) (lf 139105067180253) (lf 138554572243056))) (node (node (lf 1302673) (lf 94905178115550791936065562) (lf 9076870068535266394310) (lf 3473719)) (node (lf 106113677861009) (lf 869299194036617376) (lf 139104396091621) (lf 3506545)) (node (lf 8560118005452542083208) (lf 1712209) (lf 2056371) (lf 14228488236)) (node (lf 132504104607917) (lf 14967070875) (lf 1148555359906676926) (lf 132504104607917))) (node (node (lf 7674638256168252833928) (lf 4362575917) (lf 62129453998121) (lf 3408201)) (node (lf 3020202019) (lf 117111747289221) (lf 110621361578709332567638062) (lf 3359103)) (node (lf 1417261) (lf 1522266157846519874) (lf 8523800663) (lf 16107044931)) (node (lf 12550824099) (lf 52232909938719) (lf 3293443) (lf 12550824099)))) (node (node (node (lf 13221568645) (lf 7010591510958326464662) (lf 15504023779) (lf 3359011)) (node (lf 828750302635278472) (lf 96114251527134608856825886) (lf 8855486620552901755048) (lf 3318163)) (node (lf 56628540153895) (lf 8560226109437932765320) (lf 1085498367919587504) (lf 2031751)) (node (lf 11879702695) (lf 15101255893) (lf 8523833403) (lf 16107864176))) (node (node (lf 92918464454789) (lf 136901614297241) (lf 8707908163813707907236) (lf 3522861)) (node (lf 12819112095) (lf 7084410014100092207262) (lf 68727060930661) (lf 3539303)) (node (lf 1384489) (lf 15906513101) (lf 811059) (lf 15436284006)) (node (lf 62125695672337) (lf 1117015867253227720) (lf 139104127525053) (lf 62125695672337))) (node (node (lf 1433759) (lf 9224227824150620029098) (lf 9076870068535266164902) (lf 3391803)) (node (lf 1335331) (lf 680003) (lf 139104396091565) (lf 3424627)) (node (lf 32438747504683) (lf 62128917192777) (lf 9224480056518695862450) (lf 16644489270)) (node (lf 132503030800529) (lf 8389402717) (lf 8523849793) (lf 132503030800529))) (node (node (lf 12013756563) (lf 106115557187757) (lf 128108608659625) (lf 3539273)) (node (lf 55528357437477) (lf 8412634141899923931268) (lf 140203907735783) (lf 3473791)) (node (lf 90673421238059478307602444) (lf 14698602707) (lf 7986667575) (lf 17047249022)) (node (lf 11363716799950966112292) (lf 140202699612375) (lf 3482023) (lf 11363716799950966112292))))) (node (node (node (node (lf 1106053) (lf 93694038668630720082395158) (lf 6510338141) (lf 3293449)) (node (lf 100615582834835) (lf 138551351550138) (lf 136904835915945) (lf 3440973)) (node (lf 95119098552453) (lf 1646665) (lf 8855513644349823500462) (lf 11275395112)) (node (lf 8707709976289488486564) (lf 14832804037) (lf 17114783975) (lf 1736783))) (node (node (lf 73735) (lf 9076653868811560468630) (lf 1876069) (lf 3227943)) (node (lf 119857371898002) (lf 140200686117051) (lf 7449960491) (lf 3375461)) (node (lf 100616656707747) (lf 1925325) (lf 1007733) (lf 12483493946)) (node (lf 16040452267) (lf 16711868569) (lf 16980599003) (lf 16644751446))) (node (node (lf 7379382255801213173892) (lf 1116998273120780440) (lf 108203214782563847118798918) (lf 3391797)) (node (lf 12819095703) (lf 106115691421873) (lf 59930162339885) (lf 3285391)) (node (lf 89464347826477860678565896) (lf 663631) (lf 2007267) (lf 105564391079976)) (node (lf 106114751783081) (lf 8255168603) (lf 1139544861982818492) (lf 106114751783081))) (node (node (lf 11879456909) (lf 4362575931) (lf 57731273498665) (lf 3277119)) (node (lf 11476983971) (lf 1859779) (lf 9298226494919463764140) (lf 3219847)) (node (lf 102816082665643) (lf 132505178579089) (lf 16712114405) (lf 16644571200)) (node (lf 483379) (lf 1008927827197329612) (lf 8389402689) (lf 483379)))) (node (node (node (lf 1204359) (lf 93696104730989123407757334) (lf 15101206689) (lf 3260687)) (node (lf 6715326495144419672198) (lf 34638576148527) (lf 132506789388457) (lf 3408215)) (node (lf 1026915284316102818) (lf 12101532526851584983048) (lf 7584210993) (lf 1736711)) (node (lf 7449485359) (lf 12618104422856248672278) (lf 16577781943) (lf 2031695))) (node (node (lf 1122439) (lf 35737953558569) (lf 107598678058756990325784612) (lf 3457321)) (node (lf 761883) (lf 140200686117039) (lf 16040943787) (lf 3506533)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 974947) (lf 13423018056)) (node (lf 8781505959783715651750) (lf 16711852233) (lf 17114816699) (lf 138553766936676))) (node (node (lf 112161729912964) (lf 94905178124558541550665770) (lf 108203214782563297027211302) (lf 3522869)) (node (lf 6509830161) (lf 869299194305118384) (lf 132507057873069) (lf 3408241)) (node (lf 128104447385737) (lf 1695943) (lf 2023603) (lf 14228455464)) (node (lf 97318390276241) (lf 16846135515) (lf 1148555360443678942) (lf 97318390276241))) (node (node (lf 11879587985) (lf 4094124077) (lf 62129454227529) (lf 3227973)) (node (lf 24741763391523) (lf 125907840344261) (lf 69826438324327) (lf 3441021)) (node (lf 1053937981860438178) (lf 8855446076609906966728) (lf 16443547861) (lf 15301640259)) (node (lf 12550856883) (lf 53332690034775) (lf 3227907) (lf 12550856883)))) (node (node (node (lf 1597603) (lf 101717107859607) (lf 6778806307) (lf 3277079)) (node (lf 10805780631) (lf 69823216705567) (lf 132506789159081) (lf 3539287)) (node (lf 30239321546787) (lf 14027399367) (lf 132507192107185) (lf 16107044871)) (node (lf 7449600047) (lf 14967038103) (lf 2056315) (lf 15034122336))) (node (node (lf 40134926016521) (lf 136902151184567) (lf 130307766132933) (lf 3440941)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 62129722712109) (lf 3424615)) (node (lf 8486285992611741450374) (lf 100344827939109294114897932) (lf 1007699) (lf 14362542166)) (node (lf 35737416605737) (lf 15101141145) (lf 139105067180221) (lf 16913465468))) (node (node (lf 1433745) (lf 105016045559979) (lf 9076870068535266394278) (lf 3506487)) (node (lf 123705863905425) (lf 869298094524989600) (lf 132507057823949) (lf 3539313)) (node (lf 8560118009301034123400) (lf 53331750395977) (lf 1859795) (lf 16644407340)) (node (lf 132503030833297) (lf 9224371956933029675162) (lf 1148553160883421374) (lf 132503030833297))) (node (node (lf 10403111059) (lf 499757) (lf 132506789404901) (lf 3424585)) (node (lf 55528357404707) (lf 125908377182341) (lf 132507192090855) (lf 3383707)) (node (lf 26941055131685) (lf 14430150867) (lf 8523800631) (lf 16107724912)) (node (lf 12550824083) (lf 105785658223678075989245982) (lf 3326211) (lf 12550824083)))) (node (node (node (lf 11074117765) (lf 9076653869361651925158) (lf 15772459235) (lf 3391779)) (node (lf 1269787) (lf 96114251522628260181950494) (lf 9150634525732254580904) (lf 3375457)) (node (lf 56628540137507) (lf 745549) (lf 1085498367919390896) (lf 17046757502)) (node (lf 12819243183) (lf 16711868629) (lf 8255266875) (lf 2031828))) (node (node (lf 92919001325701) (lf 106115288604825) (lf 9003056068993060733092) (lf 3359023)) (node (lf 14966595743) (lf 9371806279240076607646) (lf 62129722662957) (lf 3441003)) (node (lf 22542605918217) (lf 14832738501) (lf 679987) (lf 16107372656)) (node (lf 91882494649641645491191824) (lf 1117015867253129368) (lf 1139548161054703836) (lf 91882494649641645491191824))) (node (node (lf 927837191354318982) (lf 9224227824150620029082) (lf 9076870067985174806694) (lf 3440955)) (node (lf 87650737709102135901454371) (lf 811075) (lf 139104127590605) (lf 3506547)) (node (lf 32438613270563) (lf 53331750363153) (lf 8389566565) (lf 138550679928886)) (node (lf 132504104607889) (lf 139103053766869) (lf 8523751521) (lf 132504104607889))) (node (node (lf 945853788618670227) (lf 139101174472891) (lf 136905372803303) (lf 3195211)) (node (lf 6778331173) (lf 56630687899719) (lf 140203907735727) (lf 3506559)) (node (lf 103915728511147) (lf 8043744303020015894674) (lf 17114800375) (lf 14228717640)) (node (lf 1499191) (lf 140202699612319) (lf 3547567) (lf 1499191))))) (node (node (node (node (lf 1204357) (lf 93696104730989123407855654) (lf 12986944728738600452128) (lf 3162383)) (node (lf 100615985504407) (lf 138551150198956) (lf 128108608430249) (lf 3457357)) (node (lf 125905692598437) (lf 40136939708425) (lf 9372026984762365821102) (lf 12214255623)) (node (lf 8707655931444491223180) (lf 1098999269653364932) (lf 17114783959) (lf 1736911))) (node (node (lf 188423) (lf 1515577) (lf 107598678076773038304280644) (lf 3309863)) (node (lf 119859250970779) (lf 106115691372719) (lf 109412288176133265261609002) (lf 3391845)) (node (lf 127004935774371) (lf 1794243) (lf 958563) (lf 12886147136)) (node (lf 12819226791) (lf 15101239497) (lf 16980598971) (lf 16644833376))) (node (node (lf 3020038157) (lf 1116994424628641944) (lf 108203214782563847118798886) (lf 3424565)) (node (lf 14966579351) (lf 106115691421857) (lf 110016382146554406048989228) (lf 3309935)) (node (lf 92919941079177) (lf 778319) (lf 2007219) (lf 13087604776)) (node (lf 132503030849705) (lf 6107586587) (lf 2089087) (lf 132503030849705))) (node (node (lf 14026940557) (lf 4094124077) (lf 62129454243913) (lf 3440961)) (node (lf 12013854883) (lf 1613893) (lf 1957999) (lf 3375485)) (node (lf 102815948431523) (lf 132506252353737) (lf 16712114389) (lf 13422362691)) (node (lf 417827) (lf 1135030266232520916) (lf 7584096321) (lf 417827)))) (node (node (node (lf 1335431) (lf 93696104730988573316399126) (lf 1859683) (lf 3293455)) (node (lf 7895918115861830975622) (lf 34638576148511) (lf 136904835899561) (lf 3424599)) (node (lf 1026915284114751620) (lf 12101532530700077023240) (lf 111225344864161882050265136) (lf 1736839)) (node (lf 3154468903) (lf 12618104419007622332438) (lf 16577650871) (lf 2031823))) (node (node (lf 1237127) (lf 4362543145) (lf 107598678076771388835266596) (lf 3522857)) (node (lf 10478164998020239933452) (lf 140200686117023) (lf 9224444023324234498218) (lf 3539301)) (node (lf 127005875298467) (lf 1679437) (lf 974931) (lf 1245263)) (node (lf 1450033) (lf 14295834777) (lf 2072701) (lf 16644882534))) (node (node (lf 9961593105864873607174) (lf 94905178124558541550665754) (lf 128108608643239) (lf 3359031)) (node (lf 6510092321) (lf 869299194305118368) (lf 139104127639781) (lf 3441009)) (node (lf 6789194545579406164104) (lf 1827023) (lf 2056419) (lf 16644374568)) (node (lf 132503030833321) (lf 14832853147) (lf 1148555360443678910) (lf 132503030833321))) (node (node (lf 14027071633) (lf 4362575917) (lf 62129454227497) (lf 3342661)) (node (lf 2751766563) (lf 125908377215173) (lf 69826438291503) (lf 3473789)) (node (lf 1053944579064430763) (lf 8265082710607389065360) (lf 2023543) (lf 15302418532)) (node (lf 12282388643) (lf 69825498701911) (lf 3252619) (lf 12282388643)))) (node (node (node (lf 873787397950718084) (lf 105015642841239) (lf 7181492323) (lf 3522845)) (node (lf 10268893321) (lf 69823216672815) (lf 136904835670185) (lf 3440987)) (node (lf 56627600613411) (lf 15638012103) (lf 132507192074417) (lf 16107233392)) (node (lf 91277957943850287122169894) (lf 14430036119) (lf 8389615707) (lf 15302557796))) (node (node (lf 1188972292932182022) (lf 101717107875993) (lf 9003074085041039229124) (lf 3457325)) (node (lf 10805829787) (lf 140200551833775) (lf 68726792478821) (lf 3457383)) (node (lf 8486322021408760414342) (lf 14027432133) (lf 1007667) (lf 15033630816)) (node (lf 26941055115281) (lf 16711950489) (lf 139105067049149) (lf 17047683198))) (node (node (lf 1302663) (lf 105016045559963) (lf 8781695141208057757862) (lf 3522871)) (node (lf 123708011454617) (lf 565315) (lf 132507057823917) (lf 3359091)) (node (lf 8560118009301034107016) (lf 62128917192781) (lf 1859763) (lf 102266795671606)) (node (lf 106114751733905) (lf 6510321755) (lf 8523849841) (lf 106114751733905))) (node (node (lf 12013723795) (lf 8389107757) (lf 136904835916005) (lf 3457353)) (node (lf 6778298403) (lf 8412670172896167502018) (lf 140203907735787) (lf 3408255)) (node (lf 90673421238059478307651620) (lf 14698586323) (lf 7986798679) (lf 2031683)) (node (lf 837769598262853778) (lf 140202833862875) (lf 3350935) (lf 837769598262853778)))) (node (node (node (lf 13221601413) (lf 9076653869361651925142) (lf 15369789603) (lf 3457315)) (node (lf 3959676955) (lf 106115691405495) (lf 9150666052579047833768) (lf 3440993)) (node (lf 56628540203047) (lf 876635) (lf 1085498367650955440) (lf 11275534376)) (node (lf 16040468655) (lf 14430150809) (lf 8255135803) (lf 16913170556))) (node (node (lf 92919001391241) (lf 136902151184553) (lf 9003074083391570215076) (lf 3457327)) (node (lf 10671579287) (lf 1581121) (lf 62129722466349) (lf 3539307)) (node (lf 31338833174537) (lf 15906480325) (lf 111830139851395718072385586) (lf 2031768)) (node (lf 97318524526761) (lf 1794139) (lf 1139548161054703804) (lf 97318524526761))) (node (node (lf 1187857) (lf 9224227824150619963546) (lf 1908841) (lf 3473723)) (node (lf 11208532131) (lf 1614019) (lf 139104127590573) (lf 3252619)) (node (lf 58827831877675) (lf 62128917192721) (lf 1024117) (lf 14228602938)) (node (lf 7084346957107568115856) (lf 139103322218709) (lf 8523620417) (lf 7084346957107568115856))) (node (node (lf 1237015) (lf 139100906021037) (lf 132506789404873) (lf 3244363)) (node (lf 6778363941) (lf 7896134315035445444742) (lf 140203773485287) (lf 3539327)) (node (lf 103915460059301) (lf 14832804051) (lf 16712130791) (lf 125357748158536)) (node (lf 34638441930791) (lf 140202699579551) (lf 3178761) (lf 34638441930791))))) (node (node (node (node (lf 1335429) (lf 93696104730989123407855638) (lf 15101321425) (lf 3211535)) (node (lf 118209782161559) (lf 1564735) (lf 136905372803301) (lf 3227987)) (node (lf 125905424130181) (lf 44535120453641) (lf 9372022478413690945710) (lf 1597575)) (node (lf 8707709976289488437388) (lf 1761367) (lf 17114783927) (lf 15302516836))) (node (node (lf 319495) (lf 4362543159) (lf 107598678076773038304280612) (lf 3375401)) (node (lf 270363) (lf 106115691372703) (lf 16040960235) (lf 3424613)) (node (lf 100617059377319) (lf 1925315) (lf 958547) (lf 1245251)) (node (lf 16040452263) (lf 16711950549) (lf 17114816747) (lf 131956697071716))) (node (node (lf 5167751181) (lf 1531963) (lf 108203214755541699262988326) (lf 3473717)) (node (lf 14966841503) (lf 106115691389105) (lf 132507057873125) (lf 3342703)) (node (lf 97318121824393) (lf 909391) (lf 2056439) (lf 109962437656616)) (node (lf 132504104607919) (lf 104576584825608357357961242) (lf 115457101795695841518534718) (lf 132504104607919))) (node (node (lf 11879456905) (lf 499771) (lf 62129454243881) (lf 3547567)) (node (lf 12013887651) (lf 55530505183301) (lf 62129856929895) (lf 3391869)) (node (lf 129205167055019) (lf 132505178546321) (lf 16980549861) (lf 1736771)) (node (lf 3959873587) (lf 1135030266232471756) (lf 3195139) (lf 3959873587)))) (node (node (node (lf 1335443) (lf 101717107957927) (lf 6913040483) (lf 3326223)) (node (lf 7896026205551422750854) (lf 69823216705591) (lf 136905372803273) (lf 3473751)) (node (lf 1026915284316102788) (lf 12101532530700077006856) (lf 132507192107241) (lf 15301640199)) (node (lf 4228243499) (lf 12618104422856248573974) (lf 16712130793) (lf 17047347326))) (node (node (lf 1368199) (lf 106115288719529) (lf 107598678076773038304034852) (lf 3309867)) (node (lf 1302559) (lf 140200551866551) (lf 1941613) (lf 3359079)) (node (lf 127005875364007) (lf 7315529805) (lf 974899) (lf 1695896)) (node (lf 26941189365801) (lf 16711852185) (lf 114852565098911132447113276) (lf 16644964464))) (node (node (lf 1187975) (lf 94905178124558541550600218) (lf 131407277777063) (lf 3408183)) (node (lf 106113677910169) (lf 869299194305052832) (lf 139104127639725) (lf 3482023)) (node (lf 8560118009301034123428) (lf 1958095) (lf 2056403) (lf 138549740404776)) (node (lf 106114751766673) (lf 14967070931) (lf 1148555360443547838) (lf 106114751766673))) (node (node (lf 14027202705) (lf 532541) (lf 57731139051561) (lf 3375433)) (node (lf 55528088969251) (lf 125908377247941) (lf 110620845065368920025317422) (lf 3539325)) (node (lf 1053944579064422562) (lf 6107619411) (lf 8523800679) (lf 15435874371)) (node (lf 12282388627) (lf 53332690001951) (lf 3260675) (lf 12282388627)))) (node (node (node (lf 11074084997) (lf 105015642742935) (lf 6913024035) (lf 3440927)) (node (lf 10805780617) (lf 69823216672799) (lf 9150666052579048063176) (lf 3244383)) (node (lf 30239724216359) (lf 13490512009) (lf 1085498367919587536) (lf 2031623)) (node (lf 11879702699) (lf 9076798001593970114710) (lf 8389615675) (lf 15436775526))) (node (node (lf 1188989885118226438) (lf 136901614297257) (lf 9003074085041039229092) (lf 3506477)) (node (lf 10805829783) (lf 140200551833759) (lf 59930565189677) (lf 3506535)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 811091) (lf 15302066276)) (node (lf 62125695672361) (lf 16711753881) (lf 139104664527037) (lf 139654889193596))) (node (node (lf 1433735) (lf 7010609527555859234970) (lf 9076843046387410583718) (lf 3359035)) (node (lf 1008894837821472912) (lf 581699) (lf 139104396091597) (lf 3391859)) (node (lf 1400875) (lf 53331750395921) (lf 1728691) (lf 14228570166)) (node (lf 132504104607913) (lf 6510321741) (lf 8523849825) (lf 132504104607913))) (node (node (lf 14161207443) (lf 1024061) (lf 128108608659657) (lf 3490121)) (node (lf 3020234789) (lf 7822338331541218279556) (lf 132507192090799) (lf 3441023)) (node (lf 90673421238057828838834188) (lf 14295916691) (lf 7986798647) (lf 2031811)) (node (lf 466981) (lf 140202833862815) (lf 3449251) (lf 466981)))) (node (node (node (lf 13221798021) (lf 9076626847213796245654) (lf 15772475619) (lf 3522851)) (node (lf 6107389979) (lf 106115691405487) (lf 9150666052578913616040) (lf 3514795)) (node (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 1085497268139327664) (lf 11543969836)) (node (lf 11745452199) (lf 16711950551) (lf 17114833147) (lf 17047388286))) (node (node (lf 110512261177481) (lf 136902151184537) (lf 9003074085041038983332) (lf 3309873)) (node (lf 12819095707) (lf 96716463925156082222497824) (lf 68726792429645) (lf 3244397)) (node (lf 89464347826477860678582308) (lf 13758931085) (lf 2023669) (lf 16912679036)) (node (lf 106114751783085) (lf 6241869907) (lf 1139548161054572732) (lf 106114751783085))) (node (node (lf 3288473609) (lf 9224227823600260169882) (lf 62129454243941) (lf 3506491)) (node (lf 11476967587) (lf 1630403) (lf 139104127393965) (lf 3449251)) (node (lf 58827831894059) (lf 132505178579145) (lf 958565) (lf 16644522042)) (node (lf 8855234388183685070992) (lf 139103322218701) (lf 8389533793) (lf 8855234388183685070992))) (node (node (lf 47832447049751) (lf 139101174472877) (lf 132506789404841) (lf 3293515)) (node (lf 95119098552483) (lf 8486430125394151096454) (lf 140203773485231) (lf 1245191)) (node (lf 130304812884133) (lf 14295916741) (lf 16712130775) (lf 131954818023496)) (node (lf 31339772698647) (lf 8265145767599913156766) (lf 3211529) (lf 31339772698647))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdc6343837086671a0c199461b8d0a0cca18fc67f063d065631d81948c3318f40ca40db8c3e036a30bc61901b5183630e80da8c13186c06d40b38c2e02ca026c60d00991816302804c8be3182402640018be200022f7c5ef00011eee2ba87ba904708d441141258b06049233dc3470cf521e616d887a90530b74414460f8476183a41dc583112913c61ba888089df0b7c41d4121804e048208fc027023d0dc616c837087e70d1c2784345868e13ba174c34507e500de16a82e88047008c01b4035804600d2040c0250101215e11e8878907b0d3c41e4853869a215a1b6c56910a50bde16e82f6808700ac021434986920db21b5c34906d50236016808c811f00b40474133805e04ca281c34f0a0504c60178130826f00bc09b437b85c20dea17ac2dd05e90be616e82f88a0b0d3c28243ff869a0ffa180c2df06010bf616f82fc8a0f0d3c2834135805e04d217fc2df05fd1fbe2b187ee82d7068c0b5408b805a022a222c40f088922b615482d0915700e40a646618cce198236ac24d0c82195e3798656833701ac0cd46c18a72109a0e9c6f30da907060e981c100b505960b282588cf70c7c277867b0dc61b02454c5510b9d0f2e1e583c90b9d229e27a85cc914b1c7407d8736908b0cdc1a0851a8c1703942ac42bb80a6014415d42998532182c026425d89f22114446425784ba154412b48a383c22182450c27905460b3a44fc47d09f2147244ec4f50996146a44dc615027d223e088888e9047087410d80851045226615382a500b51aa614388608bef1aa42fb81f8912f07843f4480583aa20122e9c2b5056e016a2e8c03d00e110fe2e985470ba110e621f854308712256094850108a50f9e244843487cb0f9c19083e491271064446416b895605aa423c53f0a86211a448c36f07d60e22335c6dd0cd5223e14382048c031b74300488d8b0613e4228488b89ae16ea405c22f101522260e482ca910f1abc31346818d020c7a442c0fb08da050a438c40f08c6217c438842691070784104488187b60f4a43fc35b061921f62a3821a8d53156c29a85390b5e1aa4213487b882a105c3de462b83c2216230ac6150c5521e62a385410bd920ae17d8446901f073c0df805a8d53203c35447cf8b3e21e43a046078c0e01322fcc59f0f1e16843bc879f0f9e20ac2a785410bf121e62cf879f075e1ed22fcc2ef0709065e2fc862a82db065c0b648778256086a43ac5470a821642439c473086d19f633e831e90e31a94314486f810e0872436c27f0b8121ae23c843690d3075c28f409181220532433c4930a3d191608b828b040917de32286470bee17e437586a90b5e14c4213486584ca078c3f4484b883211e44254863810e087a430c5770232081242fc463023204fa42ec11908d20502414c8290b7a0cec415485b8ac6121c2c8485387b6214a344c6f30d11043e0f5829d04b5042e0858007021d21662ae827503f1198e06881d504760b4214dc04d0536182e30586c30cc5215e05d885580d6016a429c375070921462b5810705e610ea092c5670b3e106427e84cd08a617342568437024a04a4151810502d1213e279841f08a12136042805a9097040421b41c5838a016a424c4c7083610d2423c12b08ad21162a685cc90870aa42e648158b3e2052420c1db038e016a41fc36700b520f6035819d00b5098e0f1826303f11eee3dd820490770c0424282fc905317042df84c909ae20a241cc599049520de3ea81f8906b03ec3d445c3834e06740a945c18b8215042e14833834a054a418c2ed086920be2c3821c8f6f03fc0a642a18b4a16ac3db429f853e0a82416c2af043920ae2d088298b460caa413c2ab055a016a412c15301ba0552411c12700b520862ae879c903f073426c851e903b161c15b821c90370cf419d85ba903304ac0a848178b3e16ea40ac4f90b99204e2af879484bf16ac12f48118a8e096a407c6cf0dd9203615485870b990a86150805a9017049c403c807054a20262a582208337066c05c805a900f0a9410c46158bf2191a2fdc5fb0c2918d636786348d9718c436548058386016a401c6cb0d4b1ba4352480182aa054c06e810c8fff13642de46318dd218c23fec56709ba16f23b4c76900291fee1db87f9875a1e6a3fbc70d0f0a016a03dc37700f51a9e36f86a6886310c42ac40a38182028a3fac04d063e181c371867a8187086c10f80c301190dfe2a9837f08751fce2cf85bc8fe315ec2c847ef8afa11d42c846b38dbe1aca32ac5fb0ca91bc637986f0811702f4039808a8def1bdc346c6df0d191fb608c84448fd713540e9818700ca147a325c5fb0c951f0e15487c28dab1b5429e460f83ae033c16845f5809a17d430747e981ee07e23f3c0fd03f11f763ee87808f8708ec15681d700b600f43e147e5890e158c26a84368fc7078410247e181f607e23efc7c10dd51b9e37486e68fbb1cac3edc3af0ef51f6635186af8de61aba326c6f30c9917b624885908bd700042f685ea8faf109c3eac6470fa71b3c35447d186f20e5a3e7c3db07c20caa103c07d040d1f3615482af05011f2e028805305711f261ee85ba8f8f08ec06887c5807a02623e1c15302aa037409b47c18bee19123dfc36903b214723dec31f0d0217ce00085f50be5190e37486428f77047408d85e9809a181c2f3c5e90bce00023dcc47f0256054a193c3270029) (q (ReplayFast.packedGroup 6 0x173a05ec0f10bd501ce03980bc818704ac061402b805600bc0a94933853a0b2a498c2ab09f61732497c40f08be109a496c2270e4924ae0a98825026d24a61d58730869f15842c8434d869e0d342e5492780b6209c16880bb0b9d249628f851d034e129c28349238082055205ec0bd0119057e33e815f0be124861fa85a90b9d247e20f84f308b50e5638e822d0e490c5e0f682de82a317943d840c38062087c1ca8317018605440a98005001e072c086491d8aca1cc248dc419020e040416f845690130e6c3984317862e0bf210cc809043121563c684cd09b61b7205ac0b510a924663c684d709921b7248bc26b049907d6009801100120cac0fa8778922b0aa416544138822104a110c23b03aa070c44c805b010a0882489c583122521362c5884c9227140415585cc903308d440c46238c4617c23e4c5690f9120562c18814922303d42f5490f88e6132e20c81878ace10d20c0c1870302132c0b748298ace20a241fc89f121620fa486c2a90b0e0b3416588a9107923561e483cb11aa172a449c473112520c62b58830921713e42c185cb018e1732484c8af07111d7e46b875e920f073428c485383aa070c0eb823d0af6209c16688530b9e10fc2a085a711b6140a482c0170085240e24887f09203230c22348ff8aee1a4c34786550cea082429c844691fb15ec23d845989f2097444684590842069409848fb8a9e173a338c4250ce20c2247cc0e9029d0c162bb811910ba0c1422348f7818a023a47ac581046e17b2360c6c103f1210e15488410a2a210c21f8551018a2072479c43f0b520ffa454c0b7017622a2478c63d11d123be2b18581046e23b62468590908f08dc241884711b523ae2e78393043923a623282fb0619239e07d842e915322a410e48e5919e0e3a46fc8df0869238e1c488e18a6e110a1aec41f0ab10d561ae8354833b121c21a83350a3e145c0ce85068e2b03ec38a48df803e0bda09dc461081e04ea46ec2fb0885236e2be84830b211f860f087e091b3168c1ed85be91af1c8c1d7875c91ab0aac281413b8d161a3c352863d0cea10ac185813b088d234e0e9864091a315ec2cf855891670bec459482989a216f4414854d0869233e33f86b6919b106422b48cb8f9e1e22464c63b0dd5231e0d281a70b9905960f88164838b07640e248c58232218422488c38cea1942460c075011d03960728130909b08c444c821b043a04bc42648bf86de1ef21f8c38f0bd60fc245ec1ed03de0b721f8c67d07e217c2333c0f9036e12ec43845ff8cce17fa459c57708d222f429c853710c222cc1c448bd8aee046411584470d721adc32a867f10c214ec1c448bb8fd203dc323819710b91c2620c8709112522e62c082330e52151410e48b78afa115c22888b5834e04c2459c67f0ca522c6146828b0be1062e0c5867a8c8b079c32248af8a6e111a44ac4f50b4e172a209c67d082617aa440c58b084204b4229487b81da179a31fc1e710c106ee31f81ba905f0aa441740ef882603ba408c0eb022604fa342c7850d091b7e2d185a10e5e002436f47898ace13442dd46838f0e1a0a00ac4d909be00523c3c4d109b600563c480130012004400a46838f4e1e1c26b801300121a0a3e1c2870b9903be07784268dbf1cbc2d085a30dbd1de617082e30ab11d2616c82db03a513c63a484f08eef1be433a844289e30024009801109e11da613f87688ee7003c04644b1818a02321f3c4b10822109a175c2eb07cd1db63c685c10b7e132426b85a30db91a1600486848ed30b4c16682a7101d1d161ca821e8e53160411985908e3719d43234715881e118c2134711861610ac338c6a50ce11c3607c842680ef01dc2ac4709862210d237bc6f707111c1e0ce85028e0715dc08c8463081e111a379c5670f511ba613f84d90b811b7600486dc8c2f056c20b8616836b06d402281788d070044341462d8c5a19e2371c59b049517a601985e886ab0d543fa44a38946000431781608dc311ec2c846df80260044348468580261a1236ec01300221a1a36dc1590bd10cf623a8419087610dc19e82f68db301440ef45738ae6081236bc58309fa1142367c4fd083e12b2361c6430c9d1af62b5841b0ab1097e0f582af04bd07960f285ea8d7700e403846b58a96204234fc56b08791a6604c839d011d155e2a285570709115622a854908b11a1600886848d2b0aac3e1412588f2049200ac71500291a4638086908d0f1c6434346858e1a1da2341c7110d0919a638d868289e31c0c33444ef8b4613c21a5c34b09dd0cae384832a85bf00c416f430186960c0217ec34b05f90bfe1a582fe86571c1c195401380260caa004c00906550046008832a802b1dcc00a46918e520052343c77700291a163b680148d071de400a46698e8a0052192c32500290b7e16f801485c30b8400a42dd85ba0052171c2e300290c7e34c831e809b1a6402640018d320002301c6990c0517be36185ee86e31b741b846238dba188a333c6e30cd11816370860481b7199c06d462d8cce18b231cc6670c7118ee36f863a8ce71b7c339461f8dd2187a304c6e90c11196637486588cff1a7c34846778d3e19da30dc6cf0c35186636786188c1b1b3c30646758d9e1ad231ec6cf0ce9065637981948c2f1bcc30b453d8db614f231dc6d90a79187e36b853c894b1aec252461d8d7a12921e3c695078d) (ReplayFast.packedGroup 6 0x1b7413d83f909de173c05f807891d723e40fc431783de0c5a050c5a711d501e603c80a087bf159c1ef89049347002408442ef85e60bbc195801100260b724d0c4f9101924362b583e1120b136c40b48eb89fa2032416c2610ffa09cc3a940e59262106427c84730ab2114c40680e48fe715a42cf85bf0fe60f6c42a47c98ad216fc1a083db0db91b560f5882c874b14ac297852104de1f240fc84af0c8e1f4c213846f074a1e0212ac5670b3e14a4297856d0a420f743e485bf10aa137449083f509de1d4c143809b04aa1fa436a875e908f07b448243138a82151447540c3890624fc38080c3108d0706486880c806311ec27c888d1216172c17e831307620ffc44f851706420ca427180310381267e3c885790ead266e016899a933b0aa42e78393043a08640f688c70265266e017821891ab173c22782190436031446a47d187f21f424ccc7970aea1e424cbc4f908a526563ab85770f2d201625787c881c30e0c21c843501c2155420d8011065600243bc425d84ba13e410884548e5f1cbc402495f8e5e257a05ac72f01690886397822083eb1cbc0fa47018e5e1c0241fc72f107d210e397884290531cbc414484d8e5e21320e2c72f03891da6397876880131cbc00440118e5e0042407c72f101d004e397801291331cbc44c419b8e5e066a2e9c72f0ba5209e397882690471cbc41141c18e5e0702420c72f10810a7e397829e8d2b1cbc34a405b8e5e016a3ebc7d703f1264e132875e9323006417c498f87b60f8436e498d80d201bc0a9498b8b42168c36e462d88da109a0a1c52f0a4218b40a1414f846e236c2a2814e9313158413d85bc930f0bec47f498585f60e224c1c95503cb07940fc46238c460482071c0e302611e3605585ae8e5f1cbc3c6486f8b1a21ba4c0c2610fc115ce0f385728f0b03dc09f472f8e5e0ebc3c248718abe08a4438497f81f608a40a048a38452228a4bec2a9087d25ee0d980f702e925e613a88978452225a4bbc0fb0e2a1f54131497584961964327497381f620dc38a497183c2089c0fc496f87360eac17e420b8ab61e52101c20b0a5e080a4b6c2290eb125ae2c08233115514e629c852b040912e63d487af09721eca4b4c96908da11c43be49698f4e11bc3bf496787460edc17e43418b7a0d042df487f806621fa2b9c28f0ae525962f386210241258e2a889308aaf0bcc2ab43398a3a0ce428c4961809a1b124afc2d3059a076c413495d8a9a173a453c5a7114d256e085895985ea00824abc4c90b79255607685ea92a7160c22a84510a9a1084406891302612546118821c860b08a407d855f081e07842bb81190412193c32886a5032e19d4182842a929f15943ce49358ac61ca2493c7cf117715a41ed85ba9087161c421419d89a60672205c229081522ce11588b2867b158c19e47158abe1c52454c58711511f8611487e0806300bc0188454861b11a418648af8af222ba429c58310a50d361a68926860b11a4182419d8ac60672205c1e111750d5616a840a86870d0c1aa48c58aee231222cc58308b122fe16c88be8e1311cc384491b8af624d2487c479123522a615b88a88fc3157c3f0425d8b06097230bc1e90c2d22260e5888890e7106443948d18ac22342175c4d305d51e3e268890e802b133c00a4787899a1e1a367c5a70d9d1b5e20f86d68dbb1e3436e434b80620d2a180c03106010bfe01882fe8cd31e3c0048668929b038c099494b8af6252c3cf462d8c2a07e2186c85d0c5a0c324a5c57b125d252626785bc91ff0d642328308915f082447f8651071a19d4457487b90f607e2497c3af0e8119a63c78013002219a2495c79b06e61e8a492c40f08c2109a470c46505f61a2435788e1071924160f78686919b04ac2c5882a91570a740f5821a9113040c4554315862a0e5a415c47911991efe13d82cc80e70a742d2807285fb00c417e407384f607ac087807304391d162af80fd097624ba2ecc27f11111446230840f105506960ff8446802f005c0d2892c88170b9c3de41a5802e02e447a85610e821c942ec873e829f1604423812b00621d1417e4017892202e4494822503ae247446d88f5002e053c28c851d06720d24029840a829f069428f851100a6069c0a745118a0e0c8c1a4840b80d224aa0d2c4a70a22141c4928053029f170c482814e8087146428e833900da0d2200bc1d7034a053c0a980170086014c3df83690a0e129c28f41a583ae2494205836905a2069409b8007008620924a3c7d9088525062d582af0b9903ce0f3840f0aee046c0ad80f3088e182630486b092030e3429ec67f0a791296273815d094908362bb8901041923560f7808c8173247405c4853911a13e417e83910b951c062bd805b0ba62074062893481730894494872b128e1cfc2cf88db0e7215ec2f6873b0b22117447687370e5e1c044a087350bca1c944a4894b10a61fcc2df82d305960d0405c82a30552253446a81f4929b0d042bd8329094e0f8c2e5839b07fd252e39a83590b3e103c2bd827f0e3e157c07e892f0d461abc398839b0e6615d417d867108860b94272836d0b9a172c06383fe929312bc25d85bd04fe1c7a4a3c2250af617b44a2c73b0bbe250e4a08734925b24b43904941874e1cc2476c56311d924fe016802f043d24f60a7801702a524ee0e580391273040c0aa4937915e0e3249ac5910a82))) (q (q (ReplayFast.packedGroup 6 0x98a294c5610ffd14862d286c4897326a43d1449f833e253219dc26d12f50bde19d878f09a20bdc00f8872890316942de447193660ebc3b083af0f3e0ebc2ee879287fb1584370435d8b420d72061c42101850ece1f0831686a309fc3fe43178012004c36b42eb8b4e16a4009419b804e188a072c3510611019e11a812b033620ac18b821e806308d40958218805f15b4018802f0e321cf403381250f5a15bc2bb87b50eb20aa41188087043a08642a881ed0b9e231c09983fd0cc6016a033c02f0e7a1c6401880e50f6a019c06880d5019e018c4138501122610fc2d489b107fd019e017873d1362019a110c367113d05b60b682d08403177c3d9416d908201e61fe843e80cf05b401780e50f6a019c3d9873d0e3200c42b687a30af21d6415482d1035a07043a682210f5e080425c87a9106a177c3d283b305fa127c4a984e500f108864d088410aa2021440e4201805e1cf407287b500ce1ecc3cd87fb07520bf43d2889302590706095822082db00bc39e8031046220120a1c3390db904b62ef87ae81cb00bc240873c80cf00bc39e8805005e00c438c873d0a5e167c489806300ce1ea41548231134220343b482d10f5e13943a981ad097603f403cc52b0a421e6c3fd83a90f021e942358359084e200c286406780ce00bc3ac85790f4600c4297859f105a159c39e87170eea1e2c2b685210f3624ac3f983ad00f2039413d827f0f021d343d7875f0ea625b40db847110ca03dc0a186410c8e00cc32b81970c6a04fc40882010a52028625e804702f1019e01780310a5e167c489873d0e3215b41548231014226840e0876905a209ec0b68067010604b43cd890d05e60db41754067843204ac0ef8067013114be017873d0f6a12062b887cc873304ac1108152829f0344067809300b604bc10c412d908e1a1c096821a80c70344067805a805f00c4031802f075e0e8c4cc4063805e2024384402f8d9e0e8c29786cf075e15b4240802f133e0ed411f82a900c62034227896b043200b4049808503820b44407828480c715442d489bb0436014422783ff087d00be367852f075e0e642b6899f047e1fc42a1896708ae00bc2a089130a8a0edc1da83af0552053c380812d0b9e22e402880d1010602541ff82d106420c94407806312b51206367823f0a5e0ebc1cc856d0ac20d3c46d8481076a267c2cf8913055220342e7844f0432086c0168083012a024c04281ed0ed20b4402d83ff0216018c190895906491b3e404852f0ada1b3c41d873f111211ec4a248898d9e2474394483b84660aa41a7859f11aa09521ccc4750fde24d411f83988a5f26e4297482387461cc2297c9af135900c6018852f0e7a20163ac85790f9b26c43d147b988fe241a3dbc5e50ec5040608381010d0d1b5e00886908d9f1c842bc87328d8b09f42de400180021b12297c03107320e8c1cc83af133d0e66390857910121cca12ac59f0b9900c61cc80310e7a1d8c12a89b10d9d14a6294852f049a092c04f809d0bd6057a367c3a50e7a049411a87190d9e021404a85e50f5e07143dc46cf824a04ac11a856d043e15541a584f904211786280834a8ba722240e587b70d0d0956018825507bf26c439e43b18a2e01be037851884ab00c43b1839904aa1ecc2f183a58f4a1e6c1d4873c84ab1d3412a88350f5208b42cf83b10f4a0e943cd43b18b3e04942b684010bca1ebc27c88151216172c1ff879b0652167c2e289270f9213643e6425584aa1e6a175c8550d9e1b7212ac74d05d61e94092822d0e7a09bc12a87b30bc21ebc44983b305f90bae175879a86f7178c3d942eb824a1cf41d682fd112608462f287ae818704b422b4031873200c406183a31012030e06189a6841f24fc2e988228187030c0a7c3b7029d030e2b68237090623bc46d85430a8a20ec061403180620e7c4d388810ada0e6401882eb041e26dc107856d05d626d2107c3b50e3a0e541078737114a0842175c47b07620bf412e888d0a861642108c52b0a5e14842cf826f03f2191c3e983b10e5611bc21388050e61083e2b683b108ea106417587ef05fa1b5c22b873b074e0844107892106f6178439f437b87be2344008837a806300c44d389b98746202235ec6bd05dd269e38483af13311c2639985750e7100c6018870907461c92384c0310e1211ec1d189a68e1300c44dc83a30e1126e62b685610b2208e44044031910200c423d89a7075e1e4c2f28798934f1cd42f2873a806300c4440c725075e1d82018c3990ada269c4dc82eb1102150c2a080309103269c3f882390e131cd4188c5e30e7d0bae27c88810ac6216c20c889308a60bf4188870904220bac21d84d5098e173408485a9001126ee49f85d304360874097808500b526e61cc89a7136a26de1d787990bc21e724dac73f0bc21cea4d3c56d0ac2164411c89a70e76097449482fc934f15b42b085910472179439a419b807608d40958219043e02fc0cd80988733269c4da879b0f6a15c41cc87a2936b269c4d9c7630f6a17743d249b1873a1e6a4d3c9a7073e0ed44d6c7410ae21cca4d3c9ad075e0e8c4d349af875e269e4d3879e935b1d0439289ab8bba1cd24d4c3af0f21269e2b88790934b1d042b787388697116c1a58452920b167c0e048f9899a10f2092c7a30aea1eb205fc5550256115c49e831680f3167c2b48373024a106448687f30ab2) (ReplayFast.packedGroup 6 0xedc3bd83b50f260e8c3c8813b0f2e0ff417ac5d70f3904ee17d870282170e8c3c885810e9608fc3bd846f0a5215841fe83b50f2e1e4c17d83ed0276139408586e904fe074434a813d81a20b4a085c79709d61e4c1f6840f0ef61d2c07d8423102600bc38587670f061d4408582f5067e09ec3ae859903c604f42dd85a30b421a1419683c703d2056c08a860d0cb90f1e3de88bf07aa027c31d83c6827b0bec207846f01f6108c409870b0f0612bc26484d70896211c3428115027a0ef41aa8710867f17042df42f584c209943e4875c8277103c01787e50eee12bc2cc833f0eb9042e211810b0f261dec3cb82fb102600bc3a5870b0f0613942758695009e03440ed82d305a221142dc85b505ea146c1f1806900ca0ef404c802100fa08540418779113603641aa813a8d2b1a5437c81c7054a146c2dc82ca8df31fdc04282a7119e254234ac337069114a63ce85d7076a1e4a271c3af0f31104e1f680438ca2194c33a867f085d00ae02183af00550f4e1b788bf06aa20ea015c23f0f3a1e641db81d709220ed43bd802b074614a44b3879107a60ce428e8519069212bc029898d007a0444412815501d205fc2ae84130f2a138c22587970afa213a225c5110fb22492209c7ef11de04da1e9c3b50f260f4c11f849103ae00ac42b857b126213e4031869505a10f4e3ce82bb8bae1e7a021c23f0ac20edc46d83af07a61e643bd879703f6240c2f681d709220ed42bb879f0afe00ac3c9879107da0bec294826104f61d742cc804303ce13942e386fd0df61be4325867f0cea0e2420985270a6e112c08881ff11d5010e19c80430a3a0b4415d83488eef1ddc2e3452985960b4c03181a90085081613f85288103082410280b1010123e61bc81f891cf042c06e834a91cb0bec45741a1834212b2471c59703a51a3627c894081670fbc04e838f0d1a02ca3f3c4690a22221c0a040e18af6158424380e08bd3157c3f3439581720e5214bc39105f90a5617d84690232078401781f90c82191c32686af032e2184223885d052e0a5420b85e88fcb00bc2078463128e1c5220ec41d0fc9232646485ae91c30d9c28e489b87da0e3a449c3b30b7d1eee2c387ba90b303dc0f082290232226c42c448184f612021d9c3db0765139e273889291bf078c07e826503f123562b288f491a3094c0d08168914b160c4cb486786420ca427047c98b4a16fa31fc1b711a117862b085bc8a97048c2a5452182521782238c2890c7d0e3605b808c868f034c031847085b30d1c4b083f285af0b5c16c838c84bf161c2d588a504bd005613e85210b7e0f6c00a47ab8d261ae447147878ad225243e440e1921a167c2e284d10f0e249c070476f8ad2255c3e4476585ae0b543b288ff0edd1e9e2af80fd12e11e1e2cf87888eab130415ac0fd1249088e2c38127056a088a01cc03902060082379c7550ac21bca3aac7b30ac61eaa1cbc36710cd0c561cb831505fd0de60f081e30ea9022e1bc83f901151a0e3c3868309921e9a18cc03f0631230e1fd85ce9037123c3f8470390c2230c38147bb855e086a255c81b09b6132a0d1c4ab0346140a195c32b0f75234e28785ba8f7700443dd48d188da03e409f40eb81d6045430b48cf843207b4099488d88f62232051c3d1014522960b585cc85b70b6c21541e983d2056c41c443791be10da44fc4870afa1e3c427838305de168c3c4462381f6188a2e0c5a10b46170426b868487a71d5c47a879881170e5c04583d291271054221446788ca119c3a34877822219343f1486390ee218c2e282bd0e7a0ea423840c3883211cc43984350186222600f82dc90ef1e6c431c5c5057a21c443146c38fc21b0c4514871876a11c2432c5db0e75218e39883a7135500a60148027088d20ee25f84248f77002400987788e0304ac2c582350a9a1544431834a8733162c1cc40678b16019a259c55f1075129625984a4888b15dc222420f8b0e083a101c2030f75187e2ba861e86870d1c1a146c58b0e2672217c575085d14ae017852a873308bc1cc44138aea1c0216dc2db082514fe2ba86c4862714fc189414f8462053a033c47900cd211e2af8972907708b44bb48038aea2382252c59b0949111623184448bbb15e4401454b801a1772107c235041d07062c581c0817f152c05f483581f621c2182c469060914462ba851086ff15ac1bf47e3805e1f8a33dc5670cf509562bd82548dab161c36a40c38b16030a19fc5a51311007619f801c81c7067c071402d805a022402d458d8b1a218a416c4d90a410676191819c905711a43a6470d881e118c38648298b1621da17bc78905ee1e3a30fc2fb08c2103c30f89010d62069233dc41b11f110be23482fb121110a62148525085d0d5e2af88e686870d0c1a2867b0d8e0d5c2fa481987b60bba003c2fd000d111608c8444900b04642b94803823214423ffc48710511ff646784468407009401382028fe7153c2d182ef0709007600e82f887fb15f41fe40078afa11d4003433d88ae114406e88b4800f106445b8457000e037419e470989221c223ebc12b0b1611e448788188e1307140a94701871e0bec3bd452b83c614aa36bc55f0a6a14c43eb46cf883612b2362c51105f62392311c55f04c50e2e058838a8c4312441a745dd81fe05340de81cb00b515b62ed87988a5f049c0a6411f8bce188408f452b91a6)) (q (ReplayFast.packedGroup 6 0x15d40ce411f804e047a22cc5750f5503860708458812308ec048429d84760a720f8c2a303e11e9611887a48f1715d44c245718ae2226a12fc2af04bd1dbe11988ac83ab03440ea46958b8a1a52311c55d0edd000e11780028b83157c46f426d84da1e9a200c22d0c450d1e0298346877310041dc40d78802035a1f1c40107c50eee20083ba869310041a4436b88020daa1ffc40107fd034e06985c081ab03542e04407880e1702204c4090b810d861b085c086d30da42e0436586ca17021fbc3f70b810fd61fa85c087bb0f742e0439f873e17021d3c3a70b811db613d81d70ed90ea61d485c08f07259c44643b5876a1702396c78b0e5a0ebc3c144458fc21c6c22246158c2a2132334c8630e8111662b288cb090e0f841ed8383109219a212ec25d08b1073e13c81ce921300f4444409180c6049c048880a821f16a408748fb846a23ce04186d491c700f410748c38926248a455c58b115522f6099821a907b079c471480f907a0b2c0688690890b042c4074041890a01041cc47558aba1d52446c33f0a862232452c473083222922acc4190ab10c5647d83148f4b22f437ec0cf0215174623f84548b8317443d2429d88fe23cc2e0410f8d22230c02d40b5845e169413d86fd053a043c16681c3016924061328900920f06b416849058b42107c27984ac920711fc0eb84c909e61462480c1e900a923fe210858b03da156247ec1e304ce07e2479c1d70e0e00f411d8153042e1f1a45ec85305960a94031489984f61db2444c70705a11c0e154870290d708c4456485384620b3416981db0e0d21360db87849053021410c4793846a20a22e8c5d10f25210e4b3886a8ccf08a4333473583fe1122370c23d119d17461d78734856b08f447642918abe0ad20cec599052213b40ce41998d121abc49b406b859a066405b806b00b5073e0e78437019e1c620eac1d50ba112761d6849c8bd309cc2f4458986e616242ac400380061b8212dc00304b51dde0018776839f000c0e7476d80061db2381c0030e050d1e00183469083000c4444437800610da061c00301851c260018708907f000c48241c180060702031c00300c505b6001816c829f000c0a7439980060e62033c00300cd1cbe001872e907b000c4af40b5800602d2413c00310a50d36001834c901f000c41f47f78006210a3f9c00311791da6001884c838b000c0e2473980061da238cc003101d0b7600182dc85c7000c171432580060c92193c003064d0b8600182e08e0f000c44c46918006209a18cc0031079042e001884080b7000c02d4057875e1cea02ac26b0215013e2b487f2801b124c1b38318801713ec155843e8007002c001800d0d221c6402b8055009e0ebc3fb444188821c1a0d1c44103451a363468738867f0cfc39c45218a421ce2473c8e70e71197632e87388b83170439c43c7878e1ce2452c8a50e710c5622083148ecb11043b244ab89561ce2446c88d0e71227e44f87388187030c39c47018e021ce2414c8290e712336466873885ef0bdc39c47d78fae1ce219ec33d0e71001e003873887fb0ff439c435d86ba1ce20e0c1c10e710496220812491df11044ca40bf817e1ce2110c2210e711ee63dc873891d711044d2403180621ce2362c4410d89053e0a7873884bb097439c439987321ce2033c0670e710d2e1a58738893f110424f48db923e1ce2429c8530e7120fe41f873888b3116439c44cb89961ce2439c8730e71205640a87388f1f1e3c39c48cf91b61ce245bc90b0e7121ae47e8738909f22dc39c484d909a1ce2425c84b0e7104be0978738825304a439c444f889e1ce2280c5010e7113f627e873889e713cc39c442188421ce2095c12b0e711266220849888eb11d439c45838b061ce22c4c5890e7115f62be873888ff11fc39c447988f21ce2241c4830e71121624287388937110424d458b8b161ce223bc4770e7111f623e87388267110409945038882140a09bc441026d116e22d873888ab115439c445388a61ce222bc4570e711146228873889f313e439c444d889a1ce220fc41f0e71106620c87388603110418045078882141a09ac4410269125e220849685ff110417f447388e61ce223dc47b0e711276220849c8fdf1fbc39c483b847a17b23ecc5e90faa1d1214fc01302dd096e11d827b086e0b340ea829e83e316ac2e685cf03e205ac12c825703e6028a0f8c00f03e2028c12d47ad8b0e167c15485ce87cb10041f2479784fe252239cc7390f2e0ebc3d64779848223b23bbc0630126202a0e7c2d3059a073c14f476f83c609a40fc476d847610da388c08501311c0e11781d7115a161c331806312c6083a37ec27b12651bee2b184870e51122624488308df315244ae46f78b0a1732370c2d3059a0a9c39746db895e0b9421446959296173a32ec41910d5183644087628b8311fc05f88288b7315a43b6876f0b42263a21bc2d30596034414f419d8eee171c29b86f6821716641268839013a1b6a015c23f0056138c1d783b702161e542b187ef090e216c1da87f10a92252c3c9819d086e134417a433f8afa1b82085c23f02161e7c4a5833f05520e8c4cd83b50a52210c45680cf00c624c427d88f28a5308fc4cd88b90126021442082d0878f11ec27c8952867f0edc3bd874b0eae08a40f083a30f220bf409d88fd0f2d042e3a583b702161d5c0f08229047e) (ReplayFast.packedGroup 6 0x21c405809100c60262001c003003607ec09c80bf00fa020c042872f0eee019c3ba87a3024a0bec08087a9081e11843cd83a901aa1a1c06c886b0f6a0fb42b8853f0d1e19d422184ed023d035603380bf0106000c08087a90abe1e8c042872f060603a400d823502061d4c06a87b50e061ebc24b84bb127a044422540d580ce000c0818753003602fc03e87a3010604043d4879b07520bec38b87750eee021439782350bb615c43d786930d16198435287550f661db4168875f050e1c1c0f1805d0e59019e11a80bf010a1ddc04a80d50e5e1dbc1da83af00cd03563978709042e0b4205fc80b00c608d404c8091800608d40a2803d0e0e0862033c56d0f3d000e11a80670122000c04c405583d20152001c00300ce08d401e81471111024600181270121000e0338003046a0fcc39782c31051024604282170cc6016a033c1c3012101061da851480630f241ff401b846a04ac0e0801b029a00f438380950061006e0e08235003600f40a580bf0ed1006e06a80d100a60e64241806703820a74095858b046a08543c9858d0552006c07f842111ce141425384a90f3601041178285000501062c5856906ba0df42dd401b825608d410a858d0f260aa42c5821f0106035406880530732120c0e0829d00822104171801b02061aec193850506460dac28a43278732120c03381c1053a04ac2c580410e020d2c2a1841f064e13841b584090b761ebc3da85d50f650c9e2a98543066e0d841c283b885c70c9c17185050695085606a80d1046a085433180d58b161da4383855500620214043805b0a42035228ac3a90f3503561cc848303820a7411a82d101aa1ebc2ed87b487e708d40a680911211085610a809885c30ddc17043dd82e20a021cfc6db0b75070e0e1806286cb013c3c4426384f61cc439d84810f9213241d9425582ba0564340422f845e04ac455420b805e220a104c56907ba16ea06bc7990eae035c3ce87cf041611142508208841709bc12a876081af1e7c2d680d7096a1d742d5820b0413118c07d8757045204640f0879f11de1c2c22287e10d8613943208647050e064c37b864d032e0fcc3c8820910be25fc363807f00be17d206bc5150f321e7c3cd8597081e03ec2af80d70ec212cc1168263095e12fc25a852b0c821abc2e181ad0bc61c2c1b2877b073e1e4428881150fe90d9624783648b87157c231840f01f608b41318647032e165c29584b3096a12fc385813f022a1fd441187908a2b1e6c2ef887480cf019c04187d689b704fc443851089231bdc1ff4347813e1ef217ac4870fd50aee26d878884ab1e6c015c84910ea00ac1fe879d01ae0aea015c0d70f3e1424398802b050e0d1c3ab828f0eba095416582d104f60bd406a42558e62142401580d70f3e0d1c3ab828f0eba073c3a883b70ef609543a58469050e06b40858859019e1efc3ce43478e620954284802b050e16041a3810b038e02144a8834d843207b409943478e6209543a586fb0f2a03ec1d18791102616041db877b0a1200ac14380d70f3e0b4406a834700c6175c3ce85610126254410c85510222069c22584af0a3616ec422834884ab14240158287076e075c24886630c1e0b441da805b012e170c19c83490a39035e06b873082db1dcc09940d784aa1d2c0b680d70af614241db823f00561e0c3bd87f110b60a1c23483a30a821e5448d85290b9a1e441f4875709ca0bec3f0864b08b109562bd850903ae08f442b8931069a1cc401582870cc505b62bd82610416167c102816d0ea1082e13b879c81af212406b416d83e209ac3ae40d7890e1e54248874b01ae1d4407c848f0ef611ec284880f0e62018c015828705a214543fb816d04aa1d5c3c8879d0232082c260844a90f31fdc456480f8af621e402c800b126216a441183fe81af121c3ca84910e9611ec2bd887903a2203c130889b00a601640058931111a035c2d483a307fd203e0e8880f0e61226e130888d00c61cc2446c76f05a21d5c14386c290f31e6c43ac3b50e61214e13787608f5719ac2f845f98bd616c2003c3b70746001a027c5470bf2013c26d88630f560ad43b047ab89b6214c3d5847490a7013c26d85f910c61d8443a8849847e1cc2418c72b0dfe1c9c390873304ce0a52396c72d12010a56396829481931cb4064419b8e5a066a02ac72d00a91ef639687bc85b71cb416d415f8e5a057a1aac72d06a91fd639688be87e31cb41f842998e5a0a6236cc72d11611a0639687f4863f1cb418f467d8e5a1a022fac72d0be9181e3968606809b1cb402646058e5a18122f8c72d0cf916c639685f08ae71cb443c429b8e5a0a6a101c72d0405136e027879a81bb03740994109800a003c084449d8ae61c8a246c0590db1013e24e85a10b460bbc2a7854d0ace013c2d88186809f12342d0898f0b42013a24ec5a10b460bbc26d88310b42168c17784db093a11cc42487af0bb617e2424c5a10b460bbc2a7856707ba0e12418c48d093a11d22d8c5b107091eae24e87310f3617e424387990bb60ed224ec5f90b46168417784db093a121c1d7873b0bb60e9a24ec49d0b7216842d182ef0a9e159c2da8384893b1cf42d085a305de127426dc5a30b4215342b381870876136c26e87a78026268a3d2c7a510a511de1fc873287a711dc20c883086cb0d9428f429584520a52064c55b07a502ce06480b2833b)))) (q (q (q (ReplayFast.packedGroup 6 0xcc640f80a2865f05c4400417b82f6028a0dfc1bf0145012e0b8804a864f133c051432382e213820e4c1c9014507760b881dc83bf05c40ef416982e205a20c2c18501450c3e26f80a28307060c051428582e20a12184c4d901450b7e26e80a282ff05fc051427d84fa028a0bec17d014507360e680a285030a043d74097812e0b4216ac1a90a050a06271873a84ff013c1a8416382c6028a083c1071131073e0e780a28247078409141bb84fe060430a80a28303098413f87e9014502e603182d0809b01340dd40738a8e01ca03ac11108a901ce03a807301461694391826b00821c842cf8741051e013c39b85410a9a1cc42af80fd0e7a20ec1d5871d073620c444b822905fa11ec320887708ad01d603a873a80e71b7c26f85a100e501d617b859f017101ce16f886c80830bdc39e80410ac201cc119833f0e761ca403a80b98bb61d0205ac27f0f2e224a03ac59f0f5a0aa4406844f043608640f78393096101ce39e8041016a158439288630e820c2439d80d30e61010639880730b4a1c8c05c87250dbe01d439e8561016a08cc13381e30df61cdc2af832d0b42164c2a882f70e5206044758741081e123c395871d0dfe1c9c1cd83b30e661ba417d83ed014608241b780410222045410d87f5050e12dc03d40738e7a202439e80b90e4a01d410280a305ee158405a82330e52060447587410df61cdc207848f0e56117438e86ff0e4e1ccc03982fb07da1c8c2cc855f03c608241b78041022a006c3fa84b709d61f9200dc3530035082629e83888303167c3d6880d0d8a074401888d2817302e439b88630f9e1d0403a80b50e3a1cf42b08181055e25042e784e509ea1cc41d583b30e5616ec25784d70fca0c5c17d8476830302e439b80b50e3a218c3e782bd00ea1cf42b08723096612bc2de828110c608243a040b990c60b5403ac73d00ea08cc39281810e7501d605a873b0e7a02e439b804f00ea0c260c08724846f069c09941818bca0bda03ac73b05ee1cc41cd85db0e8201d440640b98e7a15842c880b5084624a424c40b58e7a158417b82370c421cec1848741017223b44678737016a179439240b5816a20fc39181e303010c2639e82370c421cec2ed82f792861cf2178c7d50b8108262cf84d904121cf426c859f0b0e17142b088170e620ecc49382e38736041216fc3b30e610b5639e80e10e61082610487308587135c18b42a78a3e0a7e26a80a2853b15a41f08816850700dc184420f8f1e159c15d8819041d09e6015879884bf175c39f425d8aca00aa12dc5b90f35093e009800900220b7a124c51d067208d61a4898d00a601a4117c825026d088e20a84a4842b0fbc1c5421183ce0a3c41c420f809e0bda0e9c7390145001e3bc87ef0472001a05fc5770c9a1abc224844709ca1f0c29c40758af608cc15480bf0b9207441ff83290a06231c403821b00ea02320e8c2a900b203140e5c34d105d070e2d582a30b9907062bd833f08f6150c2a08931116e121441341bd83a2028a0cfc3e11115066613c80a282d705ac0b4819f08a50606130827f0fb2028a0a5c27f0145051e16a87ab006d0516344836f03a60f0c3c5412b8bd601fc2d8410589ea041444a4127892210fa092c26b0b32245c0f48346824721ec308808080df01bc1a4411f80421d62083c1c304b503061e880c107fd032629b80c8820b173406383fe81cb013c072406b80d60b2a05bc0b700b5040e198832f061d03962b3855881b7046410540d3867e11ec4b7825c8147028c3a840bf85521a5421f85510b4e140c0d3821a814b15e434486af112215cc22340a38e3e0ebc3a94091808a01560f380548107020c12683c1078a2322041c65b0cae18ec37283bf0b5d01ee275815d0c3a198441c40498552203421f85a907fd008639e80210ff21e02020c5110d621a9435c840f01fa078c14884c3096e19f42f9803b82b6036a010c3030e9a008401d85150f5e010406c838700061d8c1dc82810b720dea020c0030ec6218c3da823503d623cc3dd81230f6a0abc2d585870b9e028c12f403b8e9a145400187b680431d34072807b0d0e1fe40104039839a230a010c0210f521e6c01d80030ec608d408180bf0072218c3da81070092020a010c78100061d8c43187b50b0e08d406c879b004207ac36a85ab0f760abc03e8111025614fc1f485ce8043108c01c80e500061d8c43187b5008200840e68210804308d401d8103017e0534048812b092e0084041c8a900b50086036804900420604178828309b222740c28927053d01ee3a6803901ca000c3b188630f6a161c11a800503de020c47d8223041e207401e81cb01a601843fc879b06ee01ec0528321065216a40b7810505f20db41bd4105820a15ac0aa8431030900e607280030ec6218c3da8235007207bc04187c5041d0396001876310c61ed411a81ed11c6039201cc7fb0d0e00ec11a811f0ba604440958781023e036417d8387024a08d449d845d0076026403e8039033219ba08fc2350076040c05f871100b5039600781ed0246174c1074039846a01442a581cb01061a1c024803900e20b94072410785e6041c010410d813e027434040ff849214d412740d989720e8c3e640d582e2043205fc1bd0a5d024601d8938810f0a9c414401b85ce130c33840038006006c033c3b70fb5006e3cd8003075a1e02001c2350006) (ReplayFast.packedGroup 6 0x118417d855f0b820824079801b0c9601243fa408980f21424036888100861cfc039856107fa081407c80890e62098c1cd875f0abe20c42c080408113010c4944079808600243a0406d80860024334406590ee1902030c3af0ead01262758458808700241f988708013010c1d7804300160024440857b009209043108064809300bc385802d0ef6010c00488810e9601243af81e300da1e54409846f01f6100432086470d5e1f4c030823907461e0c3c8840f096614440a280130856128408a835480c31d2c2848009110201b43ca822d10a6010c2e2806080db01243af81e30a120024440874b045a00bc429870b005a1dec021800b0af6171442d800704720e8c23487570f220a24238811905f622bc46288b30c9e194403f84e507d2196431e86750b9621fc2238593082a092c0c882d880930024440874b045a00b43bd8043001615ec2d580490ac6216c0038239074611a43ab879102320bec05f862700ca0f140d9878480cb178c3ce40498a120024440874b045a214c02185c50f2a0124030c8430eae078406b8846809316ac016877b008615ec11c83a30d1a0abc0f586d50f761e442e7807d02220fa429f4043801600244408311005a0024440857b0b8a158402188d7078a1cc4070802f0092249c257839b072a0bf439580410e421cdc0f0826d0abe03f432086470c9a1f4c49284f908f62054447845480931cc403082c300910186398859f001615ec17140438af6010402140498b8a249c14e83168087091c2b0859f005a002c004857b0b8a1cc4070839b00c20bf4496804309f211ec40a88b701a6115409482b880871cac39b83b3102e12bc18482f1052100b61db8928802711a446e4011881e118c01482fb0a22110c08a84a10fe9002e1d388748013049c3ee83030af600bc04680dd044a08cc11f823d00f205b42b18487020a002c234800909a60ce428f84e509f60d8c19a83370d22016c21a8439102e103437c80e901761cfc167855d018a09840f087ed0e3607e2004c08d02da121c2b180dd047a022427a80130a9a16a4175813b0012004416e829f0869004e04484f5011a05b4243856301ba08f42bd802d0656002400880130aaa0b7421a843b07820a7a016c4fb09ea0c0c06e8233047a01e4046816d001604142438563047e089415e857b0b8a142408780430a3e01b41b480650116173c1e583e907f2205c39f81c30aba00b41a581190ebe070447e80e906ee0122045c233047a002c17f823f05821ffc0c4857b07360f940454043820a0c0c06e8233047a01e4046816d001608fc11282bd0af6134414f81c30b9e05bc39f80430309070e07b85c50a120fa41fa83f90e7e00b431581190383190434486af085e1cca044c0dd046608f403c808d02da121c2b1823f0af6070c28e851909a2131c14f8089080e04ec2e681f507f20626021873e827715342d482eb001200441e082dd087502262e585a9062d002e2bd83c709f2229404482970b96002c1758130820b037411e810480f3037411e823f046608940468303057a15ec16381db021606f416481c7021e07c403c87370ffe1c7424385630ebe09942bd88a7035a03dc234813b087e1be4289843505de208447c8647032e04fc08c87208277171428483f70e7e21640164079878e13e403c82fc81bb02342bd885b02d902361f9813b02de037409c857b0e4202340c2c3a7005504ee0c2830302de0bf406e8139078e04ec1f987328277046411481e108de03ec2ee813b09b61ae414381ad0c9626041654185860605bc17e80dd02720f1c23780fb057a17142848225047e06140f08119060a009439985dd0276136c3f3807f0d720624019864b053217040264185847e08cc3904153845e054a06ec57b04ba03720b7c39b005505b61f98736811313e423d8338808714242e282bd005a07840fd855d050e0a8c348875f00ba02242cb826901ba08a436188a30232193c3218659112e23e412580e902da05bc3d0876b0e1e1df4021895505f611a41f788c5032216c20b7c6910af6216c16082f482db1a441d5848f06ce0a9c3ca4127875600aa082c23f0e3903761f9871c81130f1c11082fc80c30ca4082404982de0612016c94b0c1a16b413f8233077e1024154802d0092023427d852900c621e2016c1c108f607040b682a904660bfc0168315105e1f4410c81cb03a215440d38126805b07041198089021622b448a831309f6143c016806101b90c4e1c9897c81bb0aa411986c50aa216ac10d8285093e03740c241c1855208cc1898728811b05b4154823305fa01241e384fb0382072c1c6808d115a07443fb891a83970aa40e541c1801e07bc45e416d855208cc1db848f103622e448d85450a820c4c0e081d1043624c40b644098e820fce1d7802a877f183413f88d50055097611e825d0bd909fe3068279075e1c82082c5a70209031637d885b047e1c8202bc5e30bbe183413c85df00ad01261548049101a10fc2a880c5105d05c62d083be814709fc05140b5816a028a0b5c17102d50f460b88866807300e405143c5905a028a17ac2f501450f0e0b8848c83e305c40f843c182e21e9a084c17102110efe3cb80a287331ee4051438b82e223421bbc41d0145081610280a286c31e1c0514015802a028a0b2c16501450d462ec80a2869b1c64051434b9142028a19fc86d0145)) (q (ReplayFast.packedGroup 6 0x1a400282f906da1e6a034c3210276002404783b907760db44c88098803f000414e87cf054e0bac16282c102960ab408582ab00b600fc10782a90546022428c83390a3a13242db806903ea0f3c16382fd08aa01c4098832f02aa001400f80e106da1cc2000c50903a201b41d6800080d7085c109806a80e31084305405585960b3c0318244803b15a446c401989860f5c02382e70c350006107806d0ad204ec0048509005e1dd438b87a90f02098c130827b02961d7c07e81e3000211740b9874d023e075c481898f0486007419085a30b7612bc02a85e9044a0db417c8019003e055202ac3bd051e166432086470cae1bc431a8211122e02440f4815d02b2026c04e817906aa13bc1f485c703160d0c1eb861a803b0024481898f0ad208bc36e80e7066a0e12000c00900da083c3d4878100021d64131814b023e1cf4118827b0ebe078c07e82610e2e1dd42b48055070e0bf400e83bd0b460f6c11385bb0d461ab425786570c7206d439682870526053c4838182803b090c118858b029609ec1078569001208bc0978551131616d43b48363070a076c068851f003a146c038844f012a087a097c58b0ad200240cf88ff0dba08e446d812f02d1090e2b4854f06ea0df411785ba8003098c13d875f03c6052c07e82610abe002438b802f0486225c3a6847f03ae000439e8055873a1e8a000c28f0b32098400487170eea04ec28483ed00021a6c35180550cb21bd42e384e50a3216cc113822e80ab0a3c2cc891700aa029c055835b0809000614785990cae1bc410881e90b8e05740ac800084870a3c2cc86410c8e195c3e9891703d2043404f83550852130c16d420f8276013c10784d108e60764279806e844f15a41ed839f06d9039e23f886880db00243cd406581ce05a201fc47d11c1003622e82b10566016c1528279050e00243ac874d001a1e0401f83b1045e134418487a908c20a7404482c705fa089c2e8806504d900fe0048781054e0abc23087a906ca263c0e1400d8566071400482b100b60a941b3803f00da097419882a7095e13440a987a901fa103c3ac82430abe09b432387d3085a0b9400683a106010c4e07d883706ad0c4615282ea860b1394171421d843a0e4c17842d581120b54178430385760baa17fc2af0a350bd62e285068113172c04442f18b9e0222175c5cd01110b8e21f808885bb13f404442d787f60222164c4ff01110ac6158808885670acc04442ad855a0222155c2ab01110ade15b8088858f0fe404442c38a020222151c2a301110aa61548088857713ec04442af89ea0222153c4f901110a961578088853b160c04442958b520222148c5a701110a262c2808884ff161c04442798b560222135c2d707e1060e1358182820b09ac08241238452048a03cc26b00f101561358054802314b400840838b2a020a048c26b012101ee2cd807a828b15d40a2426f8abe1b0205ac569016902de2c580b6802715d4009407584e601d2039c55f00e5083e004820e84cb15dc3f641d98ace12aa00ac569002906260048188833f15a40cf40db8452036a036c1d900d908ae115847084c700242dc425d83b20e5a12ac26f12e1082e2d0820a800f15f400340878462021a11cc4c9120908be0048918844309e40e1c1c30ec1082e26686ce80ef023c460807681b30364466838705f9001e1d78006824700bc3258655024506460c884a2840b070c1d781e683e31e04004877e83d71c5c004871283cf0bdc0e9c5e503a31cf40e5c0090e75071e3ba80090ee10096012802704161c120e1c7310f3600243cc85e5076a1e6a0e0c31b063a13120dfc7a9075e1e520d0c55110f901be037851683130f6c15d41858bae1eca000c0010689038e07184ac830705e40ba804704a905ce4b480090f0211bc3d44161827211a4233877e818b092c1268161013e03120b7c0090e7905b61d4873c827700241d2412982b605743de40b78436087409780b6824f132448280e311b5043e27b81a0821b104425b8426820b092c48b8159021903fe2a285510b75038604c839311ed03763ad88350e9d035e3a680d380120a02062c31f0c5d02fe11f81ce814307240a582d2811b15844a7408b8012138a02bc00900ad02263cf892f0f6901e60d881b902e61b64303809d01fd01d60db80f7014101ce3af80fb11f901b624988e08093039c1c540438462052c0e98063054a06fc165402b88d61d1a00bc163030500260048043002e19a44404017802e010c119872100e600ac1cd801700860eac17e85650092022411280090a121d0403a889f00d901d6399872b0232104c24e826304bd01ce01583ab0086005c11987210056010c1cd8737002e078417e802b0aca01240178089044a010c00485090abe03ec3a086ff0e4e1ccc395806d07da01cc05a826304e617a43af82950c821664147864d08f61bc42e387e309ca01d2036c25f0e81012600b823d00861c7200bc079002e142403688810bae012200bc0170113010c17b4049874e09e200bc50900da220413c80430e7e005c036804300920224268873681131bcc44080730b75012600b86f30a12010c1ed83830d06012442d8736809315242c784350e6d005e044807900da2204021873f0e3a15841fe80170c4223d42bf87210e660fb42b7840f0086158403982050dfe1424398826307561d7c395859903ce) (ReplayFast.packedGroup 6 0x6cc3ba87170f3615a43fd8781025e0d64002808f0cc60bac031805b09ca0b4405781ad0a1a1b4c31c817502f2056c0ac80450bf100161ce8029053a003415680690e5e034401e8005065e03540a6844d00ee1f1a06ac00501aa003c34c4005800a1a6207cc23b047e1d3201fc2230d66139a014c03f00be03e4014803f037e1cf40e58153048100a601f871d007e017c01480f98e7a039e06985df0e7d00a601f800d00be06fc073816f05021cf406387450d5619dc3b2872b0e620e6c390845f005e103c3a286a30d5e00a42af81e10e660bec0a2851109ce006c11740e78e7a252c11e8495069d037609e82cb0dfa0b3201fc7fb001a017c0df803f0272118c07380f90a1212ec3a281b709321a9c3668201129608fc1d785910a821dec1ac85df0a1a07a406e40f988c604e42af808b0f5e1ecc2608275031e0f644b6809481cf06fc01f846302721fec006805f0f9e0184073878109761d140db815306b21a9c3ac86cd0421039e3e7813903e207ac3d782730f36098c13d875f01ce1d640bb818281cf078c2af82290d861114205884703260a3401984b705b10186006800901f100fe02f803f0bbe039c01f85090ff60034094800d007e06fc3a286a70d5619dc351855f005e000c083875f06f2088c03081bf08be103c35780290ff6017c0e683af0ef60e8c0e284b8839b06fc22f840f0d5e00a43cd87fb0f0206fc22f840f00be0e743d181c585f6261c0a280f306a90186030811e82531d3407cc499129608fc1a7403f837e157c3fd800d00be07c40e381eb01ae034c140811f04e603e43d984c10eaa0f6435186a70d121bac2d785330b2e1d7c151860f0cc6016c15d803f05c60a241f4878b0f4503e60df855f00be00340eb879b0476000c07e87fb0f9e1db42b48263033e1d7c0948925095e04340d485bb00a20344331803d0dba0abc3e6838701f2152434c84ad001e0e2a094c1bf0abe017c0f0879b04e6118420786a30d5a195c357864b0bd20e743d182fb0a22051400d80f303fa1ef409486e2827b0ab409e8068831f09fc04287a5007e0a120bbc2bb0109049e1db874c810b08c4154827f00c6049c042805a82a7157c333400d801a18320a8c04706a60cca054c177015209420a1c7cf0b7606a4086898f00a21f2c157818e821b1f3c2dd83e1131e0d2417f40159066054a006c05f03a6054400a805f037e00342f280d306f500362f280fd0abe04e40e183af023e095432387d30f9e0a0413183dd021a11fc153822b001a094c1598239038a089c0a1410d8502098c07e855f02720ebc08f82550c8e1f4c32086af0d121c5c2b487cf075a07c423089250032043425785bb131e0abc0e68549051212b43d182530a220b8c08d83e90fea1e2a0e6c2eb01120acc1ce803082a3005402f8151045a0a0418481cd01a61f3c09c8021048e09f40e185690b760f844c782af0a32146c249834900a21f2c17582e3051200c2123c28104c6070a120c0c70e4108b630685e500bd085e3e785e083670904127418f85d60b8c14483fe802b00543a682050e85062e187821681f31f3c4c78031055e0222066c3410b7a062c2df40158c1a00540a8827100be033411681bf01f206cc3e781c30bca15a40f581d1075e1ebc13183dd031e16ec4c782af01221d6413686470f82065c332885f057e0a1c115418f848e0eb425781bf0abe00bc138805f019a03e40d987cf02e60e7404c87a30cca18cc15f833b036a0a1c0c7822b106a1c34423829b0d4614ec344821484570a7405b40c784fe010200ac60d03ce08b40a881c30ad21f3c02f81bf0bca005403986410c9a09840d485bb07c2097400486dd055e031c13f808905d60adc087c39d07fd031e15780090ebe1d64115829d083e04fc04480c7021e0ae2130c30904bb0ebc3d741518c1a097402f87b30012054212ec60d0bc6017a127c483069d023e161808e848b16f41a084a7064505061a081f4826709a42cb86590dce1e341264085810a021c09981ed12a1041625d80f901321b5c32d8633049601d40ae8104827f0a7414882dd05d501360fd80250fc604fc0a0828d0099090e14e806901c1017e00583a4809b017c02641db84f2076a117c11b0f79087e1538398842f0c9c27840238c06008a048c279012100ae0df817300560a0201fc27905620c0a00fc47d007e0ce400f41bf837e1cda109c2a305d5084628681e989ca060a0efc34d05a5076e15182f08353168c45d413d821604f20c5c3d107c5060e154827f05d5053e1c082f30fe61af200fc29d054e01a400f80b680330d4c00c41318f7a0d1c2ce8916825f1ebc3d4846b0f01038e14e82dd0522038c22d412783b60b42073c79d075e1eca070c0b705d60b4416181de816f0a9c175409b85a2154406880b681331f04353826e812b03f42fb409184fe0c42047c29d05d501b60d482f502a600f4034c2ad0556016a032c27f05520bc200fc29d0a9a0a54148824f08a1000600f8001054e0a743e782eb055a042c155805b00da0aa415180090f3615a400e85bd099207d200fc001054e0a743e782eb055a042c155805b00da0aa415180890276052c00f847f00d20ffc047856906e607d411c806506b9023e03686850722049a036c4d706c6146a034c001053a1f3c15382eb058a0b04156810b0556016c01f820f01120aa40048321058e))) (q (q (ReplayFast.packedGroup 6 0x740b88317000a007c008830f07c20cfa010c0050042007c02f80110f66052c2ed800e804300142eb805e803f218c306401b87860b42008c01100161e6c008816c802b0d1c1264011800a176c069801103a21e6c1d485d7000900460698027037e03f42af802f03d6071c00288630c1a1ebc3cd800f0276000413d840f0ebe16640f1801508c605bc3fc81f1073a1e8c1f682fb003608241b7801f096e1ef40ad81150c12004200fc1e3000a166413981bf01fa1c5435186ad0cae03ac31c80a90bd606d40ac872d052616c200ac027000a218c306800f04f61d7c3cd81d1000a047c14788630c1a1ebc0f18599037e0004207813b04e603f42af802f03d6071c1d681f108c2005426184b7024a196c31d839d0f460bec07987f4802b00142cc81bf081e01ec49286a30d4e195c126812501560b9c0a8400f84b61eba006c2210f350016007802900be00e400a802900be177c0458005001a1ebc0de8021054e010c4b6801e80870aa404d8182804300343d7813900be00844b682a9007b02140bb8059030601dc17140218f5e00840068005037a00a413b805f07b206fc07d81390ab617dc00f84af02ee060c28c851b052a0a4424d835f0db900e6014805f002a08940078029001a017c11f82310bbe007e3ac8139000a00343d781bd003e1d7c13c82a303320594115803180aa04d40b182bb0355007e3d78021001a00140df802904ee1f843e086eb0c8e065c32086570c9a017c1ec81e10eea03ec017855b057a165c32285af096a12fc02681110232044c14e801f054e031414380b705c6153414b845a8043001400681bf02e6118c00f400f8052017c007801580ae1cf2007c00d0052001402f81bf001e017c2ef8028801f010c069828101ae071c0f5811f00421e6c0de80dd039e1d7c00780d100c6033c16282bb05c6005422e847f092607c401884af0a360d24190810e8063103c2cb827707b2156c2d786eb0d4e109c07480f503ee0f642cb82770ab616bc37286af0c9a078401780310bde044430985110101005628c851d067205fc01c8348801f073c3af859703c203740de879b03d6071c13b802f07b2156c168828700d2017401e801508ba11fc249840f03e2003c03084b5097e01cc35187c7073a01f43d182fb0c3e083408d80c880e7103c2cb855b0cae1abc41e824d0496027c04e815f0d020dc408e851080c3165c13b802f0ab616bc04186e50dd6195c353824d04961094213809d05ce24440af400f837a03741688069007a005423f82ab055a0a1c2cb82770ab6018425a84bf00e6188c07486990062003c09b407383c2190432686570fc6093408d834680c3078401781330c9e081c3e34015802a05540bf821e808703e438e823d0e7900c611d81c9029a00f40348096805300a401887b3075e1cfa018c005001a1f3c05a8005001a052c3e783af06c100a63ce80290e6100ae1e482d480530034002804302961f3c40981bf005203ec015829d0ece1c2c3cd82210eae085c2b080bf076e11b411481e1095e0c9c0a0875f0ef601cc1de82670c8e0c4c3e982e707ce03bc3de402b805204e43cd83b700c100a6002800d02961f3c07c80290e9a049c4a582170ac201840c585bf0792022417882c3055a018c0ef402981420d440688068803f0a9c0de801e804f1ecc00487b0804709e4109400580be008c00280e700be0ebc02b879c800b0014015802704520902013c02b04e600140df80fd0abe00bc01481d1097606dc23680990dae18cc0ba8157015a1d7c03981e302b6056432086470e92065c31f8027011a2592015c0230ac21f3c0068009000a04e4014829d00be06fc11f83af076e0e8c1a780cd005609ec3af808f04521d5c154818300ca113c043821b07fe00c41e880fe811f078c13980fd0abe00bc0c086410c8e1a2431a87d30f321d9c38584b9097606dc04681bb0c5a06d40778175031a066c29b82150209008e39e800500461ecc047896d044a017c014800d025a0a9c06e80910509023e02f83d9037e1304139855f00520a74006809502e611b43d782a7003e042c15680b70b2609e42d787df00e5008e39e8029001a00043e7800502720a7402f8023044a25b41548065027e023c03180e100a21e6c2b4898f0b760f440874023800a06fc014800d00021ebc23681b709761f3c38b877504e603f414e805f01321b3431981b502ea055c056875f00e6078c0ad8159020a02343238287032e0bac31f888509ca0484286862506b2008a056c029001a00043e7829d054609ec10982590a8a0912046c4bb0abe03f413988970c8e065c31f811708da06dc40881e1013218cc0da8105051a17e203bc551052a21bc1ff4005800a1d3400cc0770e3900160028029001a0064046891d0dc10236002873d003300a4006805f00321b8402b808c803306fc014829d001a017c3d9811f00321d7c13c82a3016e177c140401983c20f6426087170eea09cc07e855f0b2e16bc37286ef0dda195c2fd86390152056c0ae85eb0ff61e0400c8131068e1b64065804501590016014800d000a02bc2b086e10e3902be39e80058052003400087cf053a03e4002875f0546041c13d843704260b341e18318800b003407c802900020a0414e80af000606cc0028758815f1d3403bc3af0e9500160fd8273037e12ec014800d00021f3c07e829d00be) (ReplayFast.packedGroup 6 0xc60008509001a1d7c051801d0f02119401782fb007e047c0f183590eea1c5c01880390ca61adc32f86d10c9200ec29285270886139417183e9080a1e2c065868f006e23c201dc001005e00fc0f187750e2e07e407885eb0bce01e401d80cb080a0fa41f582e30f7a139425e850c8077000436c802d040500e6000879b0a1200343af80a3003a1e0423282fb007e03e408f874d009e0d643ba87170cee19fc474898711220b9405a832d006e032c20283e905e20b8c1b6854900fa1b7403b80910592052405c4037800200d430086d9005a16c410181b102b213a408e86190ca100c600082fb0eea1c5c1ea83d7080617c433580c50cde19e4344864b0f16149c0f280f10f7900b603f80b280571f3439e40218402000a00bc001051613a4462400d809e008413d82a309021f24015807c8007003c00687af002e09fc0018040802f0004007800d00421ebc01384810ebe078c03d80a304e600bc00e8781009e1d6439e802d0e9a20ac4b68119002e148c29285270f36263c15780d302ae00c41438975114500c600082e305d60fa414487a305f61ff43c540178002078c139802f0eea1c5c44b864101d600c2006c001001e007415e87170eea1ecc3c087af0aba1cf40018759007607843a6882b04ee25b408c800d01ee25e420588590c8200cc0d7864d01b6218405882990b62185c2f5400d8002003c3d7873d000600ec3a6801d0f0220ac3ac811912da078401787750e2e0af400686410c8e19340cb8861050e005c3af8645009a03b4018c5e70c2200da00bc001037a09e40cc81650061003600087af037a00e400787b30aba1cf4001803b0e9a00743c0882b04ee25b43ac81e1005e1dd438b898303f203a4076887b002e18443af800d006f000432686a90079003600085970d7e1a5c1ec81e10cde1a6c37285af001a00dc01986d91146193c32c824b049a064404e80a7118a0bec18382e9080900de00085f30cda046408187bd006e15cc250830b04ca0bec09186b8807b000408c864d0d121abc040842f05f60fa41828448800700041548231000600f200bc2a30332005c02a403b8002007411d802903ae00ec12482bb00c500ee000801d047600a40eb82d104920abc036402d847600b2007c79b0002061402481fb003a1cf4001839d0e2e1dd43c0811f0f4620ac2ed82fb07da1ebc007807b04f6052c4c7875f01ee078c0ce804b09ca116433080130cde21fc01d81e30e5a179c14986068077000408a84170075004e00086890d5e1e2c29b801280970004027819f00f6009c001801d01a6127c043810b0a360d24029838302d2037c04440498bb600040c2873d0092007438b87750f021d643a6800f03c225b413d814b0ebe03dc14788050c9e194432c819710ba00cc39640498476176c016c001003a0a04014802700f6075c28f83370469006e067801a80570f3435a8001065200aa00ec02d0ff21cf2003c0c10346095a000c0010e62001c3cd8001810a0ebc04283a90022000404a80b7011e007404b82fd00e201f404687af013201cc3db4001810a0ea4047804f0022033404c800100fa012c02482fd00c2263c2dd4049811e033406b87af0132000403e804f002202842c487b7011e004424080488097023c03e829d016e013c00880a101560384054809f017e030c04181f305ba016c256400181320a74066808f009e02140088375073a0bf4000804b124e017c04740018132023c04280cd073a035c3d780010f6d0266066808f01ae176c3d74073811e01c404a80b7009e0214118839d00ca0ffc05d8051048501c62c5804f00220dd41ed88ff017e07bc068832480c3028403080e280bf017c1b6404b8142012a02dc0a10156026c0b5404b88ae01c40724001811e0a7400080b7009e021400880a1075a02ac039810705fa026422b804b08a20dac0d381d505ba01a402d81f505ae0bc2024c29d016e023c0278011014216ec49385bd07c207d416e813f009212b205bc08f019202dc04280d901ae0ea43db87ae81b3028c0474097873a0212047c08f01b21ecc0968085075a0a7404280a1054e025c228839d05f903960508457116a1142066c3ad0109025604283ad0199023e1d48084811b023c084808c810b1cf406e80e7009e1cf42be80950022028405680e512de0cf44278457010a01c2073c73d01ce0e9a072c09500221ca2070c0a1015601cc008837505c201f404d401d803a02dc1b6807c805300a414040dd840a220206cc7b30e7a175c1d44005829e001206bc20f000903560c48004801b00340e040d384160012068c5570009033606c800481930b7c00240a381460012062c00d0505001e00380048187040400240bf81ca001205bc3d3000902d60068146809f013c00240af89120012056c2b5000902ae23c80048153197400240a18832001204fc4cb0009026e425800481330764002409788e6001204ac475000902460c38004811f21cc002408d81860012044c67b000902161bf800481070bbc002407d90aa001203dc365000901de34f800480e721440024061899a001202fc433000900de006803680b310f400240438836001201cc29f000900a62458004804f134400240218ace001200ec2ed000900462b58004801b108c002c011000a017c2ed800c8023001400f8011004215941d7801d000a097c02f401d8296)) (q (ReplayFast.packedGroup 5 0x141ee825302ce0bac171828907fe01440ee810c800b000400480070f66007c3d7807b131e009c0278043055e12b405780d504c600441e2817d02f601640a1827f0009002600080dc800f178c00087628007079c39280018006002c001800d1296004c00382330552005400b80010aa2013c15081a112a20a1403540018002003400382a9000608cc4a580ad002a002400b801b001e01940c183ff0652140c22081a705a2024c10c40178006006400ac00d000e004c063873e801f000c00380130746003c027873e801f0004001800d055208cc4a580ad00ca060c10e83930055001e000800300120074007801502c2001c1d7808b002e00843ab80010452046442686270c521934318802500ea12e417d80a48043000c0038019875e004c051879c802f000c0338007802a003c00980030012007439d873f01461c9c37f872b0e661c841ac801711ae09ec0034015800600344a580ad0031004e02b8002801f000c1d1800f0e61001e0008003001a252c00482a30046001c0ed400f8736000a006c003001a0ed42ed808a801b0bdc001800910c9000e1d28001003a003c00185090e2e1dd43c0846506b21cf4010804f014600343af8015027206dc1ef87a30f36005c3ac82a9046201940c1801b07d20ffc27281a9002612bc01e401780020bec07b81e308ca08a408c830d002e213447280330c4e03ac095402b843207b411b40158042003c0018509001a028c4c9873d00560004284800d0ebe028c00e878108ca00bc17d803f023e0d643ba8717006200ec016805d019601a400a840500721a6a00ac0010372119401782fb007e078c1ac83e907d60b8c27280350d6e197c368844308921434298841703fa12f400a4035800201140dc835908ca19dc4c381f7016a12f40bc86cb0a1900b6000802f08ca0d6417d802d0082012435b86d10c6e011c25e804b006900c6000879b0a1200343af80a3003a1e04232802f05f600fc08f81e306b21dd438b804d00621a6c350869d0d1218e4339889111d2261c1728037016a06e4022832d097a05e4074808906da1b72026c001005e0bec01681e3050e01a402e80410ca6080a016c28d005900d6000802f0c0a16c42fe803511d219bc026850b017a05e2026c00105f6119439a8802809700040d884e90a190126000802f08ca0bec01f800105f60d6423280490cde23a406285ff006901260008689014a047408d81ff04d50106000846505f600fc1ac86770cfe23a44c38891006a02d42fe8601097a1b64016860503620564274811d032a00f6364850c8077000417d83d507ae100c2f8866b018a19bc01cc6890d5e0e241c785370349) (ReplayFast.packedGroup 1 0x180010385000e00183a90002001400487b6800b000400480070f66013c00f80110f5e098c03d802701aa263c1f08043055e02bc256806f0052)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h60 h64 h108
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z1359,Z2435,Z3353⟩,⟨(R (R Z515 u9 9) u12 12),(R (R Z1547 u78 78) u90 90),Z2681,Z3670⟩,⟨Z894,Z1817,Z2850,(R Z3896 u12 12)⟩,⟨Z1123,Z2148,(R u121 Z3029 121),(R Z4111 u60 60)⟩⟩,⟨⟨(R Z87 u74 74),Z1392,(R u121 Z2529 121),Z3500⟩,⟨(R (R Z646 u69 69) u78 78),Z1582,(R u37 Z2703 37),Z3764⟩,⟨Z943,(R u101 Z1891 101),(R u57 Z2914 57),(R Z3943 u12 12)⟩,⟨(R u71 Z1169 71),(R u108 Z2258 108),(R u121 Z3136 121),Z4141⟩⟩,⟨⟨Z187,Z1440,Z2594,Z3563⟩,⟨(R u71 Z746 71),Z1633,Z2771,Z3820⟩,⟨Z994,(R u101 Z1939 101),(R u121 Z2931 121),(R Z3959 u12 12)⟩,⟨Z1212,(R u37 Z2285 37),(R Z3208 u128 128),Z1212⟩⟩,⟨⟨(R u71 Z362 71),Z1500,Z2650,Z3596⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1703 65) 101),Z2802,Z3866⟩,⟨(R Z1046 u5 5),Z2052,(R u121 Z2973 121),(R Z4070 u42 42)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2372,(R u64 Z3279 64),(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1365,(R u108 Z2472 108),Z3385⟩,⟨Z538,Z1554,Z2685,Z3716⟩,⟨(R Z911 u90 90),(R Z1839 u44 44),Z2859,Z3920⟩,⟨(R u7 Z1137 7),(R Z2191 u44 44),(R u121 Z3039 121),Z4125⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u26 Z1396 26),Z2564,Z3509⟩,⟨(R u14 (R u10 Z657 10) 14),Z1586,(R u101 Z2740 101),Z3780⟩,⟨Z950,(R u101 Z1901 101),(R u57 Z2919 57),(R Z3947 u12 12)⟩,⟨(R u71 Z1175 71),(R u108 Z2262 108),(R u121 Z3143 121),(R Z4155 u60 60)⟩⟩,⟨⟨Z285,Z1468,Z2619,Z3569⟩,⟨(R u14 Z762 14),Z1643,Z2781,Z3826⟩,⟨Z1009,(R u101 (R u71 Z1988 71) 101),(R u121 Z2936 121),Z3989⟩,⟨Z1219,(R u101 Z2304 101),Z3251,Z1219⟩⟩,⟨⟨(R u71 Z367 71),(R u26 Z1507 26),Z2657,Z3633⟩,⟨Z864,(R (R Z1737 u2 2) u42 42),Z2813,Z3875⟩,⟨(R Z1070 u69 69),Z2057,(R u121 Z2978 121),(R Z4086 u42 42)⟩,⟨(R u57 Z1253 57),Z2382,Z3320,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1372,(R u57 Z2493 57),Z3424⟩,⟨Z577,Z1568,Z2691,Z3722⟩,⟨Z917,(R u108 Z1846 108),Z2888,Z3928⟩,⟨(R u7 Z1145 7),(R u108 Z2201 108),(R Z3100 u128 128),(R Z4132 u42 42)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1426,Z2568,Z3528⟩,⟨(R u7 Z722 7),Z1594,Z2754,Z3786⟩,⟨Z964,(R u37 Z1911 37),(R u57 Z2923 57),(R (R Z3951 u12 12) u42 42)⟩,⟨Z1186,(R u108 Z2266 108),Z3192,Z4163⟩⟩,⟨⟨(R u71 Z320 71),Z1472,Z2641,Z3577⟩,⟨Z801,(R Z1657 u128 128),Z2790,Z3831⟩,⟨Z1020,Z2011,(R u121 Z2941 121),(R Z4008 u42 42)⟩,⟨Z1223,(R u101 Z2317 101),(R Z3261 u128 128),Z1223⟩⟩,⟨⟨Z386,(R u14 Z1514 14),Z2666,Z3653⟩,⟨(R u26 Z869 26),Z1756,Z2830,Z3880⟩,⟨Z1076,(R (R Z2086 u9 9) u42 42),(R u57 Z3011 57),Z4095⟩,⟨(R u121 Z1279 121),Z2395,Z3325,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1388,(R u121 Z2516 121),Z3477⟩,⟨(R Z593 u74 74),Z1577,Z2696,Z3756⟩,⟨Z926,Z1867,(R Z2907 u128 128),(R Z3934 u60 60)⟩,⟨(R u71 Z1161 71),(R u108 Z2250 108),(R u57 Z3118 57),(R Z4136 u42 42)⟩⟩,⟨⟨Z179,Z1430,Z2590,Z3534⟩,⟨(R u71 Z739 71),Z1600,Z2764,Z3792⟩,⟨Z970,(R u101 Z1934 101),(R u57 Z2927 57),(R Z3955 u12 12)⟩,⟨Z1198,(R u108 Z2270 108),Z3204,Z1198⟩⟩,⟨⟨(R u71 Z330 71),Z1495,Z2645,Z3591⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),Z2794,Z3837⟩,⟨Z1025,Z2028,(R u121 Z2945 121),(R Z4047 u60 60)⟩,⟨Z1227,(R u14 Z2345 14),(R u64 Z3268 64),Z1227⟩⟩,⟨⟨(R u65 Z430 65),Z1528,Z2677,Z3660⟩,⟨Z877,Z1761,Z2837,Z3884⟩,⟨Z1102,(R u121 Z2102 121),(R u57 Z3015 57),Z4102⟩,⟨(R u26 Z1310 26),Z2420,Z3335,(R u26 Z1310 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1362,(R u64 Z2438 64),Z3357⟩,⟨Z522,(R (R Z1549 u78 78) u90 90),Z2682,Z3674⟩,⟨Z902,Z1818,Z2855,Z3900⟩,⟨Z1124,(R u108 Z2154 108),(R u121 Z3036 121),(R Z4114 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1393,Z2541,Z3501⟩,⟨(R (R Z647 u69 69) u78 78),Z1583,(R u37 Z2716 37),Z3775⟩,⟨Z945,(R u101 Z1892 101),(R u57 Z2915 57),(R Z3944 u12 12)⟩,⟨(R u71 Z1171 71),(R u108 Z2259 108),(R u121 Z3137 121),(R Z4144 u60 60)⟩⟩,⟨⟨Z189,(R Z1443 u90 90),Z2615,Z3564⟩,⟨(R u71 Z748 71),Z1634,Z2772,Z3823⟩,⟨Z996,(R u37 (R u7 Z1962 7) 37),(R u121 Z2932 121),Z3984⟩,⟨Z1213,(R u37 Z2290 37),(R Z3210 u128 128),Z1213⟩⟩,⟨⟨(R u71 Z363 71),(R u26 Z1501 26),Z2651,Z3610⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),Z2804,Z3868⟩,⟨Z1051,Z2053,(R u121 Z2974 121),(R Z4076 u60 60)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2377 u78 78),(R u64 Z3280 64),(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1366,(R u108 Z2479 108),Z3386⟩,⟨Z540,Z1564,Z2686,Z3718⟩,⟨(R Z912 u90 90),(R Z1842 u44 44),(R u64 Z2868 64),(R Z3921 u42 42)⟩,⟨(R u7 Z1139 7),(R Z2193 u44 44),(R u121 Z3040 121),(R Z4126 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1399,Z2565,Z3512⟩,⟨(R u14 (R u10 Z659 10) 14),Z1588,(R u101 Z2742 101),Z3782⟩,⟨Z952,(R u101 (R Z1904 u69 69) 101),(R u57 Z2920 57),(R Z3948 u12 12)⟩,⟨Z1177,(R u108 Z2263 108),(R u121 Z3144 121),Z4156⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1469,Z2620,Z3570⟩,⟨(R u14 Z773 14),(R Z1654 u128 128),Z2783,Z3827⟩,⟨Z1012,(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121),(R Z3990 u42 42)⟩,⟨Z1220,(R u101 Z2310 101),(R Z3258 u128 128),Z1220⟩⟩,⟨⟨(R u71 Z368 71),(R u14 Z1508 14),Z2659,Z3635⟩,⟨Z865,Z1750,Z2817,Z3876⟩,⟨(R Z1072 u69 69),Z2058,(R u121 Z2980 121),Z4091⟩,⟨(R u121 Z1274 121),Z2383,Z3321,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1375,(R u57 Z2497 57),Z3427⟩,⟨(R u108 Z579 108),Z1569,Z2692,Z3724⟩,⟨Z919,(R u108 Z1849 108),Z2889,Z3931⟩,⟨(R u7 Z1149 7),(R u108 Z2203 108),Z3105,(R Z4133 u42 42)⟩⟩,⟨⟨Z160,Z1427,Z2579,Z3530⟩,⟨Z728,Z1595,Z2757,Z3787⟩,⟨Z966,Z1931,(R u57 Z2924 57),(R Z3952 u12 12)⟩,⟨Z1193,(R u108 Z2267 108),Z3193,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 Z321 71),Z1475,Z2642,Z3578⟩,⟨Z802,(R Z1658 u128 128),Z2791,Z3832⟩,⟨Z1021,Z2022,(R u121 Z2942 121),(R Z4014 u60 60)⟩,⟨Z1224,Z2325,(R Z3262 u128 128),Z1224⟩⟩,⟨⟨(R u65 Z424 65),(R u26 (R u14 Z1517 14) 26),Z2674,Z3654⟩,⟨Z871,Z1758,Z2833,Z3881⟩,⟨Z1077,(R u121 Z2093 121),(R u57 Z3012 57),Z4096⟩,⟨(R u121 Z1280 121),Z2408,Z3327,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1389,(R u121 Z2519 121),Z3479⟩,⟨Z599,Z1579,Z2697,Z3758⟩,⟨Z932,(R u37 Z1875 37),(R Z2909 u128 128),Z3938⟩,⟨(R u71 Z1163 71),(R u108 Z2252 108),(R u57 Z3123 57),(R (R Z4137 u42 42) u60 60)⟩⟩,⟨⟨Z181,Z1437,Z2591,Z3536⟩,⟨(R u71 Z740 71),Z1605,Z2766,Z3805⟩,⟨Z973,(R u101 Z1936 101),(R u57 Z2928 57),(R Z3956 u12 12)⟩,⟨Z1206,(R u108 Z2274 108),(R Z3205 u128 128),Z1206⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1496,Z2646,Z3593⟩,⟨Z833,(R u37 (R u1 Z1678 1) 37),Z2796,Z3840⟩,⟨Z1028,Z2029,(R u57 Z2951 57),Z4048⟩,⟨Z1228,Z2361,(R u64 Z3272 64),Z1228⟩⟩,⟨⟨(R Z436 u74 74),Z1530,Z2678,Z3663⟩,⟨(R u26 Z879 26),Z1773,Z2841,Z3885⟩,⟨Z1104,Z2112,(R u121 Z3026 121),(R Z4105 u42 42)⟩,⟨Z1341,Z2424,Z3339,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1363,(R Z2457 u44 44),Z3382⟩,⟨Z525,(R (R Z1551 u78 78) u90 90),Z2683,Z3675⟩,⟨Z903,Z1822,Z2856,Z3905⟩,⟨Z1125,(R Z2168 u74 74),(R u121 Z3037 121),(R Z4115 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1394,Z2562,Z3505⟩,⟨(R (R Z649 u69 69) u78 78),Z1584,Z2722,Z3776⟩,⟨Z947,(R u101 Z1898 101),(R u57 Z2916 57),(R Z3945 u12 12)⟩,⟨(R u71 Z1172 71),(R u108 Z2260 108),(R u121 Z3138 121),(R Z4150 u60 60)⟩⟩,⟨⟨(R u14 Z261 14),(R Z1444 u90 90),Z2616,Z3566⟩,⟨(R u71 Z749 71),Z1635,Z2776,Z3824⟩,⟨Z999,(R u37 (R u7 Z1973 7) 37),(R u121 Z2934 121),Z3986⟩,⟨Z1215,(R u37 Z2294 37),Z3211,Z1215⟩⟩,⟨⟨(R u71 Z364 71),(R u26 Z1505 26),Z2653,Z3616⟩,⟨(R u65 Z851 65),Z1712,Z2806,Z3873⟩,⟨Z1054,Z2054,(R u121 Z2975 121),Z4079⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z2378 u78 78),(R u64 Z3284 64),(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1367,Z2488,Z3388⟩,⟨Z541,Z1565,Z2688,Z3719⟩,⟨(R Z915 u90 90),(R Z1843 u44 44),Z2882,(R Z3922 u42 42)⟩,⟨(R u7 Z1141 7),(R Z2194 u44 44),(R u121 Z3041 121),(R Z4127 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u26 Z1405 26),Z2566,Z3515⟩,⟨(R u14 Z676 14),Z1589,Z2748,Z3783⟩,⟨Z958,Z1905,(R u57 Z2921 57),(R Z3949 u12 12)⟩,⟨Z1182,(R u108 Z2264 108),Z3158,(R Z4159 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1470,Z2624,Z3572⟩,⟨(R u14 Z774 14),(R Z1655 u128 128),Z2784,Z3828⟩,⟨Z1017,(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121),(R Z3996 u60 60)⟩,⟨Z1221,(R u101 Z2311 101),(R Z3259 u128 128),Z1221⟩⟩,⟨⟨(R u71 Z369 71),(R u26 Z1511 26),Z2660,Z3641⟩,⟨(R u26 Z866 26),Z1752,Z2824,Z3877⟩,⟨(R Z1073 u69 69),Z2059,Z2999,Z4092⟩,⟨(R u121 Z1276 121),Z2388,Z3322,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1379,(R u57 Z2499 57),Z3458⟩,⟨(R u108 Z581 108),Z1571,Z2693,Z3737⟩,⟨Z921,(R u108 Z1852 108),Z2892,Z3932⟩,⟨Z1151,(R u108 Z2205 108),(R u57 Z3111 57),(R Z4134 u42 42)⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),Z1428,Z2588,Z3531⟩,⟨(R u71 Z733 71),Z1597,Z2758,Z3789⟩,⟨Z967,(R u101 Z1932 101),(R u57 Z2925 57),(R Z3953 u12 12)⟩,⟨Z1194,(R u108 Z2268 108),Z3194,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 Z327 71),Z1476,Z2643,Z3579⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),Z2792,Z3833⟩,⟨Z1022,Z2025,(R u121 Z2943 121),Z4034⟩,⟨Z1225,(R u14 Z2333 14),(R u64 Z3266 64),Z1225⟩⟩,⟨⟨(R u65 Z427 65),(R u26 Z1518 26),Z2675,Z3656⟩,⟨(R u26 Z873 26),Z1759,Z2834,Z3882⟩,⟨Z1098,(R u121 Z2096 121),(R u57 Z3013 57),(R Z4097 u60 60)⟩,⟨(R Z1282 u90 90),Z2411,Z3328,(R Z1282 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1390,(R u121 Z2523 121),Z3483⟩,⟨(R u14 Z602 14),Z1580,Z2698,Z3760⟩,⟨Z935,(R u37 Z1885 37),(R Z2910 u128 128),(R Z3940 u12 12)⟩,⟨(R u71 Z1165 71),(R u108 Z2253 108),(R u57 Z3124 57),(R Z4138 u42 42)⟩⟩,⟨⟨Z184,Z1438,Z2592,Z3540⟩,⟨(R u71 Z742 71),Z1606,Z2769,Z3809⟩,⟨Z978,(R u101 Z1937 101),(R u57 Z2929 57),(R (R Z3957 u12 12) u60 60)⟩,⟨Z1209,Z2276,(R Z3206 u128 128),Z1209⟩⟩,⟨⟨Z334,Z1497,Z2647,Z3594⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),Z2797,Z3854⟩,⟨Z1032,Z2031,(R u57 (R u26 Z2953 26) 57),(R Z4056 u42 42)⟩,⟨Z1229,Z2367,(R u64 Z3274 64),Z1229⟩⟩,⟨⟨Z493,Z1535,Z2679,Z3665⟩,⟨(R u26 Z882 26),Z1813,Z2843,Z3886⟩,⟨Z1107,(R u108 Z2144 108),(R u121 Z3027 121),Z4108⟩,⟨Z1346,Z2427,Z3351,Z1346⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1364,(R u108 Z2466 108),Z3384⟩,⟨Z529,Z1553,Z2684,Z3701⟩,⟨Z906,Z1825,Z2858,Z3914⟩,⟨Z1128,Z2170,(R u121 Z3038 121),Z4121⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u26 Z1395 26),Z2563,Z3508⟩,⟨(R u14 (R u10 Z653 10) 14),Z1585,(R u101 Z2729 101),Z3778⟩,⟨Z948,(R u101 Z1899 101),(R u57 Z2917 57),(R Z3946 u12 12)⟩,⟨(R u71 Z1174 71),(R u108 Z2261 108),(R u121 Z3142 121),Z4154⟩⟩,⟨⟨(R u14 Z267 14),Z1447,Z2618,Z3568⟩,⟨(R u71 Z751 71),Z1637,Z2780,Z3825⟩,⟨Z1002,(R u37 (R u7 Z1974 7) 37),(R u121 Z2935 121),Z3987⟩,⟨Z1217,Z2299,Z3237,Z1217⟩⟩,⟨⟨(R u71 Z366 71),(R u26 (R u14 Z1506 14) 26),Z2654,Z3620⟩,⟨(R u65 Z854 65),Z1724,Z2807,Z3874⟩,⟨Z1064,Z2056,(R u121 Z2977 121),(R Z4085 u42 42)⟩,⟨(R u57 Z1248 57),(R Z2381 u78 78),Z3319,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1369,(R u57 Z2490 57),Z3390⟩,⟨Z545,Z1566,Z2690,Z3721⟩,⟨(R Z916 u90 90),(R Z1844 u44 44),Z2886,Z3927⟩,⟨(R u7 Z1143 7),(R Z2195 u44 44),(R u108 Z3086 108),Z4131⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1425,Z2567,Z3524⟩,⟨Z705,Z1592,Z2753,Z3784⟩,⟨Z961,(R u37 Z1908 37),(R u57 Z2922 57),(R Z3950 u12 12)⟩,⟨Z1183,(R u108 Z2265 108),Z3183,(R Z4162 u60 60)⟩⟩,⟨⟨(R u71 Z319 71),Z1471,Z2627,Z3574⟩,⟨Z790,(R Z1656 u128 128),Z2788,Z3830⟩,⟨Z1018,(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121),Z3997⟩,⟨Z1222,(R u101 Z2313 101),(R Z3260 u128 128),Z1222⟩⟩,⟨⟨(R u71 Z370 71),(R u26 (R u14 Z1512 14) 26),Z2663,Z3652⟩,⟨Z868,Z1755,Z2829,Z3879⟩,⟨(R Z1075 u69 69),(R u57 Z2076 57),(R u57 Z3010 57),Z4093⟩,⟨(R u121 Z1277 121),Z2389,Z3323,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1384,(R u57 Z2503 57),Z3463⟩,⟨(R u108 Z590 108),Z1572,Z2694,Z3753⟩,⟨Z922,(R u108 Z1853 108),(R Z2906 u128 128),(R Z3933 u60 60)⟩,⟨(R u71 Z1158 71),Z2222,(R u57 Z3112 57),(R Z4135 u42 42)⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),Z1429,Z2589,Z3533⟩,⟨(R u71 Z736 71),Z1598,Z2760,Z3791⟩,⟨Z969,(R u101 Z1933 101),(R u57 Z2926 57),(R Z3954 u12 12)⟩,⟨Z1195,(R u108 Z2269 108),Z3202,Z4167⟩⟩,⟨⟨(R u71 Z328 71),Z1494,Z2644,Z3589⟩,⟨(R Z806 u78 78),(R u37 (R u1 Z1672 1) 37),Z2793,Z3835⟩,⟨Z1023,Z2026,(R u121 Z2944 121),(R Z4041 u42 42)⟩,⟨Z1226,(R u14 Z2344 14),(R u64 Z3267 64),Z1226⟩⟩,⟨⟨(R u65 Z428 65),(R u26 (R u14 Z1519 14) 26),Z2676,Z3658⟩,⟨(R u26 Z875 26),Z1760,Z2836,Z3883⟩,⟨Z1101,(R u121 Z2100 121),(R u57 Z3014 57),(R Z4098 u60 60)⟩,⟨(R u26 (R u10 Z1302 10) 26),Z2418,Z3333,(R u26 (R u10 Z1302 10) 26)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1391,(R u121 Z2525 121),Z3486⟩,⟨(R u14 Z609 14),Z1581,Z2699,Z3763⟩,⟨Z938,(R u37 (R Z1888 u5 5) 37),(R Z2911 u128 128),(R Z3941 u12 12)⟩,⟨(R u71 Z1167 71),(R u108 Z2255 108),(R u121 Z3132 121),(R Z4139 u42 42)⟩⟩,⟨⟨Z186,Z1439,Z2593,Z3550⟩,⟨(R u71 Z745 71),Z1627,Z2770,Z3813⟩,⟨Z992,(R u101 Z1938 101),(R u121 Z2930 121),(R Z3958 u12 12)⟩,⟨Z1210,(R u37 Z2281 37),(R Z3207 u128 128),Z1210⟩⟩,⟨⟨(R u7 Z340 7),Z1499,Z2648,Z3595⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),Z2799,Z3861⟩,⟨Z1038,Z2049,(R u57 (R u26 Z2955 26) 57),(R Z4062 u60 60)⟩,⟨Z1231,Z2369,(R u64 Z3278 64),Z1231⟩⟩,⟨⟨Z512,Z1541,Z2680,Z3668⟩,⟨Z891,Z1814,Z2847,(R Z3895 u12 12)⟩,⟨Z1120,(R u108 Z2145 108),(R u121 Z3028 121),Z4110⟩,⟨Z1349,Z2430,Z3352,Z1349⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
