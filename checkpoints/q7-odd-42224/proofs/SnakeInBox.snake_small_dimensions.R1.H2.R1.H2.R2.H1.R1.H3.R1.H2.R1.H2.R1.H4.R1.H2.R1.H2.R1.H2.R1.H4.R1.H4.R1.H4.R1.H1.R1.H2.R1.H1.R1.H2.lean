import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2447005 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 132503030849709) (lf 121510599237843) (lf 132507057660081)) (node (node (lf 117108257235091) (lf 123159530176596) (lf 117108257235091) (lf 117108257235091)) (lf 31339772813337) (lf 14967087323) (lf 17114783959)) (node (lf 103914386137229) (lf 139100906021045) (lf 1876069) (lf 3473717)) (node (lf 1035927981531660455) (lf 12101532535098593321028) (lf 132506789159081) (lf 3539325))) (node (node (node (lf 92918464454789) (lf 109963242962996) (lf 92918464454789) (lf 92918464454789)) (lf 3691421747) (lf 1540295949653041234) (lf 1007715)) (node (node (lf 7822230218758660702340) (lf 139653010145376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3825541145) (lf 139103053766813) (lf 8389615677)) (node (lf 53328528777241) (lf 12953542839) (lf 9003074085041039229124) (lf 3408201)) (node (lf 6789194545579406164104) (lf 8560262138234951729288) (lf 62129722662957) (lf 1867876))) (node (node (node (lf 112711552868493) (lf 126456051843126) (lf 112711552868493) (lf 112711552868493)) (lf 93091568025198314593337364) (lf 48934106603545) (lf 1728691)) (node (lf 1261038684137005076) (lf 11585104750433446281242) (lf 1826911) (lf 17114718431)) (node (lf 95119098552483) (lf 864793395251757214) (lf 8781695141208057757862) (lf 3277149)) (node (lf 1053944579064422562) (lf 14832738445) (lf 139104127590573) (lf 126454038577176))) (node (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 1396180759429439538) (lf 123709622509781) (lf 16443547861)) (node (lf 102815008792731) (lf 35738221977645) (lf 123710025179345) (lf 3482023)) (node (lf 8412526040113757855906) (lf 117111747322053) (lf 7047258185) (lf 3482023)) (node (lf 8707709976289488437388) (lf 1728595) (lf 140203907735727) (lf 131951865233436)))) (node (node (node (node (lf 9463472261) (lf 105564659515436) (lf 9463472261) (lf 9463472261)) (lf 106114751766697) (lf 121510599237781) (lf 1085498367919390896)) (node (node (lf 99516339658901) (lf 138552693194836) (lf 99516339658901) (lf 99516339658901)) (lf 4362543159) (lf 14967070875) (lf 16577650871)) (node (lf 846763051944411276) (lf 106115557138605) (lf 107598678076773038304280644) (lf 3408183)) (node (lf 1333122668064743460) (lf 114912455614661) (lf 1080992018976014504) (lf 1245208))) (node (node (node (lf 92919001391241) (lf 125356405981236) (lf 92919001391241) (lf 92919001391241)) (lf 12550840499) (lf 118211661586583) (lf 811059)) (node (node (lf 100615582834835) (lf 139653278580836) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 139103322218701) (lf 139104664527037)) (node (lf 12013838499) (lf 12953510063) (lf 9003074083391570215076) (lf 3260747)) (node (lf 8560118009301034123400) (lf 1794253) (lf 139104396091627) (lf 2080894))) (node (node (node (lf 918828892453707908) (lf 105565599039546) (lf 918828892453707908) (lf 918828892453707908)) (lf 103915996995749) (lf 5973401673) (lf 958565)) (node (lf 119307280507029) (lf 846779546229620890) (lf 123710025195679) (lf 1040481)) (node (lf 125906229436579) (lf 1144019870683611294) (lf 1908841) (lf 3391845)) (node (lf 59927477755949) (lf 132505178579145) (lf 8855504637150434525356) (lf 92369446043676))) (node (node (node (lf 12013723795) (lf 131954281152576) (lf 12013723795) (lf 12013723795)) (lf 12416639143) (lf 123709622509721) (lf 2023543)) (node (lf 120409073885339) (lf 68723839311917) (lf 123709958095056) (lf 3375385)) (node (lf 8412526040113757855876) (lf 117111478853765) (lf 7584161833) (lf 3408249)) (node (lf 11745452199) (lf 14698586323) (lf 1080995317913796782) (lf 98967321215016)))) (node (node (node (node (lf 10000375941) (lf 125355869110316) (lf 10000375941) (lf 10000375941)) (lf 132504104607917) (lf 8117540287063797563540) (lf 1007733)) (node (node (lf 117110136316053) (lf 126458199326806) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542185) (lf 53332555767837) (lf 974905)) (node (lf 990895282651824268) (lf 139101174472877) (lf 107598678076771388835266596) (lf 3522871)) (node (lf 128104447402149) (lf 128107668906183) (lf 15906726115) (lf 1474612))) (node (node (node (lf 756688309946753156) (lf 139650057355316) (lf 756688309946753156) (lf 756688309946753156)) (lf 12282388643) (lf 9076798002144061571222) (lf 2007267)) (node (node (lf 118209782161559) (lf 138554572243056) (lf 118209782161559) (lf 118209782161559)) (lf 106115288703129) (lf 139103053717661) (lf 139104597409980)) (node (lf 15235080355) (lf 17114341535) (lf 1612353544764842082) (lf 3473749)) (node (lf 102815948431523) (lf 6241755205) (lf 139104127639725) (lf 100065759117336))) (node (node (node (lf 11678236816) (lf 123157785346106) (lf 11678236816) (lf 11678236816)) (lf 9002857885867424759972) (lf 6510288981) (lf 8389566549)) (node (lf 119309428007061) (lf 35738222026781) (lf 140202699612375) (lf 1024065)) (node (lf 99517145063557) (lf 11806208974138999439392) (lf 57731273498665) (lf 3539301)) (node (lf 103915460010125) (lf 132506252353737) (lf 1957999) (lf 102265050841116))) (node (node (node (lf 7748434236364146507923) (lf 117661166649416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617327796375) (lf 119311307448473) (lf 974903)) (node (lf 981871590655615122) (lf 68723570810909) (lf 7181492323) (lf 3522841)) (node (lf 100617059377319) (lf 954875284611965060) (lf 128108608659657) (lf 3506553)) (node (lf 16040452263) (lf 14698569875) (lf 1974385) (lf 109962437656616)))) (node (node (node (node (lf 13221666949) (lf 139649520484396) (lf 13221666949) (lf 13221666949)) (lf 132503030800529) (lf 9003002018649834291348) (lf 1007735)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 3825639465) (lf 123709890978005) (lf 8523833403)) (node (lf 1302679) (lf 139100905906333) (lf 130307766132933) (lf 3408193)) (node (lf 128104984289445) (lf 128107668906121) (lf 15772442795) (lf 1638472))) (node (node (node (lf 900812294652559497) (lf 116560447045686) (lf 900812294652559497) (lf 900812294652559497)) (lf 6863008549520194945170) (lf 1777753) (lf 2023635)) (node (lf 963857191877664914) (lf 864792845495992472) (lf 9298167940976811344028) (lf 2089087)) (node (lf 29140078370853) (lf 17114292399) (lf 131407143297191) (lf 3408215)) (node (lf 129205167022243) (lf 14832738501) (lf 139104396091597) (lf 116558433779736))) (node (node (node (lf 14026940553) (lf 138550948364346) (lf 14026940553) (lf 14026940553)) (lf 9002857885867424645268) (lf 5973385241) (lf 7852433461)) (node (lf 7969822186296669536392) (lf 68723570860085) (lf 1144036915530088606) (lf 794689)) (node (lf 125906229502117) (lf 106115557171377) (lf 57731273269289) (lf 3506535)) (node (lf 6936768500368374268044) (lf 1080987069898653896) (lf 140203907735787) (lf 117658213859356))) (node (node (node (lf 46732801155093) (lf 131954818023496) (lf 46732801155093) (lf 46732801155093)) (lf 9076626847213796245654) (lf 1008925627905540248) (lf 7986798679)) (node (lf 86322065875085) (lf 106115557187741) (lf 15772475619) (lf 3522857)) (node (lf 127005875298467) (lf 14362935495) (lf 128108608430249) (lf 3391869)) (node (lf 62125695672361) (lf 102762089264516544363790356) (lf 132507192107185) (lf 125355600674856))))) (node (node (node (node (node (lf 1335429) (lf 98967589650476) (lf 1335429) (lf 1335429)) (lf 106114751783081) (lf 121510330785989) (lf 132506789224625)) (node (node (lf 99516339626131) (lf 125358553464916) (lf 99516339626131) (lf 99516339626131)) (lf 3825655861) (lf 14832853203) (lf 17114783927)) (node (lf 121506572181645) (lf 103916399599773) (lf 57731139264581) (lf 3506485)) (node (lf 1035927981531652258) (lf 1477237858288345156) (lf 1080992019110461640) (lf 3359103))) (node (node (node (lf 110510650499205) (lf 116560312827956) (lf 110510650499205) (lf 110510650499205)) (lf 3959857203) (lf 1540295950055702615) (lf 1007699)) (node (node (lf 7822230220957683957892) (lf 126459138850916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288719541) (lf 123709890928845) (lf 8389500989)) (node (lf 53330676293657) (lf 12953542831) (lf 9003074085041039229092) (lf 3457353)) (node (lf 8560118009301034123428) (lf 8560262142083443769480) (lf 68727060930605) (lf 1884262))) (node (node (node (lf 95118293049477) (lf 131953610063926) (lf 95118293049477) (lf 95118293049477)) (lf 93091568007182266614972436) (lf 53332287348809) (lf 1108019663920054450)) (node (lf 10330573028833030774804) (lf 12685107379) (lf 1576329145255452762) (lf 140204243271902)) (node (lf 99517145063587) (lf 1144019870952112302) (lf 9076843046387410583718) (lf 3211615)) (node (lf 1417261) (lf 15906480269) (lf 130307497500845) (lf 131951596797976))) (node (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (lf 1396180759429439538) (lf 119311441764553) (lf 16443547829)) (node (lf 120407194837147) (lf 35738221977629) (lf 123709890961617) (lf 3514795)) (node (lf 8412490009117514285188) (lf 125907840344261) (lf 7047258153) (lf 3359091)) (node (lf 11879702695) (lf 5839167571) (lf 140203773485287) (lf 138548935098396)))) (node (node (node (node (lf 10000343173) (lf 116559775957036) (lf 10000343173) (lf 10000343173)) (lf 97318390276241) (lf 119311307415701) (lf 1085498367650955440)) (node (node (lf 117108525703317) (lf 139652204838996) (lf 117108525703317) (lf 117108525703317)) (lf 31339772715033) (lf 14698569883) (lf 1144050110474928310)) (node (lf 990878240020267148) (lf 106115557138589) (lf 107598678076773038304280612) (lf 3424567)) (node (lf 1333122668064800809) (lf 119310502125765) (lf 7181459499) (lf 1277980))) (node (node (node (lf 110511187435657) (lf 126455917625396) (lf 110511187435657) (lf 110511187435657)) (lf 12148170915) (lf 122609976533143) (lf 679987)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719513) (lf 123709890863261) (lf 139104664395965)) (node (lf 15235063971) (lf 12953510047) (lf 9003074085041038983332) (lf 3375445)) (node (lf 8560118009301034107016) (lf 1925325) (lf 132507057873069) (lf 85772107743256))) (node (node (node (lf 1302673) (lf 109963645616186) (lf 1302673) (lf 1302673)) (lf 99517816152213) (lf 48934106505241) (lf 958549)) (node (lf 101715094462601) (lf 1548349) (lf 140202833862871) (lf 1040449)) (node (lf 99517413531813) (lf 1144016572148727966) (lf 62129454243941) (lf 3424613)) (node (lf 103915728511147) (lf 132506252353741) (lf 9298240007368015970476) (lf 94568469331996))) (node (node (node (lf 14161207443) (lf 138551351017536) (lf 14161207443) (lf 14161207443)) (lf 12416639127) (lf 119311441666201) (lf 1040503)) (node (lf 120407194820755) (lf 68723839311901) (lf 123709958062288) (lf 3408153)) (node (lf 96218610196643) (lf 125907571875973) (lf 62129453998121) (lf 3424633)) (node (lf 1433771) (lf 14295916691) (lf 1144046262788374702) (lf 100066832859176)))) (node (node (node (node (lf 11074117765) (lf 126455380754476) (lf 11074117765) (lf 11074117765)) (lf 132503030833297) (lf 9003002018649834406036) (lf 958563)) (node (node (lf 99516339626117) (lf 131955757547606) (lf 99516339626117) (lf 99516339626117)) (lf 35737953542169) (lf 68725987057693) (lf 860249)) (node (lf 10671579287) (lf 139101174472861) (lf 107598678076773038304034852) (lf 3359035)) (node (lf 101716705222823) (lf 128107132035269) (lf 15906726059) (lf 1490998))) (node (node (node (lf 900803498022609028) (lf 102266795671606) (lf 900803498022609028) (lf 900803498022609028)) (lf 12282388627) (lf 9076770979996205891734) (lf 2007251)) (node (node (lf 118209782145171) (lf 139654083887216) (lf 118209782145171) (lf 118209782145171)) (lf 101716973658265) (lf 139103053652125) (lf 139104597278908)) (node (lf 12013887651) (lf 12550856879) (lf 1612353545167503463) (lf 3490133)) (node (lf 129204227498147) (lf 14027432133) (lf 139104396091621) (lf 102264782405656))) (node (node (node (lf 11879456909) (lf 125356808634426) (lf 11879456909) (lf 11879456909)) (lf 9002857885867424759956) (lf 53332287332377) (lf 8389566517)) (node (lf 828746454143238280) (lf 68723839311931) (lf 140202699579551) (lf 8389533761)) (node (lf 125906229469349) (lf 12953559225) (lf 7584161895) (lf 3359079)) (node (lf 130304812884133) (lf 123709085524113) (lf 62129856929895) (lf 105563585773596))) (node (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (lf 12282290327) (lf 123709622395033) (lf 8523800679)) (node (lf 981886983952629915) (lf 68723570745373) (lf 15504023779) (lf 3375401)) (node (lf 127005338443943) (lf 1026932878649892996) (lf 128108608659625) (lf 3539321)) (node (lf 1958063) (lf 981902380739747986) (lf 111225344864161882050265136) (lf 116559507521576)))) (node (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (lf 132504104607889) (lf 1761367) (lf 974947)) (node (node (lf 6641530511650192507012) (lf 126458870415456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3825639449) (lf 139103322218715) (lf 8255266875)) (node (lf 14966579351) (lf 7084401006900703232156) (lf 130307766132901) (lf 3440961)) (node (lf 101716168319113) (lf 8560262142083443769540) (lf 1071986469458690218) (lf 1736788))) (node (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 1482805) (lf 53332287348821) (lf 2023603)) (node (lf 963870386419859607) (lf 833265998702641304) (lf 9298167940976811278492) (lf 14093884496544902529118)) (node (lf 55528357437477) (lf 17114292383) (lf 135805189808295) (lf 3473751)) (node (lf 837765199746654370) (lf 15906480325) (lf 139104396091565) (lf 117657945423896))) (node (node (node (lf 14027202705) (lf 139650460008506) (lf 14027202705) (lf 14027202705)) (lf 1499191) (lf 6510288969) (lf 16980549861)) (node (lf 972878684850667656) (lf 33539064438813) (lf 1843297) (lf 3285391)) (node (lf 125905692565637) (lf 106115490054320) (lf 7584161893) (lf 3539303)) (node (lf 8707709976289488486564) (lf 1008921229187940496) (lf 132507192090799) (lf 123155772080156))) (node (node (node (lf 46732801187861) (lf 138551887888456) (lf 46732801187861) (lf 46732801187861)) (lf 1515577) (lf 1008925627771322520) (lf 7986798647)) (node (lf 103914386186389) (lf 139101174472891) (lf 15504007331) (lf 3375413)) (node (lf 127005875364007) (lf 15436677319) (lf 132506789388489) (lf 3416479)) (node (lf 62126769446953) (lf 102762974726248130400632852) (lf 132507192074417) (lf 126455112319016))))) (node (node (node (node (node (lf 1335443) (lf 100067101294636) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 121510330785941) (lf 1085498367919587536)) (node (node (lf 117110136283283) (lf 126458065109076) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558569) (lf 14832853147) (lf 16577781975)) (node (lf 121508719730837) (lf 139100906021037) (lf 57731139264549) (lf 3522869)) (node (lf 1384489) (lf 1477237858288402505) (lf 1049465172316979368) (lf 3383707))) (node (node (node (lf 92919001325701) (lf 117659824472116) (lf 92919001325701) (lf 92919001325701)) (lf 3959873587) (lf 122610110881991) (lf 1007667)) (node (node (lf 7822230220957885309060) (lf 131956697071716) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101717107974313) (lf 139103322218709) (lf 114852565098911132447113276)) (node (lf 11208532131) (lf 12953542815) (lf 8707908163813707907236) (lf 3490121)) (node (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 68726792429613) (lf 1966192))) (node (node (node (lf 112711552966797) (lf 138550679928886) (lf 112711552966797) (lf 112711552966797)) (lf 93091568025196665124454420) (lf 6510288983) (lf 2007157)) (node (lf 1261056277933662228) (lf 12685107371) (lf 123710025195735) (lf 1040509)) (node (lf 125905424130211) (lf 1144019870952112286) (lf 9076870068535266164902) (lf 3514795)) (node (lf 59926672416811) (lf 1712209) (lf 139104127393965) (lf 138548666662936))) (node (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (lf 170432221610039) (lf 119311441764505) (lf 16443416757)) (node (lf 102814874558611) (lf 68723839311925) (lf 1013431976714764496) (lf 3547567)) (node (lf 8412526037914533249156) (lf 112713432342661) (lf 57731139051561) (lf 3506547)) (node (lf 1450159) (lf 6107603027) (lf 131407411994799) (lf 139648446742556)))) (node (node (node (node (lf 11074084997) (lf 117659287601196) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 121510330671253) (lf 1085497268139327664)) (node (node (lf 99516071190661) (lf 123159664394326) (lf 99516071190661) (lf 99516071190661)) (lf 3825655849) (lf 999920078253867162) (lf 974953)) (node (lf 990895282651873428) (lf 139101174472885) (lf 107598382910851810972958756) (lf 3473719)) (node (lf 10920940896786848227364) (lf 119311039013063) (lf 109412288176133265261609002) (lf 1376296))) (node (node (node (lf 110512261177481) (lf 131953475846196) (lf 110512261177481) (lf 110512261177481)) (lf 12148170899) (lf 9076798002144061571270) (lf 111830139851395718072385586)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 139103322218653) (lf 139104127525053)) (node (lf 11476983971) (lf 17114341559) (lf 1892455) (lf 3391829)) (node (lf 1400875) (lf 1925339) (lf 139104127639781) (lf 92369177608216))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 103915996881045) (lf 5973401625) (lf 958517)) (node (lf 119307280507017) (lf 35738222026805) (lf 123710025162911) (lf 1024113)) (node (lf 95119098552453) (lf 1581121) (lf 7047274597) (lf 3457381)) (node (lf 103915460059301) (lf 123709085556881) (lf 9298226494919463764140) (lf 98966515908636))) (node (node (node (lf 12013756563) (lf 139650862661696) (lf 12013756563) (lf 12013756563)) (lf 12282388647) (lf 123709622493385) (lf 974951)) (node (lf 120409073868947) (lf 33538661785629) (lf 123709823844560) (lf 3424537)) (node (lf 100616656707747) (lf 125908377247941) (lf 7047028777) (lf 3449251)) (node (lf 16040452267) (lf 14698602707) (lf 1144046262788341934) (lf 102265856147496)))) (node (node (node (node (lf 13221601413) (lf 131952938975276) (lf 13221601413) (lf 13221601413)) (lf 106114751733905) (lf 9002984002601856041108) (lf 958547)) (node (node (lf 117108525670533) (lf 138552827412566) (lf 117108525670533) (lf 117108525670533)) (lf 4362543157) (lf 68725718556701) (lf 13872483031964266987576)) (node (lf 1302683) (lf 139100905971885) (lf 130307497681093) (lf 3391803)) (node (lf 101716168335497) (lf 119310502109321) (lf 16040943843) (lf 1523770))) (node (node (node (lf 900812294115631236) (lf 105565330604086) (lf 900812294115631236) (lf 900812294115631236)) (lf 12550824099) (lf 9076798002144061472918) (lf 2007219)) (node (node (lf 118209782210711) (lf 139654889193596) (lf 118209782210711) (lf 118209782210711)) (lf 106115288604825) (lf 9298167940976811344076) (lf 139104060407996)) (node (lf 8338730055520019054755) (lf 12550856863) (lf 131407277777063) (lf 3539285)) (node (lf 129205167038635) (lf 14832771277) (lf 132507057823949) (lf 105563317338136))) (node (node (node (lf 14026940557) (lf 126456320278586) (lf 14026940557) (lf 14026940557)) (lf 9002839869819446395028) (lf 5973385289) (lf 7852564565)) (node (lf 972861642219094152) (lf 33539064504365) (lf 1144037465621479638) (lf 925793)) (node (lf 125905424130181) (lf 12953559217) (lf 7047274569) (lf 3424615)) (node (lf 130303739076749) (lf 132505178546321) (lf 69826572574823) (lf 109961632350236))) (node (node (node (lf 29139004497941) (lf 125357748158536) (lf 29139004497941) (lf 29139004497941)) (lf 16577388711) (lf 1008925627905638600) (lf 8523800663)) (node (lf 981886983952621714) (lf 106115557187765) (lf 15772459235) (lf 3408169)) (node (lf 127005875314855) (lf 1026937276964839556) (lf 132506789404873) (lf 3219847)) (node (lf 1450033) (lf 1744981) (lf 132507192107241) (lf 117659019165736)))) (node (node (node (node (lf 7231862348606289805445) (lf 102266661453876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7084346957107568115856) (lf 12618104422856315822162) (lf 974931)) (node (node (lf 7822122132367603810436) (lf 131956428636256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362543145) (lf 123709890977949) (lf 8255135803)) (node (lf 1826975) (lf 9298023808194401632412) (lf 134705812644005) (lf 3547567)) (node (lf 128105521160357) (lf 7969930299079227113608) (lf 1941613) (lf 1753174))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 93089501971846011145191444) (lf 48934106603593) (lf 1859795)) (node (lf 963870386419851410) (lf 864792845495894168) (lf 9298154428528259072156) (lf 17114783983)) (node (lf 55528894308389) (lf 17114259631) (lf 9076870068535266394310) (lf 3490135)) (node (lf 1053937981860438178) (lf 13758931085) (lf 132507057627309) (lf 123155503644696))) (node (node (node (lf 936845489248239752) (lf 109964048269376) (lf 936845489248239752) (lf 936845489248239752)) (lf 170428060852274) (lf 6510288921) (lf 16980549845)) (node (lf 972878684850651272) (lf 68723570860077) (lf 123710025212121) (lf 3416479)) (node (lf 125906229436549) (lf 1613893) (lf 62129454227529) (lf 3441003)) (node (lf 8707709976289488486540) (lf 1080978823225868432) (lf 140203907735783) (lf 125354795368476))) (node (node (node (lf 86321931657363) (lf 139651399532616) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558581) (lf 6376104027) (lf 7986667575)) (node (lf 121506572230805) (lf 103916399665325) (lf 15772442787) (lf 3391797)) (node (lf 819750800968704162) (lf 15436792007) (lf 132506789388457) (lf 3441021)) (node (lf 97318524526761) (lf 102762974708232082422267924) (lf 132507057856721) (lf 131952670539816))))) (node (node (node (node (node (lf 10872832132) (lf 102266124582956) (lf 10872832132) (lf 10872832132)) (lf 132504104607919) (lf 121510599237829) (lf 1085498367919587504)) (node (node (lf 86321931657349) (lf 131955623329876) (lf 86321931657349) (lf 86321931657349)) (lf 35737953558553) (lf 14967070931) (lf 16577781943)) (node (lf 121508719730829) (lf 139100906021021) (lf 59930430971973) (lf 3359031)) (node (lf 10920940896786848227364) (lf 12101532535098593321028) (lf 1080992019110232232) (lf 3441023))) (node (node (node (lf 110512261111941) (lf 123157382692916) (lf 110512261111941) (lf 110512261111941)) (lf 12282405043) (lf 122610110881943) (lf 811091)) (node (node (lf 87421443301523) (lf 138553766936676) (lf 87421443301523) (lf 87421443301523)) (lf 101717107974297) (lf 123709890928797) (lf 139104664527069)) (node (lf 11476967587) (lf 17114341563) (lf 9003056068993060733092) (lf 3195211)) (node (lf 8560118005452542083208) (lf 181426532859980) (lf 132507057873125) (lf 2064508))) (node (node (node (lf 918828891648401540) (lf 139650191573046) (lf 918828891648401540) (lf 918828891648401540)) (lf 93091568025198314593222676) (lf 53332287348761) (lf 1024117)) (node (lf 10330573028833030774804) (lf 12685107355) (lf 140202833862875) (lf 1040497)) (node (lf 125905692565667) (lf 1144019870952046750) (lf 9076870067985174806694) (lf 3375461)) (node (lf 59926403964965) (lf 123709085556937) (lf 9298240007368016167084) (lf 139648178307096))) (node (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 12416639155) (lf 123709622509769) (lf 1135041811574325428)) (node (lf 120407060603027) (lf 35738221912093) (lf 123709958095064) (lf 3383707)) (node (lf 8412526040113556504708) (lf 125908377215173) (lf 7584161865) (lf 3375481)) (node (lf 16040468655) (lf 14430150867) (lf 140203773452463) (lf 94569274638376)))) (node (node (node (node (lf 13221568645) (lf 123156845821996) (lf 13221568645) (lf 13221568645)) (lf 106114751766673) (lf 9003002018649834406084) (lf 974965)) (node (node (lf 117108257235077) (lf 125358687682646) (lf 117108257235077) (lf 117108257235077)) (lf 3825655833) (lf 1810525) (lf 974937)) (node (lf 990895282651873420) (lf 106115557073053) (lf 107598678058756990325784612) (lf 3506487)) (node (lf 97318121824421) (lf 128107132035271) (lf 16040960235) (lf 1409068))) (node (node (node (lf 110512261243017) (lf 138550545711156) (lf 110512261243017) (lf 110512261243017)) (lf 12550856883) (lf 8191327264458147414166) (lf 2023669)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703145) (lf 139103053717709) (lf 139104597410012)) (node (lf 12013854883) (lf 17114341551) (lf 13208400242012188368994) (lf 3424597)) (node (lf 58827831877675) (lf 15705260236) (lf 130307900350637) (lf 98966247473176))) (node (node (node (lf 1433759) (lf 117660227125306) (lf 1433759) (lf 1433759)) (lf 6936804533563976614036) (lf 53332287332425) (lf 8389566565)) (node (lf 119307280490633) (lf 35738222026797) (lf 140202833862815) (lf 1024097)) (node (lf 125905692598437) (lf 4362575905) (lf 57731273498697) (lf 3506533)) (node (lf 130303739125901) (lf 132505178579089) (lf 9298240007367613317292) (lf 100066027552796))) (node (node (node (lf 14161240211) (lf 116561655005256) (lf 14161240211) (lf 14161240211)) (lf 12282388631) (lf 123709622493337) (lf 974935)) (node (lf 837756402579759250) (lf 68723570810925) (lf 6913040483) (lf 3490073)) (node (lf 127004935774371) (lf 125908377182341) (lf 132506789404901) (lf 3473785)) (node (lf 1433767) (lf 14430134419) (lf 1144045712696983726) (lf 105564391079976)))) (node (node (node (node (lf 11074183301) (lf 138550008840236) (lf 11074183301) (lf 11074183301)) (lf 132504104607913) (lf 9003002017000365523092) (lf 958515)) (node (node (lf 117110136348821) (lf 139652339056726) (lf 117110136348821) (lf 117110136348821)) (lf 31339638497305) (lf 105181121531399715726917660) (lf 8389615675)) (node (lf 14966579355) (lf 139100905971869) (lf 130307497681061) (lf 3440955)) (node (lf 128104447402121) (lf 128107668971721) (lf 16040943787) (lf 1572928))) (node (node (node (lf 900812294652502148) (lf 109963377180726) (lf 900812294652502148) (lf 900812294652502148)) (lf 12550824083) (lf 9076798001593970114710) (lf 2023651)) (node (lf 819742003801809042) (lf 864792845495992488) (lf 8265136760400524181660) (lf 1139544861982818492)) (node (lf 1351717) (lf 17114292407) (lf 128108608413863) (lf 3359063)) (node (lf 129204361715875) (lf 15906513101) (lf 132507057823917) (lf 109961363914776))) (node (node (node (lf 11879456905) (lf 131953878499386) (lf 11879456905) (lf 11879456905)) (lf 9002857884217955877012) (lf 48933972287513) (lf 7852564533)) (node (lf 972878684850667668) (lf 33539064504349) (lf 1008928926708973726) (lf 925761)) (node (lf 99517413499013) (lf 12953526449) (lf 7047274537) (lf 3457383)) (node (lf 130304812884109) (lf 132506252353681) (lf 132507192090855) (lf 116558702215196))) (node (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (lf 16577388695) (lf 977398781112287384) (lf 8523800631)) (node (lf 1286173) (lf 106115557187757) (lf 15369789603) (lf 3457321)) (node (lf 127005338427555) (lf 127008023060679) (lf 132506789404841) (lf 3375485)) (node (lf 35737416605737) (lf 102762974726248130400632900) (lf 132507192107217) (lf 123156577386536)))) (node (node (node (node (lf 84122371432581) (lf 105565196386356) (lf 84122371432581) (lf 84122371432581)) (lf 1466419) (lf 12618104422856315822162) (lf 974899)) (node (node (lf 7822230220957885309074) (lf 138553498501216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362543129) (lf 139103053766869) (lf 2072701)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 130307497435301) (lf 3375433)) (node (lf 128104447385737) (lf 8560226109437932765320) (lf 62129722712109) (lf 1835104))) (node (node (node (lf 112710479126669) (lf 125356540198966) (lf 112710479126669) (lf 112710479126669)) (lf 93091568025198314593337380) (lf 5973401685) (lf 1859763)) (node (lf 1253401) (lf 11585104750433446281258) (lf 9298167940976408625308) (lf 17114783967)) (node (lf 55528894341157) (lf 17114259615) (lf 9076870068535266394278) (lf 3539287)) (node (lf 1053944579064430763) (lf 15906611405) (lf 139104127590605) (lf 125354526933016))) (node (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (lf 1396180759429439538) (lf 5973286937) (lf 16980549813)) (node (lf 1269787) (lf 68723570860061) (lf 123710025212113) (lf 3449251)) (node (lf 6641602578041397330052) (lf 55531042054213) (lf 62129454227497) (lf 3457393)) (node (lf 8707709974640019669132) (lf 1080987069898653840) (lf 132507192058031) (lf 126454307012636))) (node (node (node (lf 99516071190675) (lf 117661971955796) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813353) (lf 6241869851) (lf 17114783975)) (node (lf 121506572230797) (lf 103916399665309) (lf 1053968771944571042) (lf 3424565)) (node (lf 1035923583082487970) (lf 1646665) (lf 128108474212521) (lf 3473789)) (node (lf 106114751783085) (lf 102762974726248130400518164) (lf 132507057856689) (lf 138549740404776))))))
set_option maxRecDepth 524288 in
private def p2447005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16cc30683d513d1289e2a4832f0662014451986070c1616cc1ea87dd0ac21f520b2c1650cd619c43f287cf14521f6c36c8a269453059433787d90cda1f7c33587e50cd228a426587e111c3177436141658d2a23843f286cb0d921b1c36287d30fb61f843f18a2f02ca1eac22c844d1455059651a87d507a228bc21c84ed094a23bc25487d70b5210fc3ec84cd1466182430685970bb615ec2c080510056017451b804906ea0c441ce86b103b610ac32f816501aa00140514a378022005406a842b073928d65178455089228ae3eb87d9098a28aa517c439145e1f5c518c4a509cd28be21c845514621f52470c695087223843ec8445089210fc3ed87d50fae28bc27384a50fc61b343f08a3187a213aa517c69511c21f6422287db099e10fc3eb84490faa11343d58439145e1f8436b86cd0fa61f8c25284ed07a628c2517c4cf098e0f4451587e30da21f4c27684a3123a28cc2ec8a2f0c1128ce10d820700a128be2d58a2f14630cbc0284a2f843600ac305805d0aea01241be8015073928ae32e84a50d5e28762d48a2491c310e447087db08a21b5436c86cf08b611743eb87e10fa61f8c3ea87ab0cba0f9c50e84d309a228ac2d485d90d620d541978609145b0f540284a2b8cba23dc1d789db081d28761f3865d0d0210c436180ab0bb20c9c50e88f7091a1abc512c5b9075d23863408439099623843f086d70d9a1f4c3f186c303e60cc402884eb09ce0f4c2528a2491c310e447087d30da21f8c36185d911de139a470c4390d86178419888e100a128a636387e50ce21f3c36b8a27865a1f4a512c7d708aa1f52511c0b106ee10ca510c64909de142a50fc37d0af20de250ec11501dd286e1f1841e943301e422b82410c560ff250bc699057d28562878a1391fa08fa508c5e1040a182a507c77d0e5f1db43974a0d8cee0982505c2210fd50cd6266805086670ccc19a80509413085c0d54a0783de06a2502c3670a411c9e39383a694070b3c42c4a0182a609524ffc83305aa20124fec339067601424fdc8650b6621a24aec23112b927e60d882c893ef022c258865d07ce104a4dfc323137d27d636587e483fb07f402849f3860e1aca4f8c65d13df12c418986b293db1b6436b889c93d70cbc4f4c33100a1279e0d48125035527964a083fc93c708dc11a800693af275c4118655105127862d9852293bf08342dd860c93bb052c10681aa93b70eec1dc86ae93b305d40d349d78cae196444149d58dc21dba4e9c3770d0a10ca4e8c3eb0829273e0b6800692232444298477f8ec21dfa4e6c66106ce149a4e5c16d046209e24e3c64d138d27264a68242938f08841418242938b13bc2a6850e9387090c4e0c8fd0a1d26fe1928050937b1d343b0873093771b8438048d591aa1d22101c20300a126e63bd8748936f051400349b5835606a409281669367050c12849b185e60b6c42c49af845609424d6c5bb0d6126ae1f484129353198431e84f7131e10524d3c43f07c60ff24d2c5b704220f4430649a38d0210c24d0c22d133f01fc129499d933a08241068868933b202410b881493371da434a49998cb61704358499787fa2656478876893270acc15a881e93230f44276498f8102001a4c6c3eb00e11d2e3b6874a93170ac415987ee9313197c3328888930f085c3054985898e1abc4c1c5ad12b12606048863b04a525fe061897d8e0e1e14374497b84f2046405c4979894e104a4bbc4b10d6525d61f3843292e708b4042825292e3021400347558eda1d52388c6e50e211e0e3c2878292df1db43b5496d91ee13d4294836f08062594321496b89e615cc29f4969921e1d9a4b3c36f12cb08b4115800692c7044c03380b68dcf1b9c39b841e92c305240ae800692bf021404c800692bb08cc003495b83e617aa4acc5bf075d255e08a848c92ab184c307852e92a712ac4a8c49d075d253e2268870929b1b94382494b87ce10b24a4c5f709d1251e06289458dfa250e3bd86ea92831b8c381493f81020fac209493d887e21c249dc5270a460eec1b849398aae21da49bc7630c5924d604b8256926704e411f4931807a0172497c2ef125b04fc11f492b8b3a1a92494c4ef0a5d249e38286950dca1dca46fc2b50662085c028802911bd24962db81590a45248e09e823e8dc71b8c39949218446090248fc1e103ba049c0e0491d8932246e25183ae8ef31dec3bc491987ae13a248bc43911cd24564868766922719ec277813b0a1614bc488c747121f1e143a9490d8f0a1c1a485c57d043206ac02c860c82c70004002816292131d9c483c6e7120b1d4c29749038ed61db438d4901844608844258337106d23fe28588fd8e0223ee3b0874c91f3088412048f7893e23d625783ae91a7234c37d48f3865a0cdc18d48f18ef61cb2477c49b09520eba476c04b009a0d02475c4a50d5d23a618686b091cf1a54472c76711a71b9c46948e3875a12f2470c3d709d5237e0d481ab024a060a46ec6df0dfd236e1eb82190c152366112826091af1de446ac77b0ed1234e383826091a3126c1d748cf8ed223363bd86fc9197050c0a88006919315dc0ba81a8918f212c429884d06be0fda462c52f0c52097a1fcc3f90c2a0ffa461c4a109660eba460c41f0c56098245fc367081d22f645e88a30aa6229245ec55b0a9a22aa45dc83f0ab6210a45cc143000d22de13e82870f5d) (ReplayFast.packedGroup 6 0x22ca060c241128a0302573c22905fa095a572c4ef0aa2297c54b850a95c7088c1668240950b19645424ae18442098a56fc49f09192b76195805095b716bc0f04ad98afa22a256bc66504aa190420a4ad580ea031a20cc29b00f2031a208c4110c661062569c08715a301f40034acf8c9e189431486a50de2142a566c377148614f427c83ae9597188c1fd4aa38cc62a8a4b6c22112d92b2609e82210485248616c8920958f0a4c1234a9586be2a52562c243137718ac1fd46f793761bda507c6510d4a283c1fd4ac3827a22a24bdc16d12f52b0633e82608eff083c0ff80508de31dfc3a646ed8eda1bb2372c6e50de12afe111813d052e1b7411e4abd84821b7637e86dd0dd6031a55dc30d157302441294ab791fa091255ac2990d2929663268a590d292ace08e84d89563249c1204117822e03d2557c773155b1c4453049d593aa1bda370c6e10ded2aae05580709553245434a4aa78dba2a963a48a20932b19bc1f18695132a0fea551c153055e0942550c3bd0a512a7e2b78522951b01dc5464a998caa2a6436e87690d2a186c30e850f137a0ff254ec0b304f12a6e33888469533195439687491521250e4a1872c952f26e437a4a9589de1422549c0b1086515761af855d0a25044e03381129523143c31383fc951f113c1af83f8951b04840634a8b86ba0fe2544c66d115d2a1e2b98522950b01e41fe4a838cda1154540c5550d2929fe09f88a894fb160430647298152001a36dc36d0a510e9e1d386db0e51044e08980f494f329e40624a7b818629e63b886ef8e8a1bba528c65b09ea294253bc36b0a4d1b7e37f87010dbe1b843be874d14eb1a94310850a94e711a4538c6cf114129be16a8a6e83bf0c140da81de94df088c4994a6d834a05540d385230a4e0eec007837094d705544db4a69816209e4533c0d701b6002c4ae4a65816209e2531c4f30d0a0ddc2b8854294c319ec12f42598ae6068a127c24f0c6a096252fc551030d29762ac818894b7133c5194a59919e08fa52ac49f14b528ae32c8079048d05a63c2873682c30584001816892db194c177823e92cb018424280f08faf05540d3416582ca191432686470c92192c3e687e30fba1f5c4b284a511ee1f6c2d686d914ba1ac24b2c1650c961f5c32687cd0c921f744b28961010a0fac32284170a3e29624b2c1650c921f7432387e30c9a1f34322896514b216cc52a87e092cb059432487dd0c961f5c4b6864d0f9a0dbc4b286470fc61914252840d0fb6095c1868a2a94b3059432387e30c8a1aba4b6c1650c961f5c32487dd0c8e1f8c32687cd0c8a296429486370c7a13dc4b6895f082d29660b2864b0fae19243ee86470fc619343e686450b66296252ec30d0fa5296e1f4841694b316b43f088f714ab1b5c3e98a53861a1aca513c4f306ce15c429347d586da0eba0d2c66102aa0dbc293416582ca152451387db034a1f542b387e10aaa1f7c2b087dd09e6293c3f2856d0f921b2c3e986c5042e1f8c32d85b30c0e175c528c8ef0d5d293e2ee867f0a7a0de4526c4cb0d8529260578430834b289c3ed81650a92293423381a50fc61b3436286d10fc21f943e983d113ea1f7c1be85570a9a1f243ee82171422269430685b506620144016805d073e0dac02449f58bba2616305838b866228ca0d2c165144e1f6c52684670a9206944fa838d07160df427c8a4914961f842ad87dd0cb616b429041a582ca289c3ed88ef130a1f9436386cb0fc21f4c0d287dd13bf196c2d986ae834b0f4447785490ac615343e487df13be085c305860d0bbe16e41d784e909920144016805d00920054009839f0a7206924c2c165144e1f6c2a489850fba156c2b1854d0fc21f243ef83d11422177433f88db0d86291e08e8050930b059451387db0cb61abc4c285b30fc2154c36b87df0fa6291c36185e7066201441e984e8949b059451387db0a92293c3f0855b0ad2154c3ee87c90fbe291c36b86cd0d8e1f4c3f187e50cb6293432d84f30bc616b429f859b0a4605bc0b98327029e06ea527ca4f02ca289c3ed854907a2294c52a87d30da21b2c3f187e514a2295e2ec8a4a94ab152410b8a330f92155c27584ed0fbe133c3f286c50fc623bc2d485d70c09294e2a4860b0c1a163c52a87df06fa15343ee85b5075e13142754a4f82ca289c3ed854913ea293c3ef85530aae15343f087c90fba0f441cd8363075e294c10b860d0b661f8c36287e5098e13aa529c7d309da1b4447787e2949f27d40b28a270fb6152452783d10736295430283bb075e294c3f2867f147d29562ee87e514a71b143f18a5191de13b2527ca270fb605942a487e10ab61f742798a470a7a150c0f885eb0d9a1f8c32d8a4d91de261427349f582ca289c3ed854913ea0f443f0855b0aa61f743ef84f3149214f4523c67f148d27d60b28549149a1f7c2a985570a9a1f843e487dd0b4e183430282170bb227d43e94a4d82ca152427c8a490a7a19fc3f286c70d8a1f843f18a4b8b521812524c5d70bc61f84523c6c70fc929162eb84f90a79290e26283ed085929060568050947f131c3614a3d826e08fa51dc3e9081d28e61028050946b169c27a8520944f1b5451387e0945f05d42a14a27944e28ae36c87d29453023c20a4a27944e1b3c3f14a2782ca289c36487e4944f152451385dd0bc21f7c2ab854d0aaa1f243ee87d5042e)) (q (ReplayFast.packedGroup 6 0x1f042bd8b170f7e228c23984eb0cda132c34a843f111d1f061e88b4f0c162ce43d88a610f812d3e1e881f514b6061c3d64b418aea18822d1c65305de261424785a3125e282c5a0883f169b16945a4cacf0dbe08fa5a0c2ef0ca619c4110896d14b2115443a8b178b4a1b7a505c13f02721fe2310c62113e924be2b78b168b47194c177898514162d043b387730f0a1c743898705169211542d1807b125e16145a7822116992d3e177865312662cec2d384f50b3606b419387ed0d2e0afa5a6c6530fd629bc59e492f925e2d2e1108223167924be1778653126624bc59d87f90b4e18843024b498fe220dc5a3c22112652d065a088370ce21a5421f8871168b1a045264a0b8ca6176450586fb0dfa1e143bd87070ed22d0441b8b438ce22b825a0c45515061a5459fc6711081282e1778653167e01ec12382410272282a59fc653167604e4537896d167b0c9c4194b3b92a61f224c2c549167626142ee8b39127324e42b685550ff52ce62ec8b38967715243d6856d0aae1edc3e083d113e92ce61e8847314b613ac306848116630efc1d7493992721fc24c2c6210a92261252dc47314b613aa527cb2d0a2212fc17787ef106a04e414c867104421b344348a4f14b2158c2b6855710ca217443383d10cfe177459886c3077e169c59bc481075d2cb628884bf065a1fbc14c813905de123c3298337166a2124111869714de1bf437f877b0eda1da43be86a50d9a16742d2886910ca0f5c5988b37165a181259bc6c10bba13ac43384390cda2962598c5490aae18142ee8866965b15bc2bd886715062172288c4bf1626194c2888b2d065a1ed2101c21504052cb619682ad0d062cb4337866d10c2219c23484cb016205d4218864104f12cb659681c3164e2cdc1568683091e2cc427184dd166a086459283c10d8617641d7849d0092004400980d304e6068259bc029166b0cf419f80509663037406d8073016202b443083e307f61cac3c28737083e130427583d7067a0142596c2ad0872115421f885d10c200bc470c0b101b5144628884bf162623845968b2703861a7c11d8b309603012c0148b0096671b344494b3189c60ad44f5821500520d6c06e8327020a0c7a597c0af00a123862888b1311c22cb636687c291c314440e18b2711c208544f54b2b8d9a210a594c1690ecd2c9e366886891c31a7c11d8b268a2312fc58981c30d3e08ec28882170c422384593c2b506b60c9c18f810713d62c96014805c91c3188410b82ef091e194c3d886710506088459283270f661a5c275843911c21834305859d077e176435283af0f02127438e87ab0e0a01ec2d14b25899612043dd843f11c218343058b11877e238e2ec83ae91c315242be8a59027e1efa310c3d713d5144625f8b1305de123c1fa86530d3e1ed441a8283044214443e9807b04821c0c3a287330c420f441e584df10ba12f422a848307f623841f188608c43238c21c843f0c422182471c3fb07c6218423486208e9b0eac4714511850619c458987b5097e123c32984ab093a0ebc59286fd0dfe1c043bd876d0ec21da43be874d0a221a54527c43908aa10fc42e886107a2188626584ea8a230bbc3298549149e219409f85a50ac21a9442e862107a200bc2398b110a21293e2a485d90b4e13d430283d110ba293c2aa8866964b12ac24e83af0bb20884329896d125e04dc432857d0b4e13d4302852309be2c8e31786c2897f1b3c25f452b8a5618c42924b2187c6108258fc02900a112fe25f8862963b088409c871712d92c562bd85208e2f19c446944bf85de123c329832d107a19c41418221064e214434b82610e161c1c3b687850e2e1df437d82bf0d4a071c4b644b9897e0ea425c47d7804e1f5a589c45900f20a6c5898b150ca6123c1778b190d9e1b3444e8b1b048224841108851064220f258dc48f0d8a22841fa869f0dfa1bfc381877b0eda1d143b4877d0e661a541fd85490c460f8c352888d0b3a1a0458d8b1d0d860cbc19885dd00a2226c1ea8a8310e52c762a4860d0c0a085c2ee87f70aae226a58dc4d109a612d451983b50c192c6630f861d15e92c5614d807908b2168c507c45900f20a6c4a348e18d020f44271842d11c20dea4f4c4f315f5168e177848f0ca6090412389210c3e18943158221026e04fc09c8a0f07f616742d1872d0ef61da434a86c50a9227a442b8321108527a658a83d709be27a44df885a93d32c6436185e113d12c6631b862f0d06148c41f4b158c1a085c10d89bf0fd92c4e17780790536194c589848f05de116403c829b0d9e218c32986fd0dfe1c0c3bd876d0e8a1da43be873307f6187431186950d4a1b3436285490b4a21a44368865162a21742aa8867162f13cc5274b1588b2123c03c86530e061d1439983fb07c6218436788630d8a21b426586cd10d20f44275829b00f21164247865308ce21841f183fb0e661d143818b13848224843628221109221b419b883496230d741d24b0f8b6e0782586c4f309ea17ba585c1b102692c26317863102e6177c29f4b0784322c1601681a8945f18bc3188a2e96070a0c41a4b0181b62bfe06e805f01792bf601781a895f719fc2ee853c95f319fc27d864295ef16e43574ae98c9a1a5c35286cd0b3a2ba257ac24115e725041fd4af18cba12c420b841107ce11e2577c2af049d2bb6172886c95d701d455e4ae98c1a) (ReplayFast.packedGroup 6 0x219437e87030b6e1dec3a287690e661a5454183ff0a9215b4433835d097e1fba070c221050619c4434865312a6176407088490d2e0b64589899d042608043f780510ada133c34a86c30ece19fc3c288670e0e2982589c5d90b562a9430384df0a921b0c34a86370ece166c587c785035a1c4c15f40e192a616ac18181b514e6166c10982010c7e014407082c8954f0aec1ad4a7392a606d453981dc953716ac4a94a73860629ca4fac9f5066a1e3a4fac0cb13ea0fd432987970d9e1b343628873107a2274450867105062a6c3de8079064e214416c8b1b12412a6e1088221050619c434f84b9061e0d6c15a832713d61fdc428803d0ada0b6452c8763026e2c3c44c4a118bba181a4fac45508a221ca4d2c5b7029e14aa4c2c5d10c0d10d6026804b069510be2178639086924c6342837708691c2e23983d300561c2c25e49058cd62a6a46fc45108b21ef2409c13d10211d4e1108a608e9319bc338883a8d4716f430444bd80ba0f0401e84bc8d431c14120469385060a6c3d8450592a61f421c5c5750bba182a065c797066a123c32986cf0d9a1b1406588051086211c41e8211134a0f44552883f16ae254c41d87cf0cde0f8c21f807b07f61cb43bd8769071615d44fa438b9082153434a829b0b461ec42c08a1111bd032e36286cd0d9e1e5c19a848f0ca619c4141822101962064407881516822d5c409880d07c610fc1c586a10f950e2e1e8849d12a617641c58b510c1215242c0857b0b3a1a543f388110ed204f455340cb8d8a1b3c3cb8b130a0a228406583d513d5032e34f83f509720c3c36786c511422ce444c8211154a1a4c21c843f08b222343de80cb096a0c9c19785bd0782247a065c30f06b61a042418481086227ac06589308d271b3c10886c511421a4c14186710ca61a543b387690f0a1dec3a98749120a16042ba87f7113604f43b186a31441241610886930c1617442ee892911351a4e2a4854d0c16177444d450596720a0c33886c5091e0fd41e8850511521a4c24e870b0fca10e45aa469387a208445a885490d251c2e24084ea8d270f4410882210ca61a7c5a885810aea2004457813d09de1a4c3f284bd05e216f411f86090df6174448346938422254c2d58a610c121c342e887610eae14ba282cb39050619c42828439087e1a4c38547ab81ee12f2385c70b04220f4455289530442194c5ab84eb0fb21204178807b16a20ebc12085750b7a1bec44886090f0a13bc2e889048e172614447450584220f445528b3904420a0c24786530a0a2d5c44783e312a61f74350c2f100f62bd2282c21107a22a942478b5507a22d5c38583e30a0a01e43508481093a13ac23987aa8d430f4411082830ce2194c5a883af0a9216042ba84ab0d2a2cec3ef87670ec613bc3c286a1126d2a962ec85ab0c111c2e1e88aa50e161f625aac2f100f6141a552c2830ce2194c2a485810aea1a543fa88910ed204f43b1877b0d462a92283c221050619c432982410dfa1bfc381877b0eda1d143b4877d0e661a541fd83ff0c46141c3524b1396721b1436686cf091e22cc44e88a516262d54282889316af119c4c24b558d9a1b14459833500f601e43f087c3061e0c9c42b82d90ec61ff44ce8b4d856a0d6a3b1c221050619c42b1813d14b114161f18221050619c4329899507f61cac39987850e8a1d8c381824304821414350862c96731b3436786c5134a1e92589c439087e261444949a5842216dc2bd860d134a0f544f588a096230ddc2164af3814e035a53fc6f7030d29ce02180ff13c60b22292c0ab086112fe0a784f30a490cd625f8b1316720cd43cb4a6987c60fea495c00f0a4d1c2e24e8b50866b0cd417781c3091e194c34f823b0d9e1b1445087c710fa11545348801056a085c1ad8a73108e19c414182210e1615242be8a7f14b11c2e34f82b5042e0d6c539870b063e26fc01483d7164a06ac1e0801300911c2e423835b091e127417c810516a2216c271869701ae0464130834b0e1607cc3b686070efa24aa539c21706420ca4195831f00a2041c1eb8b2494d3115436282ef02720a6453487c10442088c423832110b529a636286530cde19c458c8897108e01cc53982ab0bcb02c406b433585de123c1fa86530d3e0cd436786c511421f1c23983d109d613042408a6916a2085c51985e51002133413d82ab0272225c42383e3087e25b4373c6e70df529a617786530a9216042bd88011152282c14c8b4c8bcb085c5198801099a046c09c8299112e035c1f1843f00e62bcc12343358cd219ac337867115121f1c44b88470aea11ac5888377016217941558a69086a00ac0bd833496a70a644994b518c1618345a7c3bf0b1e0eba5a5c01701451cde3c2873708412ce625f8b2f8d9a2cb636288b2963b257413c4b1782320142588c46b0d0a0ddc52d84b5159b120c240842c951319ac54445e588e61a141bb8a4314b60e8c56683af09be0f4c2f28b2f0869296e1dc83b50735293e195832900a1144619087ec897f144459685a3097e2cac58e86cd0ff9261626584eb07a627aa3e0c56d08aa296238bc7171265168e14182990fd512fe25f8a4f165a144458985a3130a2d2c3e0498587a204e450587ad0af611cc52d84eb0c1618342408b108f8312fc5278b130a222cb42d18b4107a2194c1778985091e08fc37d86fd0f0a1dec38386f50ed2))) (q (q (ReplayFast.packedGroup 6 0x7fa5c1c32b14652e0627b8006962b0184050436386c62c525bfc3630ae214825bec3170d652dee28787510e9e253437182430c562a120ffc1ff06b5204e09c881296f31d5c3804b7789de1544285472193721c825bac73111f6143a5b9c13b0a152dc62c785e8817309e408c805f0171048e091811f0fb52dbe0b486e896db017c0034b6b88a601dc24883fa80d701ac321417f83de05fa5b4c88f027620325b3c53d0a8607c42f54b6586be143a5b1c67b0aa22d86277853096bf0c445aec5bb0d6915ae2b5818c96b7289440a4b598b8a16c41d74b578cb201e4120455d8b4215725aac43116830fb41d74b3b8c7a10b259cc90d14c12cb6062897d14192c6e387873d08410b3e58d87cb059e1f4258dc2d105ce201a58cc13b03192c4e33f85e30a792c3e44c85630fed2c261eb84ec832b03540ca80d6960f178c27c859a83fb082c0fe4ae984422b841208adf919a1c224a7cadf129e1eda56fc44908be1eea56ecadb0f7a117c4394adb88ba116c3db4aab885e10c4342837a954b198427a8642950700ac1ea805c917f198445f4a3781022aaa283c50715112656010805c8ef7083c4df47758cc214a23b2c23505911d8631a8641082d15062a086370a891d7e2d583ae801311ac00447458c962652393c67d15051c763ba87268df31c7437c47158ef61c5239ec7450e791c963a287248ebb1d843af47578ec21d5a391c7610e4518b63b2862c8b1b1d742c64009801228da548c6551521286632c8a188e0b19643824a9b8c1e2c62546c44f1519265621f89948dbf193c36f49138aa2244a541c4411435157632a855c8833116420c4a738b022c1a52ac3e915bd077e2d881de944315345104a278c962a0a4d3c64b134d28361128a0c938b19244e249258cc6249250fc5771611283e3308a2693eb197452a49738cca25ca4b2c0fd12c917562ea8928933b00a452749538996139a49bc68506ee14f2350c7730e3a01ec350492180420682423c5630ad222923e3c5d10a5d0e061af83808f0b1dbc47d85128e271e14389476d89ee04d23a6c56d0d291cb626583d108ce1392385c785126d0806109820100a112fe05383f100e10d160d981348687170c2d783ae866b0d14027834281970cd4065878e897300a459280dd0782004402440cb819612fc25c87968a0b10fc22c87ba897307fc28284b88e0b1dcc3b4871d0ef61c1439686ff9376090237ec3bf0782077225cc69f07ea12e42478321133a0c8419686530d8a2cbc3e3885b149e116403c829b07ae2c6449086fd0dfe1dec3b687690efa1a542a48ae88a0b0fd434f84b9091e0cb41908a4f0e161414362899d0ca6200442d87e510fa0a6403d84550ada248458c89268a0b0cb434f83f50e9a12e4597802906520cb415583d711920d6c59285ef03ae182225fc0cb097e211c28281ff83fe083c56e490b85360a643d6476b816210ba282c30f0a0a09ec1ad45058d9a0cb4596850505b21a5c187890b091e194c1ad82ab0ed61a942ce830f12a627d4527476b85b21a5c11186530eee1e043c2871d0e261c1415f8921047e06b403c81370ed616dc0ed450586420c3c07b88570a0a293c2d589f5807a0f5c304859703b9242e154835a915f115443c4847908e22bc1098b26915f032c59a88ae91af00bc06e48c7943e14fa423c4bf01962c9c4a98847115f1b14436484794e62cd23b5c7ad027a1efa283c179000d12fe06587970d9e1b1419688a0897b0ed41df860887ff04f445240cb866a032c3c740e18ac21a52065c9f501960fd4329869f04761b3436280e10a0e0ffc41b8843108e1f3c10882f100f60c9c4198223097e09ec2d1869306b627ac19783d7164a00a425e81d103ae068424181ab1216182429a81830cce1af4399c1310c4304bc32144bf88aa123c58c82410dfa1dec3b48a830d2a21042a4862087ff123c32986710506088446b899d0ed6215c43c87e10d2e115403d8b550482229437e86ff0e061dec3b687450ed21df43998a830d2a1a941ff88ab0a9215b42ce835d097e1ff23b5c8d70f32123c457899d08aa08841418671091e194c3b588c70d2a2a0c0b285490ada158403d862104821fec4518703029e14ac3a2835d0e660ffa463c221050619c4472476b88aa123c1fa859d0b6e1dac34a8a830a92158431088a28ed71dac3b4876d0ef61df439686a50c461a5c463499d85e20b643e848d7933a235c193887c91af123c19388af88aa088414186710ca61f94178807b16aa090445486fd0e0616dc3bd87450ed21ccc34a8a8307fe15242b688af06ba12fc40047c18d2a1c1e46b86a48a0f1f0428388790e0e21f23e0c843108e1c1e4a982111535141e2838211041e27ac4594507861e0d6c22a8707091e1f0415a8a0f10ae1f0c45982d912a601e44f58507007a22942d7814f03c1283e4a98a0f153727ac539c3d71549283e11082830ca61f1c42d807905b2283c12047c184420a0c33884550e0e0c3c539885711661ff416c895313d61f043b1803d026e2b6c4524a73861e2a6c53989eb065e0f5c01e8aa5123d29ce11082830ce21154329885b10021a5c16c856d0f821a5409b8767161e076a383c7070422267619388b28e0f0c3c19388b312a616ac53940e18d8a1b344fa80cb066a123c329883510ba21a443686710506088422a80e10fa60bc403d8b550482) (ReplayFast.packedGroup 6 0x8f611e8617048d03b60768237000a0eb464482c8995f0a6c3c84bfd82ea1a1c5fe4921842a2482656c35f07f9323e0a6892095e3315c5784391886e0e4421847d78afe1f5a578c1750af2323a04ac09515e132ae6078a4e97fb15cc5fe4ca985361fa2653c5ad0d6132965b587e2994731bc01981a696db103c209801916d9328618984b30d69152e32b813f0b42152a010c215004206aa64fc29b051e206a64ec0030016309400c81ab0a4e078c2798182993713ec0b7853e92f700144bd4c9986e6105a641c7790d492d861f780b3086d22de2a78b608e7b046413c462d990622dc3da45d380320dc22c6c4210e7a18b20d7c5d3035e163264bc3f30c852ade2d0813f156e152a3a5c6a50efa1cbc3a58bd8952b195454a4c9587d6232c32082549927105420983b906e532460d1800d035125ee118897a978f2f1c210439f804e0dac1cf4c8f835200b45274c8d82aa06aa281c5030e1526ce11589b29917123c35943bb87760dd21d0c377074125c64b88412991307ac0de4c8587aa18322a5c4ef0a96142a45bc8b70f61320e6418c851069320e1498c82990f163c2f74c85903e0a043da4c83916e206a640c02f035531fe01681aa98fb13e42eb8546982b30540034c7b846205e413c4c79806a036a63bc0d70016036a13ec2910fde09f43f54291852209fc41a4c75801e0dd2639c49514d131c644c89e588ae15944f24c6f8346015c0d34067875a165c164806701e131b603d80750f712a761198a9c98d701d41204c699802277c165848f15e9319e36a86c711412df632f8b7c8a8b1a142bc83770a8931960f581ef0269318e3408bb295430f0c55049af8cc605244d7499f845a0ac44cf4c6182721faa62fc2210ce2296257ac65915e9317603d8744932311b44c84c5b84ae095418482bc98b30ff4313850898a7187c3148c530d293136338828304420bb46264c57842a293a4bac0b10d1211944ba46e787c61b9a62ac48f0d6927560c389d50d292ffe5ff876694bb1dcc37c8a5c98a7235428549d9855a27625f1c37717c523ae32e88ea98a309e432089a2989f131c5124c4d827e2962625c56f188d31261af89a6988f13cc622c65b0a4124962b789248d6f12cc2dc86b69887175c27c89369883085c15781a2987f175c27c853e814b19740524c3d8cb63002516c38b187628b24f4c56f13d128163308a049877177433f811d0d85231634a8767121a243c4624c398d2a27540c44c37944230d646a8694937726ec1304bf38d2a1d9c48682648e87251c5ab44c38e86130a3abc1370a4d1cee33d844b0e761084315862704c62fcc298473b8cf61cfc39d87110eae098c31485309867132c216842f07de046405b4c318c561082617c4d1075d30b60b48b20985713cc27b81829853046c05e47318eae1cc23e3c4c10f8d2b1e1498075023e1b7456349e586be2792613c3eb000d30960058017034d010e0a6804303c207642c981c08ce70f9c45f45d58a9619cc2ea4c238c7a18dc5494c2181222b5a570c4f70a4e148c2df837092ff25fc5704c1f87720dd260ec1390319306e04680069827304c2904c1987ce103a60bc4f90c8530560478415001e0362514c3691451111e22388c083cf183430281e70bdd2dde09e8b769827006c1b849238442248a608c49f0d65029635885a911ee1aca04fc09f00020292607c21506b51ce61f183fb083a23c439c470f8dc61c3a606c5a9075d302e03c8ae897cb07dc5f24c098a12301e4de83f68ad71bdc2b549e580f227924c7c08f131d301620f8b6f0185300e11582a512f530062d986b08f8f1f1c361496784aa259c56b4bff921e14c25fec4f30a852fee0a98aee93c315f44f04bf988e210525fbc8330d2e21125ebc1530a4d2dee5608bd70e4d28e610c8a38943323344788a1893cb195414b813d16f618a431389e504852dee32a813d16f52fd6530853317e71d5c3864bf180320dca5f7c4a3079613b25f6c069017904be097817c97d701d416b864d04812fa611382a704f12f9e09d81f90b422b925f2c13b14be2b94379861716711a8e22682650e1e243439e8767083e185434a421384260f3c3514be18cc20d9c5f0852697c7132c4a54be18c6218f420a47218a121c841c34bdf84220c241ad4bdd8b4a2dca5edc1f102f92f66284862707ed2f5e39e870e97ab02cc1f789d294d311045344bd38b6a2f462d383ae979f0fc41168642979b18cc2904bcb898e0eba492c4f312492f2643c889314c622aa5e3c6270a612f162ec86c2976b132c5da4bc38aea2f0634384fb02f214fa5dfc0b500a12ef616982d9103d2eee22f886e9773098c3c94bb789e615c42914bb588ce139a5d9c3ed0c852ec632f8a52975f0a8c5c1cb8306b52eb62bd83709757132c48c8b34974b198c453495992b22e925d4c3af0b7221a25d3c3cb09d12e9651288a4974720b42d98828892f16ec24b4ba18cde286a5cfc3d109d1204640a85b310212e763f085b30fb92e6e32f86b317330c5c3c54b9784462d5a5cac671103507ee0fc81fb10112e4e11382a304a12e461d883a6971f020c0498006971b001c11682569717089c15182528e83095c12782270579125e2e088a487630fec1d883fc874f0e9c3a08496971307d40c3447d8dca03121f2c3e508fa0fea5c3c07915c510663728418970b17043c741ff8622)) (q (ReplayFast.packedGroup 6 0x16a45d44095817e2b74338866f0cba19a42798d5510c620f444683e70c8608bc118823310a2001c166836f15d602543ed4d5589e619c4337865d0cd21b64430883507ce190c1188233000e0dbc6a9c8111a9b1b5443449d38ada15a443c40c18182211e3f786d90fed030633680c10963219c138c6d9113503063388d471a9a118c1f3865d0c3e19a4307837713a6252c2688d4f108e09c436c8899027a270c25881230fb601d417180c084e319743348865106a04f44e184af075e178c27c854704e2190a423c5490ac6211c41f8d518bba09cc2a04d4f86ee0f9c6928571095e2c4c1d74d4d8cde352e4308d498db222321b0c361075d351e33587a89767310c32d881109e60d8c1b583af12ba2eca6a2c61d0c3e229c444894110f531c663888809a83350443e4d038c3e183c6814d1d8cd620044458819027234726a1c7010dc206226a0c801115227944454d3f914212b43f24d3d80da123269dc89b0cf620f269cc12502f934de09c81f70e6134362ee853e88af115c6864aeb8c3e183c5754d358cf61faa699c31912ed1f9e50588130fcd0d96188836491ff129c2afc3e71a490e861f483ae86cb186c30f860f0d6226642ce85bb115222cc09e855f11fe08fa013c02706ca0e82670cce1108934c641a867b10cd34be08e811908612bb657688b49283115c4a08b5684b329ac12c4a2f8af20ddc5174d2d801e0dca651c573194525064a08d0c9a57103c00c841297e3103c20989db17e1328e2798a6b0fae328a68ec61f0c1e01e468e861d0c1e115c66a4d2980b2016c0d44d2786d20e6a4e1c61b0c3e183c207841300e60d744e14d2588c622fa691c49d07da32f2690c2970c3e183c4a382429a3f21c443f89e5111d34764a082429a37228c4f288769a27229468988789a2f186c3078d169a330dac6234d178b42157c5b94aeb823e2baa68ac57507a20e6a689c9e5110d1cc630f860f0e613446209801912b9343e1b384108eaf1da44788773129a187430f860f00f22a14121835d0ead34361af8a8495c701ec5714d0b851e2b02684c2ed11f134160a88d049a0f0a0c4b649358cca24d266bc13d19ad3416046824e825b04b40be4d0382422baa680c227054e095267fc0a904f133f609c823c99f712b418386b499f308f424782cb0d691e1622a835f0f0a1a52619c681186533de4dc8a9499eb13bc4888a948ea709fc3a94cf38122259a667c57d02a63102666cccd0e012d1e13f8b4696ef123c2724a13827a284c5bb49f9855e197c4d9477b9052158c3f442658ece0976486823584ca187c12e4045846a1b4402287968607032c42f404583620114181800313f208d43bd8ccf064e2cba678c7f301961fa2677c7f30ac6220a676c35f106d19d633a882485230a4440f8285103533ae02b803099d318a430d825e8bab243c2ea4235808a06c400189f9060608d46758ce90daa1b5c5ac86b503ba12b43bd886299d70c0c4588b590d6a0774256877b13da21a2674c6d70d8e21ac19388b499cf1b445934ce5853a0a6440f4ce389d21e7a670c2e510691d7e0b7875e99bf1b443f74cdd8da2219266dc8d513890ffe3fe83ff10591d9636a88b08db71b5c4584235846a06c418182c9022a011400189f90402333a1a4c1470b861b6a022c1b1000627e41818235008a00f41d789bf13fa13f43b2811506660d2463281f303aa166a66cc6b1077e1aca4fcc30301d2278c4fc4cd78c9a314c1214cd580f20fea669c4ad0d651d861b7876099a3182c1db8606999f16f40ee4ccd91f628820dcc1b90ec931661af845518b127264e487729997052412b4cc98b521ad2663c2a10fd51d2e2d2835f0e95331634a85490c0d330e3b98769129a2b164788ac4975b14a429183b9175933062d385228d6f1ac435b8cbf8942303258bc35b03ca015c58b452587de149261ac6d70da2210c4ef8844961719242778c3516e525f6265846909cd09864be82608ebf08d427d8141161516f62de875e997b03a42464bcd8c7a2f3265cc65d093e1aba605c59d0b76142c09f881897d70ad401480d28d470a3c3514b878502302a5b6c63116d92b8632d8ae096ef195c5bb4a238d12288a491c27f12452b2632b8ac88b9f0a6c5f5429385262e1a2e3c5c70756173a655c28b04bd1d2e328874a995319e465c4ac58cb22b1262cc65518b125fe140897e918319f446044478cfa111a351c67d0d45302e32c8c0a95e30aa45784c538c2e314a5b6c63d16d925c6332897098070aa46554ae180062b82021c00300852b1e1718ac694db001460149678cc2259a3ebc7d714d9288e2358a2298bf0a0c62f49238cae248a5eec64f17b92b2613f8ac897d7088c5f54b878cb22e1a1d9c28b0765323e1058c8e952b153c54a439f8afe0e7a549c68915252a7e2798a9e93c3196c4f04b7f89e62dfa1b1c5b506c52e8621f8ba0946f0fbc51b4b5b96b22d6a283c50712092a763448a9c96c31a245b04c4b854232a2621c575188520462d98c4a892f125c4084b1389f22c4a65dc63703d607cc2cd4a3d89021362398c1870dee08fa298c8cd14790ff6277865507c610f41af85310e620ff265cc43d07c61954277854f06be143c39b8746996f1be40c34cb5811a32ce0a88254996306d41644c89823202ea39dc5b10d611bc637886a48ab302f406d43b38ab21cea123c3b307b9) (ReplayFast.packedGroup 6 0x20dc1e9873188ce13aa347c3771865090e005809b06ca19ac30e861b0c3e183c54488b5115219bc09e8563112e1cc44458d4100f2116454c837708ce090c1ae87030e02345437188fb1166335468b850b091e1a3c40c4731894a19741f3846113850d961b2867115ba1066338866d0cd2196c20c8507045e132c361832d06620c9c42084f30bc60ebc24d83ed18c6123403680ee8a0f196c25487fa86cb19bc3358669120a2a2444b88b509e6196c3ab888b00f2116420c87e50a0e21f42b6875d06ca2a6c40c848f02721cc44ef81f911651d7616582ed13322062283ca8909e619bc44b89050cd2119c5d9857114c60ddc5ea8b670a0e16b468c4757894a0f9c23086431a22306220cc31319a5026e30e861f013601e422c876508321b3c3ed849505e22bd220cc6710016228420c812e8d1f167418886b48833026c3b2841911421164338875c88332284338800b025e22843b2809b0016106422c86710daa2b7403c861d0c1e23fc347887916d6250c546441981362bec3b2809b08b2187430784f30ae21d5c0b2812108322daa3abc61d0c1e1da43ab88f10cb63292450c7650136116403c866b0c3a187c30788a1116a1f942488b6b15ea1cd4165894d14622b0c121476580162afc53886710ec929c63358a70957f002c55f8b0f8ce20cb43c94afb88b201e433688ad11fe1b544554add865a211255fc09b08b201e4005866b0c3a186c30f860f116a0c4c51888a9027a158c1218c670e061c0445986e311f6302c62a8cd49463026c33583f50cb628c443e86b31332123c68e4a31951219ac3378897120a19a45d98c67116527be2b6856310e9026e6a386710016026c19688388ecb1b3c097409b9a8e19c4005812f0d9e351c04d87a70ce2002c097800b0cba27bc338845d0ebb002c347807502420cb4193883f10660b5c55f468f865a1f3a117c32d0e91026e6a3866f0cda002c33486610eba1a3c338800b025e11743b2809a825f0cb441e409b8cc219c4337866d0daa026c1f3812f11561f7c2d98d0305961ac2097c00b0cd213cc097864310861f84117885705ae340a4c8c661095e1fee2df86ae8ecb19c4337866d0eca1b543fd8931865a21023fdc36709e615c44088a051126260c1f3849f1a491d9644d888d07ce349424f8d4e8ebb1984337866d0cd227bc347c89f115a22541f3812f0ec919ce46a850e8be713dc321412f865e13cc2ee856f0c8614fc196812e8b830db42e1852a812b086c1ea8b508017002c04a8d470cde1fd4265866d0ff61fbc33486c30bba1b5c3fe41fb8da21ffa005c68f0ce219bc04a8d470016218441a867310be07ec43580cb0d9a2eac43441fb8ce6217c03c866f10c2132c33888350cda219c30f86690d8617442ee85e3066e21a44248569126221744f288650cb626445ab8a9b0e02123c3ae86af09d216742e083c503f617ca4c8c2cb05ae334c3e9493186ee119c52183af09520f1c27246738cde21843368867071621ac36688eb10d1002e368800a892f0f4425843ff88ce2c42005c09500161b5c1fa866f0cda351c33483ff0ce6132c24b8d130d86177468d44978cda19bc1fa867300f2125c47f88eb115923fe30e861f0cb631a224bc50100f219c442189d31162196c19b8857059a2a6c69b848f092e1aba339c09b1a3d0ffe6a3809500161b5c03c86710cde19b433984cb08ce23fc1ff8845115a22c42ba83771aa224c21ffc09508ce351c265800b00f219b430e861f0cd21b0c1ff83d10bba139424784ad15ea0b8c3ef43ff8476002c36b807907fe348247fc8ff115a2b7445848ff88ce132c30e861f0cb631a41bf88ab10862f2413989308ce719bc3368669112a224444985750bba0f4452586c3189e12c2005c6d10dae19c4337866d012a351c05f823b0cd2002c47f8673115a225445888eb8bba2d12339c66d0cd219cc33788711a3e224c2b684a50cba23ac35985bb059634dc40648ff8cde19b433488ff111222b444a846d17c523fe33686690ce619bc43f8893094a2642005c00b0136132c3398889108a22b445883e708c213cc2b785dd134609cc29f467389961b0c1c588850bba221a1c5c4cb08c228c204dc379112227a4449400b8136119c339800b071622c2339cafb11090e2e23384a50ce5026e43f889308da002e330836707a215ec1d2839b07160df41f384cb11fe10544d1800b00be026a1c5ca0f0716003467544b18bba15d430240959a8e025469988630962220403c8671107a19b444d87f70c3e183c6ac889918e22c3c09e8873048627b438086e1067a2e245164d5988b219c441e866d1136187430f8d5716ae1c0c3718a8506ba20444f64d57859a355619b88509a6702546a386d910be1fbc6998d538d9e21aa699c0790cde2184336886708ba187430d861f0c1e34cc432813d0ac62794121885d0daa1c0c38088690dc623ec2ee857519aa142c49b848f0b3a18c43574d338cda219c22e861d0c3e34cc1658b570e061b8c542835d1aa534ce32d85010daa27ec3584afb90fe221c56ec37713d1106620c8734812b025456e886b0d9e218a56ec095158f1b64258c6d1113d10462ba8afa86d30da42084095812a1e32060ccbd075d025604a866d09610256060865d017e183c56e8095175222644318b0f027a2b1c3ed89771a660b2c69b880e97531b643cb4aeb90d2)))) (q (q (q (ReplayFast.packedGroup 6 0x16cc4088379071212c220ccaa50fa90f1e09e835f0717186c30f860f14290b6616c843b089e21c216cc87f088621ba00fc01f01b908be0158050825f1874307835f089e0fda060c025055a05d461280d2808715cc3eb40278c36183c2b28b6480170a6c013866d0ce20f1c4988027025e0f1c338800b017e187430f8669045e0cb430c883700860b6442280c110722d5c38186e308ae20fc4978b2a818319c4334800b004e0f1c09780bf045e0cb416c88450086187c30785450f9e01d436682411086030410b85770b3a284216cc669017e002c09780270ce20f1c1178043065a186441b861d0c3e0e2c20c8839128220fa021c32d0086211416c8b3c8087132c196868f059608ec361832f0bc6177419389eb1066010c16b87ce8d1f0e2c2a2884505e21f3a1e3c66f004e04bc005866b017e19a44828a89112e05d4347888b08c20f9c1e388b50d9a22cc2bb8c3f0da62fbc26283ae8da72bc42bb82a902ea2aac05a820311923244019805909d50f1e335868f111624141e38a888d1f19ac0058027120a2a24337889715e21b4c34788a910fa187430f89408da70b2c601468f855205d454e857314d631bc527461988ce1a3a2a2c461094e254a060c4610c32183c46e877d0d4a123c4a94027825e187430f80c1004e2244544866d10ce151445186d3110a01e422c8b5715361c0c24786e308ae21dc23384cb09ca0f4436b88aa8da7009c3368671108204bc54488910996002c334846107ce252c218837b016a1b4c2c083d11472139424c8b508da7009c0978a89112219b41c588ad10ce1b4c4554545804e19b443385450da222b22a2c0270cda19c4420812f1512224426580c10cd20e2c32d86c3110a0cf403c8459153623fc24785e905cb16b43574027818204bc005861d0c3e19a401389050a8a19c43a4883908b22d5c38186e3150a0d743ab883f08ae20dc233857906ee290c58982e507351d5e01385450ce220e422c80c100f22a6c2478c35106915160138905025e19c43a488350716077e3688844804f0304097800b0c3a187c334817503be151433780270eae217c430886b16ae132c381875d0dc6217422b88650fa625aa3abc00b02ea231c3ab46db8da21b6a3abc669001604bc3ab84cb0eba25ac3688d448ebf11645dd40278cde15140ef812f0016009c319885b10c221ac26584610ebd216e2a281df10b6231e36888c6923b117c3cc48c78bba1b6a42dc669001615140ba81df004e18c442d8a4d025d216e337800b0cd222543f185dd16651f8e4638546804f19bc2a281df018204bc005802710c221ac265846107ce1d7e4d1875f0fa71774593475f8cde21840ba86690ebe15dc5934027801619a43ab80270da204bc26584610c3e183c43d845f0fa6090438186ef0186047c3f184a709cd1f4e1f3846100e601d44bc87e28ebf118429f8bc109f224745b647578cde1d0e36888948a8b077c335886d0da222d20efc0c1025e19a40ef87570a8a132c36185dd0ebe01e422c861f0e851d7e42f86d7110d1d76233857906ee2cec2a145458cde151400547578cde04bc005838b0a8b21844a186d711250cce18c85c9076e13a20efc66b0cde225c0058175018204bc30e861f0cd20f1c445807908b22d5c54d8703091e1b8c54281df06ba1abc199887d08ae22a42b984f313be16b44ad853e878f19ac3378897025e002c33484a50cba11841f387571a56246c27d800717aa2fc2199c4670af20ddc2a2839b1486163c172c3c7075d077e32d8a2f1152115c43e40c18182077c3368b3e83bf0304544866d10ce0b3419b88548183077c060867119c103060ef8905059604bc33486710eba20d426582e305c20b3436187cf100a20cc2f184ad19a633ec31985c50181077e33581df15da0cdc11d8333177a0b944244333945a21aa0efc2cb025e002c33580bf047619a40ef875d09960e2c36183370bc61774105833d066e010c59a420b8fa60b8c16687d0808712b466986b50cb613a41e6805b00aa1724088810f00862c520efc2cb09b621b417182e1059a1f9469f881910b61d7c199820b007a043c07480e5000e05344ca81df079a0eba538c88905b22132518c83d1aae218a516c2cd10b11f4e42482d70fa51d76337875d10c109c61898c02825f351c138812f0ce219b449849c38b5a14a2448c66d0cde2242097c2711a8e19c409786cf0ce2270c1388d47001619a451688450daa210c10b85770bba284466885a9185e1b0a516cd47065a09c24f2c175192225724e1c271045e351a013c17507ce118c5ea83770af210b42a18b1309a213ec0038027075d09c61388796923715cc27981a5123509c633689ed04e219c44e186d91079270e0058d47128615dc2ee866902ea30fc59a86c30432134466883ae928715dc2ee874902ea150461d833d06f228e4516475d8cde1d743a4491b92ba190a450c8a1114a158443c48a18ace156c43a480186c20e6a3aec2cd066e213a04dc7d50a4d002e335800b01362004338832d0fd5090e2e787948137002c1a686690136090c6a3875d0cda19c4065832d0e92210441c84cb0932246c2f186c28ff719bc3ce47658d9a221a3aec6710016026c6a38243065a0cc419787490996014448c8b2a86cb0fb424642438136002c1b282430ce22b74338822f09960e2c1968331065e20fc41c89e500a2) (ReplayFast.packedGroup 6 0x23c1b442378b7608da00fc08f003d2eae046815d04a90a1e2aa854d10e90986143826101852856233837a80df01bc50a461f8c3e24ea5d0c22f07392e3e18c878e949b196c32f88288417082c3e647cb860e0c143e5467b8cf62932287c54f0a1d1e162b08784961719b4585491b8cc2246a42dc68710b5167e33c8b8e835f167c0d749298cf624a247fc34d11fd0d26330834895970ed41db86b48c2318445654333895a0cca2c6c6790b19231e08c88c680871994021450f8caa143a3e9c2a90fa51e163248784972319745f84b0b8aa22c2a4e8c66113a1108e33c8422871704641c5491b8d0e246a42dc57310b5284e32b8a12971f153c67a41af8d3606ba5c3c155193925fe005897e95d3002c5744a5980162962494c5511251104632d841095f719f45c343fd8cf20ff2528c64b15f528a633c8a5093f311c451448b78cf222da47fc0f711fd0d2627b834891bf136c46f49c38cb6270a347c6810d1d07a618689f8825b07a40964a238602288a061c11f0185052e0a5878e9597188c5654b89887e224a532c68914c92db624e8cbc89ff164427f4b6b84422d5a5b3c4a90b8a1ad25b2c72507052b9e35886b319b223462d488d0846f12b418c86b482af12b44f94045808a2e3c5738157000e0394086849d095608da5aac581147231fc0284b3f89521aba59ec37507392cee144879296670a2441b4b2185122112148c2890f6109f613e82910fd12c7e01480dc963b0a543c84b138ece05a422a8862853b0a743c64a5187c610f420e49e18b6629444f04b11802e001a1fec54f07f92c3e277855116e52bee1f1843f07f52be614e87ac95e30a7c3e249e9845227a2497c15b125d2bb62db860c923f0a7c3c4418d8ada063237ec6fd078212f40f6c1ed123d2bae3b98add823e1b94061c07701852b2e5c884538c222b2a063c453018d1ef64ef87bd10212b1627a85229587233456248df88ba237c3dc4abf800e02340ae824e93a30d9c4e88a0e9573023c4d4458d89de163254dc22d00fe09524e1c4f513852a363328c94808709540a980429367243450646138a9a24a2289c2b31366268468280068a1b143430985129513006c0034817902e0b4c4034a85893e1f52533c31916b902be057842e846f08dc0728cb1075d29362ab8532948701ec47c4a318a361ac2517ca2706be336a45ccc93003610523b7c13f0479036611382ad0ede036445c476f805e0094048866504aa050c0a98c2719251c8e391876e945b192c3248882917302443328255196a22e206cc07f015203624ecc57314d62762511c3051005285624583f29423192c326882293a305740a489d1000d23fe16888fe93f713bc2a88bdc93ef0d9c2bd839a93d3197c180825092fb196c2934979921e2f1a4b5c6470c92229a4adc08d04a9254e012808701a5250e323864d105d05fe0bf8be88a1f13bc1af8c070a1d25063328ab892631ac43598cd9197e2272497c5b70402078237fc659119a23c437f488191021d9a47fc20b1039237617187ca918f0e2c12a48c380fe306a440c169174121de3b3886982d2218e590879c908f1b1441747fb8d8a1e9a3dec3b908211a46367882e8d1b0a5414e87e88ceb1a1c63d45458d9e1e9a166c2cd0f21104640885b306e2006c54f438b8096034c066c00d0069030615681750d0e15dc2a1863f04f21cf406685448087199412a81511925009e00586751061002e005866d0f45002e431800b1a8e19a446181750ff6132c43b80b1055a11a4628400b8ce21e4c6a3867100161044196868d0d22009c33786691a9602c442382ad02ea09e454e86350c8208c40218a23118e0e2c36c86d5000e21a42bb80c088231ef420886d90f690e2e0ba8d470ce228c44408873000e22641af8b350716323c09f880e918f02c42328c14808718d431f817500862572461c0270f19228e5998894910b1b3c42248638ce21e4a3a7c0b108ca299a013c027161e351a30fc0190a4d104619687b0878f0c444cc412f8596196c4cc86b10d6616b440288c305da1f3a013c00b004e1fec09784690f1104be3cb8ac7078e1fec01384110db2002c3de889908ca11ac440812f10e510463fd8d470cb622144f643c7859a351c33886d91aaa20f2097c56d05320f1a013cd470ce219bc3348877004e10444308835016223ac434812f0d9a21aa097c4cb0d86178c09744118822009c6a387fb11d61b6a208c02710ee351c33487fb09961b0c2f188ef12f904be265897d09522d52013c8a310c6354c30f88a310ca04f42b188630ce220d4337886110ee0a646a3802707160d74097885f06be104442e412f87ce197420a808f0102001c4ae8af8804f187c4518865027a218c337886110ee351c33482cb118e217c46e885d004e1d3c371812f0daa123c43486b50bba1a3c57548dd9146218c43b866f10c219c441a8d4708230ddc61184111a99231e33788610ce220d44fb83370415187e45188631aa61fec45188631a8e140432d86d510d227ec2ee861e91471b643cf48858bba16cc30f487780161e2242dc2ad02ea030458e47d7843618323e9c17518ae06a23aec36f02b61dd21c3c3c5070d1d5e20a86d3801e324a347c4d10d85187e279856f102224dc302860713b6016c1ed460f88ca27da2b2c0d701ba02bc58f454594722322227c6050887016c303443b93d2)) (q (ReplayFast.packedGroup 6 0x3ba11bc43707220dea10fc6d702ae01dc22c821f0e920b0c11b8843197a224c416826101860894375885711e20c046458a50846f055c3a482c3069a2cfc18c823710760e9c1c78840874f2cfc325845902ae01dc08f83a7075e2fc441f83bb8a9a306a1d3c64b0b520d9435783d1091e20dc2aa8744846f1d2411b438f8cfe177461d86c3068207ac5e582c78b522c1a11bc45902ae0b1c1128237109d0d962ec85a914ae18242a481f50d2a240c1a8431982ae047c3a482c308b201dc18c883b06ca126c5f886b3107e0c141808805103604fc36e4365967e0ebc2d489fd0d5e0f5c2478c4e86332cfc18c867f0bba1b0c5e585a90d620b145834319967e0b1c11083190602234218cc64b104a314441542c788b209840ab42c38da2116444a8845046f030c33e86e8843f11640ab8077069a02fc34084cb043e1b0c0f9836505860d0408c82370bc623bc61886ae846f0d341b288430ce2132c34086c303e6192c22c8077023e02fc45585e9046e0c642c788790d5e119c2478c3309d6268c1fd838f071223c45e68769117a1a52161c84309961a0436181f3058617a430c82c7075e33641d38301044220b21d3ccd90a0e311c18088a511422054416813f14b10b0e2c785950d621abc1618301091e190c41683e104422bd21b2c4cb0d021b0c0f98bc511d62cfc1b283410e6204641bd8b41086d0d9659f868109962f141d782c789360fb424682c70d65087e10f86d11161087e0ab821f03be116433886d110b2089413042678e6221ea10fc1df168a174447586810c9611640ab86710da222b410f87ff147e231210fc9fd07ae23ac4568b450ba20cec1fa8a3906ca087c1d3887b0e5a119c2c0802d0c1a2d441d2826718c50e9e3148671144e155448443658ce21164130431988b229ec5134317942a10c2133c5150776000c27f42378c5609820abc29f0f161b5c0ab84d3062e196403c800b182a116411b848f0e0a128425986d90d2a22741d78bbb0a922cd463d844314ad08de0ab8459062e196403c800b182a1a7c4f988510526088c37d8703119a1b8c3b482370db21a5444e8611111a277c1f189a70a06226211bc15708b20c5c60a89f310a20a4c38186e30df61c4c11186af00f21a7c36c889d0c22319c2d482c1075e037c1b241578dae055c18b8079182a11640b287730e0a25342478a2b05261acc35787d10f9604fc5ce41578dae3054669831902ae12b42698317046e1bec38188cd0dc61da4389815709b6196403c800b0d3e099c27488571126088c22c8a5107c60ec4308870b057e0b042c5847f074d184634d869d0c2113a625686af0b52319c1d78b350667131c48c4267895a1abc669868309961b0c2c78267066612b44a486ae84cf12b4357868309961b0c2c7833d13be260c2f48b3508b21a542798bb509d215244e98c6300b61ff413389e4846f08ec515829310ae08dc4ef87e689a71b5c26946ad99da20fa269c3170cb201e460a834d197e2e7c22c89ed18ce2bec24784a10e0a32d418386ad196e2bd426983e31a91134e005834d0d020ebc2ec8bc509a60d040f28cc49983152434a4afb869a330436c8d4b15f620f2660c9f30d5e319c2d483af0d1e0fb4268848d0bc2038c1a04cbf8f9e2dac4678164973f0fd405f84ad02ae1abc6188cbd18ce16a41d784c7173d32f64218afb112532de1108223106530c634084cb176a23b436184e90bee30c218bc3170f212f061f684d1178130c61db83dc862f30c418b86d90fb50c5e6188c15062e2df425086d7196b336435886d917770ebc2d4889c92b3260c4ac85a9114919f633e8bba98633054618878a8e630f4426587309963132c69188e31689325664a89fc994b16d42bd8604992b325424e8918947f15b42ab856310f622b445384970bba28fc5e94c2f87ae130426386c1083e05a43b386950a92236c6178604993b160446d4b9f973e11dc2734c97844a239264ac6c30bb20ebc5d3c4ab174d323e48c849d13c2238a63fc64b0ac21a5446a8c5898f7176463383ae988f12a42e286ae93b7276c2df8c4698e304fc637cc5314b12af61108abc98d3196400586eb0dde1bfc3b8848f0d2a277c2a6889885a30b443c540c78dca031a1b2c4d106c9319e2dc84b30d5d314622081570f9a01dc06186eb0dde23c43b88a510d2a1b5c247854d17461aba428c6d910a1313e3a2854914ad30d618a89989863197c18b8cd2985f2f4c3ff8563114d22064408694984704c40028c96967f16e459f4c1b95d61a5260ac6d10f4d2dbe36c882691a3234435848638882106c4318b6f0189304e37d81690e4d2fbe1f18c048ea3080430445518aa227ec09d8cb70ea127862558918900f28e45f742ff85fe1e2a3efc66312751f663f287db0fc21f7c47587d8846f215c3e8881d046e28ac4038137027e27844294bef805a0172169c2d30f29280e5f7882c902f205c1748a029817304c2914c07887e11544384bf18936277a5e4c2b30b022f225f7c7cd046e200a5f1c25d0df5234646886b297c330343584bd58b02182a339c6290ce52d766648a249447200c5118b5c979300bc4ee436186c2103a5e3c11f00ea25fa56ac5930591048e0918ad50fb51b7636e823c978310dc4b1848c977b16d42904bbb921a05a46188ac092e334ac4b84bb389ea330255cc3670afe273455c8be086d3) (ReplayFast.packedGroup 6 0x1bc07282cf008a0b2c32f89ad01860b4436b885681cb01bc06181b9059a1e52063c2251a1501be19b806f018e047c3c540c7836a030c03780e5018e0b8c5b740c782ca1f6c3e6877300f2031a0dac6d7008a030c03780e5036a116413382e305861f3a133c0c30596011403782bd05a62d9c0da869f105a099c5118b450936238a169c6b30d62126c5ac42c3940601e44bf42bd836a237440141b585ce0b843e640e581ca011432f806f01860b2c0da89ad13d906d606186d90fb60b9c40740e5808a197c03780c305961acc358849b0dae0b2c1a882e715ce1f82037c045018606e436c86d7057a0394318863300de22742dd8a67096612841d781b50bb2166a037ccfb00de2d62072c2cb19a6039444e42bd857a039431982c3101e0b8441342c3859612b467d806f16b90af641682e11029039616580e48373011406182cb0cbe334c36c86d71261039635b86b2808b01143d380c305d61e2a022c04501ca1e9a07ec695122a342a072c2d30185011619b8045069a030c670807908b20d3c4bf406f898e2db2022cac7066e011436886db0666099a022c791158e030c16580e5008a08a406182cb069a02fc03786690d021a0c1d382bd0776094a037c0c3017e01bc11482cb069a094c19b82bc80df030c11482cb07ea0d3405f80930106001c07e8337057a0944093812b00de0b2207ec3330db5039611480c3059602fc1c686390d021a0c1ff80e50956127407e82570586232a07ec2cb0126020c07e800703720eba1ffc0c305960112072c0c304520b2c1ff82571196039408643ff81861a041d38669077701cc431438d871a1b6a1d3c89505d220321c6c22901860fd405f838d07760e9c23b89fd192a1b0464e43bb859612ac24e83af178a176426784df077628e430443bb8b222b54037c06f0c850e9e58489fc871b132c64a435196b22d6c2d48814866727f426589e119610b0e0728071067602ea0abca8f1051048e005864b08b215841af869514321da2061c6cb0f520a7c061800b00f2218c1a840c382ae030c091865f0db5030e36c879f071a0d44161845902ae1b4406183a70c5e177436184c10a0219bc32283bb166a0ccc44043bb8c5e1774361866f07c6191432f8c2f16690e9e456865f1055030e1c683510cde116406181570c8a15341c7c8770d290e360ab86d105250d46061879c8587030c3a4835100f2218c0618351058620ea1a8c1570da20c663d3865f0f21099e149850104ce0f8c3a484590c5e19143d3865f10360c6441585dd0d86130420f8b7b02d208943b3881d0d2a27f4199c54911b61dea18cc4590a9a2fca149ca4d174a20ba133c8250cbe2252061c6d90f3e030c0ab83330da2116409187a70cb61e8403c800b0c6618bc32284cb0d8607cc14984670632268c45e8267177e1a541e98b770e090a4e005845911421a543b98769129a23c45ab862b08ae2402133c0790c8a2ba41d3884082471b5c41640c38da2055c318864508b2030c133800b0db2227c32d889902461774161883d066e214414988cd0ed21a542a48561126e21ca161c36516d5048e133800b0db2030c0ab86d1113e196c44c807908b2191444d8c690a9a1a543b98705129a123c515813f101e299c091426781860ccc5b740c388b217c436883330836055c32286cb07ea136c26588eb168a0b0c2f0811900a20e3c03c8ae904ce14043338351066e0e9c42a82930e061bbc061838d0fb10e9e03c800b08b2153453c869486a3055c322807915d2002c2f0805108b22104647854d183632fa133c4cb11d618bc5e2845907220cdc133865b06a2214c06189450525099e4568859052623343b48a2704cd0e46422865b107d0e3e22c8645105e20ac32d866d1052153434a87730dca030c3e6838d895a24621b2cadf16850b0e319862f05850d4626587dd166a2e9c4a889188667055c32f8c14863318cc31783fe862f25a434a426180ee19446394157853e055a10fc3d514f9055e36b815708b20c5c0ab821f08b227b45638077023e03dc1fa835103ea1b6413086830632177436184c1071a1abc2dc8bbb0d1e22341f1866f180909860ab811f0db20d440fa821f08b227b4563807701ee0fd4130883d0cfe177433886c309820e3435785b917761a3c5f7888c8633055c563864b00ee0ccc38c871b0db223c44b7889b0cda1a542a485570a9a1fdc44c89df0632123c0a986ff104d0cce0ab8ac70c96047c1a886d9113619b419981f502ae2cd4575866d0c96289c34a88730a92321218cc9df0b6614ac2478a8a84c3055c10f8ac708b201dc08f835103ea1b644f68d3b11360d9435886af091e09841fa80f7071a20f469d845900ee0d3405f86810d8617841c7831902322f1c1a08301104d0e3e247864b07ea0f841f683fb096e23c41da8769198218321c6c6c1090212f425b43658c960cce2d983bb11310986130888c8633268c21b823708f60e34306421f8dae087c3d2426194a22b7439a421f982a087c341815701ee0fd459f82610632177419e83370d86131c1d785a909f20b1c35886af092e137c1bc86090a8e072c1368c2303750c660ab80f7043e30541308b3f0c96116408f8891166a0f5c1b283af09360cca130cb3f0d06132c5e283af066e0cfc13043178e361bb4061426189360982161c317086d09861f688eb09961cb4246837b16c2))) (q (q (ReplayFast.packedGroup 6 0x12743cf449b89361e7a24cc4990f3d1186230879e88d311a43cf446788ce1e7a239c4730f3d1386270879e89c7138c3cf43cd879a1e7a1ebc3d70f3d0f4e1e9879e87a30f443cf44df89be1e7a266c4cd0f3d133e267879e899313243cf44c7898e1e7a265c4cb0f3d0f2e1e5879e8947128c3cf44ab89561e7a254c4a90f3d129e253879e895b12b43cf44dd89ba1e7a237c46f0f3d1296252879e88db11b43cf4a4b8bae292a526c5ad1409291632d85bf105528fe17d8a23842e2d3239cc0730e71287e2b6845f14330e14391c7230d29107620e8b2911b926f610b89bc942b117c540441d88921072507c29b052a1ed24d4c36708e226a2402c99d1009280e2c08c80940308cc67f49fb844e0a9412a473b8ef223c417984950e7527ce11382a304a927b60a1816f0aee31024f2c22b02860abc12a49e184aa0d4c12b49db8afe29da27fc22509fd2276238889c93b32fac52747d38af200bc3e949d182ea0aa45398a4e93830bbc2d284e8937b0ad457e49b789e6190a4d6c0ad0c311d2e24a874a8817102c12a49a3836a021444e4997854e089c5d549818c96265c34a497f887e27524bcc5dd0d8525a62bb854086c3197447b836092a313e42eb859a929315dc10b85a90bae181a4a2c2b5080210144ce80dc8b1711c42c5493989f61a1c1188642926f088c16b823e926719fc49649318ac231ba496c5dd0aee246a492c5490a9a19fc48dc6c30c0e113c08e89fd03ca2cd41a049198ee625343b48cf91585240e59488d48edf0bb43b7490185562e0a172c65b05c923fe32d8ca691fb07e460e48ef82d225e2475c2151649171e0e185c691d319741588aba91c70f9c342864291c3078c0be48dd88922a023c2c28d02761e1246dc27f11f1235632584590d2923461768cfc919305bc2a042cd85aa088c09c856d0599118e231842c8f470c34157835a8e77114c352452d8a5a1cea10fc52d043d1bb629686ec82ff14b40bf416182c21e8a35bc6b70f45141e2968506836b06d43d1433386661e8a462c52d16e108de2968236858f0b1c3d148bd93b61e8a456ca450f4522ae64d87a2913f2ff43d1489d93a21e8a3dec7bd0f45030606087a2913727643d1441188221e8a33ac6750f45226660b87a2912314b444844b189621e8a446c91b0f4510ee21d87a2910314b469847d38fa61e8a42dc85b0f451f8e3f187a284b309643d1487799461e8a439cc7d0f45219e49287a283cf14b40f34863926e1e8a42acc430f45214661f87a290832a7c3d1481190221e8a41ecc3b0f4520ae5bf87a2904f2edc3d1481797861e8a40aca1f0f45203e2968938901b283c3d1480994c61e8a0bbc1770f4505ee0bd87a282e705cc3d145398a721e8a29bc5370f4505be0b787a282f305e43d1437786ee1e8a2efc5df0f4514d629a87a28bcf179c3d145e38bc61e8a2ebc5d70f4513ee27d87a282eb05d43d1453b8a761e8a33fc67f0f451a1634287a28aef15dc3d145738ae61e8a2bcc5790f45161629685848d0f1a1c3d145718ae21e8a2bac5750f45060629681808bd314b42f441838a5a060a2a3c5470f4515062a087a28a7f14fc3d145438a861e8a29ec53d0f4517762ee87a28bdb14b42f644f989f21e8a279c4f30f450df6296837c8bdf14b42f745838a5a160a1bdc52d06f5201646487a28adf15bc3d145878a5a161a345c52d0d1513a6110828309d204fc6664803850631723fbc65f11d11f9e2d386048fc304e452c47dd842e15f430647db8272155c62f47d98d022f02030c061022d1f3622a874c8f970a0c57446df856a0bec1ad8215137d194e2d286530dbe2b3c499473b83e617ba37fc2f1092a1bfa38dc02f0e35062e0fa818a880f101c20680dc82b7056c294473186221cea396c2fb0cb61aca38dc46b11c11c661ad821b137d1c2e1898b4c843f0f5402685810c16321c10f46f1802e034a377c02519191bb610b85b30afa181c32d80a906520cb42f78b0d149e0eac5f5821f0102302a372c3e708ca104a30fc6490ac60d3a2aec24f04a218fc30f42d185a215722acc04b00ae1562070c64901c11b764bd895e82ff0014054817e8cfb0a3c33e46db93721de453a46b789e62a1a08bc489022d0ef600a83bd06e91a760aa80208d370fbc05584328c23193c30889fa8d1f18bc4c0461998ee31e2308c5a50de1175600181491759165611680850085162e55c857f034a26da2a5c64d0c9220a2295c00b0cde20920b0c161024a1f8a28ac54b0c9a23f41ff450d8ab631c2283c8610fde1ed44338865089a0a84585450389fa164c09a41eb83d6166a27fc6970e1513a632b892c89a7158c34a44978d2e1d2a23fc71104c511ee5ba8c4888bb195c4e0824488af0f54305441f85f61ac21ffc223027e0b5411f43bb844e0a9450043a791aa14321c6c2c503d606ea1a8c54b0baa1d1a1a7c45d0d29038622f80e0866719fc68642eb8d8a21aa173c3a9075a1722171c3a9075a1732169c4490d290b464de8c48859f1584166c29b08be2962161c57d15d90af60008011017a2faa133c865101204ec3f7420b952e14320dcc81710d6202416e8848836b2584507416582ca1fbc15087b482cb0a7c57c40f587d60fa407a411f82a615f40d540e5808a1e6a061c5af158901be3ea8bbc808b1b2c3d4829f01860d3403780e5008a23fc10540458186) (ReplayFast.packedGroup 6 0x5b43f1899d01b6034c10f8217149e11a45b88ad3164a00444a286c500920c4444a421f8fc60ab44ce80d300e6300c1968113043e1f4c1aa81ab103220c41e6887d11660ff456c43cd879a206415687e3043e1f4c4c78a8910f1263e1e68831133a0ab46018113065a1f8c069821f0fa60d54527841b00e62dc45928011131e25141fe804906222ade362887a931f263c1e6c2ad0bd61f8c4ce80d302da0f32544c113055a1f8c4ce80d3106201cc1fe88190f4a263e4ce82ad18060cb43f180d3043e0d540d58a4f08362dc42be86c5164a229c00881ff12a701244a2c3c1156520c64ce82ad0fc6036c10f846f0f35206619688058d8e1ea23e9c02f08e6036a10fc11318060cb43e98a4f06aa087c62047d388361f8c15687d3149e00a423a80da8fa71f4c3f1c2730bd51f4e2f5816d149e263c5f545eb98060d5461f43cd92a62b4213cc48109ad058616a8ab682270ab40ba8c571876267408989d91195044e527804d10b604dc62b880502ea1a1c1568c4714ca09e419680a90226050427d81610bd60eb42c783cd0fa61f8a3f2c31f18051f8e62b880506420ab4601831f01160374620846e8fa71a1c32e8899128a1aba1e6cc570fa60fcc49c866718861c2c3f1411382ea0ab46238a65065a1a1c13c80a9149e013442d813718ae201419087d31512001c00b8013029a265406e83cd0bd60eac1d683d9022611bc271810b0f4a1f8e62486c70fca20c443e889711162064168c07b05a10f3615680dd10b6315c40281750d0e1f4c3f1863109f20f342e483d909c61abc62788b30d8a22c2627c6c7165e22d2624c6c711510f3631e8631076a0f3420b8474988f08c411982ad04de2c440694c4398ae20143d24c418daa1b244594c3f855a30ee4ce81a08f9719343e54c3388d2139a18dc1c30635299e32e8a6698630f4c2764c2f921a1d4a611c1390ada296260ecce309ce0f4423b4c1b88da0f442764ab387520f2c5598ce2982f11bc252893e91af11cc46b4c0587a21812600c207056a15dc0b981a297fb0434008810e97e3262c3da82af0f59276e0aa89da97df13cc29147fd8ae615bc3fe4be58f5e1fa45f2881e97d31fbc3fe8b750ff12f9651f882c92e725cc0034bd987a219f25e8c70511a92f362bf89cc92e319940008005010a25c420b846d06e52f2e0f18182978f16041e883a495df197c57748518aee05d44284bc591e226e45ec4205845609520d3c1530cc60acc00180250dde265c0d382050305276603f80a913b1215633182b310a9226e32e84a50d5d216e42d80a911352f0e1e583ae978304fc62f49098aaa242446e4bbf96d61ee255fc2b1135e198c4d08abe9757119c5d54bbd85ea2eba5ddc3d1176a21fa5dbc4c712f11bd637a8186976b13342754bab87a2132c27542198432087a5d3c581042e2d425d2ca81075d2e7e27383b509d52e7625486ae94fb0de429e41ed841a29f20eec1ed03b92e0e23384e496ff13142724b098d0e2c225bdc3d107452dd63318b7496ef0f5c2754b75861a30025b8c3d7149d2dbe24e8ce294eb160453a4b6d9472182a5b5c44d10fd2d9e24d84a9075d2d7632d87bc96b7292c24d83ae966f2cdc275446b88e602c44048377085e05ec23549ad809626b25abc0b10556036c0158a4e95af024415880d6847f088409e82f111a608fa45fc6970c211b4e0488665056222e406e86d315ad0e6e1e8857508ce0ddc1cd84ed0746296c63a409b8cc22ecc04d480187d2126445f455f86ce157c51a8b1e88c70f9c342837708c615d44004b4592321a520fcc07503f12d0624184850cc6149c0a48007045a01c259fc2270d0e190a3f3c5d70fcd2ca624c8bd092f319fc4bc4b238d661cc447b4a87836616c40ed490596461ac2334c669120a2a1c3a44b1f89462c3624c83ae9323131c1d742e59322129417283ae961302a45f449c980f2272446a4b0788aa1a523e8c3cb09d908f611f823d04461f420afc001000a057a57ec89f02ea2a741bc4afb8ace1fc257cc28f0e890626150818895eb1b1c4434aef861a2e4a576c66b15530a345548aeb851a28323e7c7cf00f620e23e8c84d00f61f42573c6c7105915ae365879683f30a5c0fc81390ad6234256eccb7158f168c52c40f981f200441e180a100c603b456a83ae958b121c321448b8916190a561c0450f112af664b869495770f4c2754ab9921e1d9c46a439b86ee119c1cd485582a62a6a235c46b099a014411783d3074520061e8846d098a0ddc42a8800953f0f4404882b101ae13b408d8499152f28cc5a84a1f8542287a547c3d713d5268e23689a2940b15c42798a0495171a04543c4cb17890d861b085a90d5d2a0625486b494f705440468aee94eb0f443064a7389961b0a533c4a50d6519f623984ec8ca704e4329444b889619f2140c2811579107633c841c8db7193c36d450d8b421432037c3a900dd0a161428be4900b0ad4402436188da0d8246ec67911b9201e0258806937b16044de4a63856a2c7a38dc2ab0e350ffe32b83fe87930f2465249a585022daa3cfc57d13490da6238836889b71a7c4a1447589b611d225dc4db097512de26d84b6896b136c25a447989b611e21edc4db07b50f7e26d83de87b3136c1ec44d789b6135a26ac4db09a913ae275879e89cf139c3cf44e589ca1e7a276c4ed0f3d1316262879e893b)) (q (ReplayFast.packedGroup 6 0x177426584c7104a14ac21d8a1d1052152c44d876d0f9a249441187e90d1a15d41f1843f10421a541af87730ed21be447883f7091e1abc318833303de01441eb86090ea207d458c878e93f711a41f386d293cf12a45ad406380c608e24ecc3d108e62f64408c48109d51ef6408865b13be2a143de49cb87c62b042208b1a937b183467184c91465051e0a3878e8f7f01143df49b78f76011443f494b929a23420a7c14f0f1d0f6e1ed8d29009a0164278c9e7030506be27881ae90ef20a42b0882089cb089450b436187a22dfc1b043898cba129460c86810996252c1c484e482b7056c3c741ff83fe1e3a3e3cafd02ea21da33cc67902d2243c3e38a28933b236440e421184221e3a4c7c4af15ed2636025811b0c31244e489878e92ef0d6c21a811903ca01424bac59d0b421ac4496c3110f1d246e32e8b2285ef0bdc1888858916f20bc5f2881c8eb322dc224856116ca1d623e4c4611295183e3ff87f50f5a1f2430787f28f9b20f433f85dd0c0e28cc48d476d907a19fc2ee8577125a080c303471b8aae2bb2294c2990016192c3e6444388860f6a291c2270c7a18e41f383eb07d2258429185290faa0d9c1b7800706f2161c0bc871b0ed9205e27d81790d0e205c13a49538d261e42459c8b30f3525161118c2291df130467148b391660c4c3cb48b38cba25da44bc6d50f4920c623384cb157627aa405c47301b9201e1588091100300ac06e423f8c9a19c411f47e5894a306a3f1c3e708c2104a3b5c46d10011ca62ec82c50b351c761e884ea8e37165c2a3470b922a2d0a225c44b0ecd1bb627985270a5215bc2e546dd843601722f6c473178d1576331855c8bcb04dc0c443178ce2155c18b85898ce2155c29741898ada06222bcc62f04a50e160ba85790709160e2c48a7c881f19340058417081e01cc21c8ab08987118460c44b987ce0fac31c8665044e0a94465825501221b72245c4f71799101e32d89b687cb047413c43df893e0fa45c843cd893e28ea10cc219149d0ee61ea8806876313f4321439799c613ac252847687271324671438585520cac527820316090da6245848c832316040c841618cae05821a8c49b19c50cce19985dd0aea09d61bc854684e30a9c23485e484db0a9c06b41038052017406e84b9020613b210fc3b107ca1c742614191805e11cc5bd4171891a0eba0b6c16d0f3a02c4156846903222574532817102ea087c02887d3023a0dec3b5421f8052036a0c8c79d08d202c41568c7682db1b64056879682ab02044c6412b8cca27ea089c7670cda23ba056c99d043e0ab40b680ad01621a2454e87e313962c42056c21f02560e1405480ad162204ac15680dc815b05b4156832b040606a4056858106d20552056c2ad0656080c10f8113015a05540958385015203740a1814507ea04dc5a586cf0e16229c43d8ca911290556095816d055a0cac10181a9043e044c0aa81450322160c1968199916613642408a4f07ae13b20c8c2ad043e04ac06e8385015202b41fa815502862d2c15680dd1806293c0828c3082ab087c09582ad01ba005c3948384825705b4156832b040606a4089821f025605544ec80a914020ca43f1832d0c6e18bc03e8321032217b40cc84730b06053c28d81bb0b3609c43f2419986d20646095815501520cb40b680ad07ea26f423a83cc825705b41958203015a0fd410f8003025205040a28143025606444de832d08ea2dc41e68c03149e09dc592894500921c2c083866719c62b1426c4191843e05140b682ad0656080c0d481130b060da4239415582da0ab41958203035202b41fa8113043e001c5278155031e0e5c23a83d70b0505b6139816c831f004c4ca416d9806087c3f1824d04ea09b4190832d149e005c156818f032205b405683f5033226d4569821f049a044c5a58065063e196c37686431882145c27a827196ce1aba0ccc21f031e0ab40ff81d1164a06643678b71165d066645a86c90d8e2dc445840ad83321e6c1a8821f055a09c400b87e3015a080c13981a886a30ab462b89e684e320c4003419983321604138835106d2044c38d837d08e20e741e98a4e870b0ab406d435188e216041c9835106d30cb46204161844605821a8c2ad080e13b2138c2ad0226087c0cc871b0b0215fc1a888870daa1f4c2398271015a0e4c1de837511d60ea41dc8b3509b21392138c2ad0226087c0cc871b0b0215fc1a8837d0fa611cc054839d1196001c1e98141166a09c4445435186fa006c00b8351110e1b5446b435188e20da443e8a63073a0ed41ef4271910e220c41183511015066610f81910332044c1c2889704e205540098583065a222c3648a4f16e22c92138c21f0322044c1568007025205040a28a650b060cb444586c90d8a2224527827107ae254c4754897855a02a454e832d11161b241e68af4870b17ac1c28831055a1b24237887d0116225c00348b396ee293a44bc21f0332044c1568141028a160c52783d7097312e427643858f32087c156801710fa044c1bd845b065a25d436488970226087c00981990a9219b45278995078a0e14477871e90fb11bc06e4831815202043f1c2ad01a50f365278215043e0ab44ce80d3002e300c5b88b2503a204044a9421f8bd60f3410f87e30d8e224a3f1c5eb0fc60ab44ce80db0d9211a22f5c32d0f510f3619687a90d920ab41968c030bd6) (ReplayFast.packedGroup 6 0x1c0c3718ac7152200bc1ae86c90bd9117605689010fe20b2c2b0845c838f04fc17686250fe21584537845d0fd618a4111847b038d1896176813f015a2a1c41b856108ba189465b874b147e211222ec35f0cae091422e87030c4e1b8c6564a87827e0a0c1b289c6950b11543cc845108722f641e884eb09022e9c3c6456b8ad61ea2269c65700160a64269455980be156253bcb1701ad186630c80db00ae0d6c17d843494e70824496835a947b13b451e84ea8117022c3c5430f861e1e2a531c49b14c52236170888c8b1719841b3858b01020fac5fc4a6f8ac22f02446c2ed11661e2a245c89f0ae613cc44681a50915129e253878a9483037406b80291481294e0308ce293ff01d43c549f98cc62a2249bc795027a24da4c5c34d056a262c3f449f782660e324eec64d14dd17ce11585f291b70c34533419391b6064c1a248418b6e21024e5c08d004a0372032c4f315de2e2c59f806512c107fe15581fe938b16ec53b865f0d6126d61128caa935b243c5b187a0935304ec2d282f30db50e1e1ae8386934b304c4d2499989da338c2628476931b0174527482b86f620522afc46d07a219842bd836713ee1dac2af8a35075e0df42da882a8abf19842af495584421e4a205c40b0a4d24be17a87189253000401a805e8c0728cc301898d09d506664d681988e3f05b441d46798f8a011444444f18b76226a1c1c54f06be13bc21e86790e3e0e0a0d4c4f1035113f63c98797015a1e320d9c4fd0366166a48dc40d0032307a07ec671051e03f2489c6d70f2d23ce41a8839008a1ec23dfc7bf110517ee2fd85f503b51efe3df88648f1f0a2c596447b8caa0d7c23d43c782c62a6a188c3c70f1d0b9e188878e8387070c17341038386040a17bc2f70f1d1bb60e186ec91cb246c3c746fd8dfa1e3a3a8c7510f1d07b60f6878e83bb07743c748db950e1e3a3aec75d0f1d22d662d878e83fb07f43c740f9838603e20afc1c302bd1cc6398878e90cf219c3c7438d83860e32171c1c305c5058e0e18162868b0d143c742c385861e3a0dcc1c30371099e0e182668187030c3c7479f8f3e1e3a454cbc90f1d2296497878e8b8317043c745bd8b7a1e3a445cb590f1d0d0e1a1878e86930d243c740ed838603b2436c1c316d1204e0e188128eff1dfc3c7483196be1e3a100c2010f1d20160e189fe8f0f27743c7475b838626d201ec03d0f1d00ee01d878e839f073c3c741cb83961e3a024c1c3009106ce0d9878e8b97070c2e541d783ae1e3a0eac1d50f1d16c62d8878e8b5f16bc3c745cd838617322e4c1c30b9106c60d8878e841308243c740478386011a10ec1c3043906f60e181bc8377070c0dd41bf838606fa020c0410f1d170e2e1878e8b8b17143c741678386059a0edc1db0f1d07860f0878e8eab070c479431d83860c7218fc1c3063d16ae2d5878e8b7716ec3c741d383a61e3a182c3050f1d0bf617e878e829b05343c7414182821e3a0e8c1d10f1d07360e6878e841b08343c7420f841e1e3a187c30f0f1d0c26184878e8e2b283442b43fb91e226e41fd862716e51c363408a728cf72a34369461782a6259a2f4c671051e272a2eac1f30bd1162603b8af88897002c14d85cf119e23521d8c3f307610d1627e834485bb112c46e41b793321e3a0b5c4fd02d606dc09a41d983b21e3a0e3c16d0a21071616e8697044a2984384870d0e2a1de437082bf0d4a071c0e28186862f0c5c3c8405f81b6017c06e4533856214265ef878e88ff0f442bd860c88bf198431e89f913510e2627a85d90b36196c61a85d507190c5e2ab828d0ce20c5c110847e846b155c14686710a661d6c388823486c308845dc43178eb614ca18ac8d50f35098e3c48557051a19c433d876711aa1e6c14685570ce219ec3b388a90f12098c18b88d5071210e422f844d06c219243a386fb062a224c44a889b0b3a16ec489431592521d543c3875b0e22117c21c8671062a21ec45883d10a12126425183af151622d427584c11956189435d450988be306c43d431589de19242ab84a50cba130c3f1835d00e627142848ac9027616743c8878f062a1ad21b0c8a5114e220c43a888f094a19741f383608713155c14686710d2a185c4aa8aad0eb50c5e1318557051a19c4542834f11aa187c4b5854b11061b644328bb10fee127c4ac42638daa1b5c2ab828d0b121924277892917ce0c5c131878f08be1b1c188887b112a21ac41888048623116422f843906222184436885d0712217a188c4590622299c43f888b10621d7a2c4c557051a19c4453886511ca16243ad890f129a1d9c46a8883094a1974131888f0fc601cc52988290a96236c16586b294a719745294263921e1d9c3ad87110ce2113413186170d2923962ab828d0ce218a45fa48a98f12191c36686c50d9e22a42c4875b0e220a3411a48a98aae0a34338862909de229445488e50d2a285422688751756223a544c22b19952a163b3867b921e19ea18bc28d062d29de18a878e94d70f4c23b4a63898a139a2b3c567160d28ee47f8b66879b19741e6421984320e12309cb790c2528a62be8c0a942f11543828a268427084c3c74a018aea218a0acc1590f1d249633288e2907b05742b88a7689170f9c1f58c2706f229ac24545b78b6e1e3a3b1c88f104a20ec3b187f48edb197423684a51931184e336861288770d3433f8979107a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c4ff88f88143028409385b9132203920f2c13f0cde113414d8c6f18a6272444640e583ca03945478ce2840301dc14d82ed17a1049e09380a116ce039467184cf14661b0430441ed88961fb20f2c0a116cd049e54780e581ca049c0e5c4a90fa105c63f780450fe5049e07280a1075e131c24d84e681f715343368649186d039605080fb098e289407d84dd13be1384265843911361abc32f81270f1211dc3df84b11122039440f885f0a9a01e45078315123204f409f81ed0fdd049e07d84dd0d5e197c32289df09c2133c2658439024e24cc3e685dd0a9218243a881f502e21fbc133852b19ca27520b8c69f087203ec26584dd13be1abc32f812712661f342a484cf09c217743a8860903ea05c423986b50596191421d868d027e002c52c89d504460b8419b87ec82e3191443282930ff214ac14a8a0b13a9049e23980fb09ba1abc32f86450d6a226c4ef84cb09821a7c0b883050396049c432888310ea0a4c14a83e30839049e07d84cb09ba277c44d86af0cbe11cc35a8171060a072c1658645098210e4093885f104621bc14a8555027e10743158a58824f03ec26584dd13be226c357865f08e61ad40b8830503960c1c3c588910c8a10e4093885d1042153414a813f00f62d120e5c861111e21c4412887f052a04fc517417188e603ec26e86b505961abc32f89df09c2131c26784cb087202840b88861111e21c41d78a87109e20942aa82950bc2088c52c8051027a04fc02087f504022c920b8c89b0f3611cc07d84dd0d5e19144ef84c10d3e0f8c0b8886510ea0a4c14a841c82e3226c3cd80fb0996224423984dd0d6a0b2c357865f0c8a10e4093884b10ba20842a682950446296434a813f0ee62e3c4a68ae30f15049e317838281f710e40508127078a0f2c1eb83d109c62cd407d846f0f321e6c0e586c30bee178435780510c6604540b841cb93be25e431786af0b3a1e84277854f0caa0d7c39040fb8f12049c27189df07a20f5c1e589790142098c2e8870d0d86307431c89fd113613c42ce86010bfa05c453382cb07ea10e408a8051039607bc18d862d057203ec459876d19221d8c17081e507660a1443a42638f12049c27189df12f20f441bd83cb0142098c4328835075e217444084ef0c920a3c48487d910c1098e4bc812707a20dec27183cb01420ebc3ec8789053e049c1e580a1075e138c4ef83d107ae25e421c8c1d14ce226c2788a5507d2167430085fd13fa045402881ef03960c6c15c80fb0eda3244170826303cb2c2c41f41cb94ce2df4180897101dd049e0508b6719c502862ec85a91136028436189050c6e18bc3418cbb0b361abc162812709c6295c3048355039623b43cd821d06fe16043cc41278142049c5bb89ea824f16a42ec80a10d8618bc35784ad0f16123c3418979113613ac1e8879b150e1e6409388350aaa079440d829518b907962ec80a10d861a0c54385a90c5e1abc482897911360e2441f835f0eb1049e05089790bb216a444d879b150e13ac1e88799087a0f1454588910c9615543cb8289143102862d4889b0bb22a2c267839714ae18243a8854903ca28e4028805701421374256878b024e0b1c2cd889106fa18c431f84f50d6216141ce835d1236307c00d827d0eaa1e6c12a8d01150e09ec3c483e3088201dc4c0427d814216a42ec81270b3613d444d8a8b058e0df41cb8609099e0794028805709ba295c51c8585073a307c000891b095a1e2c2478a330a9202f406a8a90824f028426e85d90b520e5c30484cf03ca014402b8a3914661d4452b889b15160eac2cc83330c5e1a0c33f86b106fa049c0dd8301056e15641a083330d06133c2ec85a9072e18245198a390c5e1ac40f287510756226c52b805100ae028426e85990cfe2a2c1be812703760c0413e8a11095a1e2c24785490f1223cc544887f05ba21ba1a0c3330d06133c2ec85a9072e18245198a390c5e1ac40f287510756226c52b805100ae028426e85990cfe2a2c1be812703760c0415b84ad0f16123c2a4857b073a246c54e41278006049c5d68b3d0b090cce2cc84cf0bb216a41cb8609147228cc0f2875111362a2c1d68333155a1ac4394838d0682001411883b086670ccc0968179066e06ea556c65b0cbe0284256878b09ba123c2ec85a9072e182426781e500a2015c51c8a3314ae15243a8889b15160df42c2839d1236307c00181bb066e0adc54ec0dd15231e24479879b1513162454340a18bb216a41cb8609099e07940288053147228cc3a88a5711362a2c4ef8cc90d5e18c432f859b0e520e341a0831b000a000c40b81170b0a042c5ec80a0872f133c2d484df07ae1abc028863103d50dfe2d4860903ca295c2a48a8706fe1c3436189050c6e18ec317868306aa166c3578397058a072c0dd848f095a23b4093831b043a0acc12a80730f2e2cec3a249b7936e2182543c70d0f3924d61bd8436884f03740698427185124ae31a863f001a24aa181c81f060621aa47dc1fd029a07623a5c00b17290b863f587f10ff21fbc3f482e114dd025e04b878a8c5324d43c54627985a1caa312cbb70f5117b611182210f2a1fac17d890088f70bb409f8657048a071c38186e308f61b24056847317b22d5c2478a510fe911ee32b82450e061b8c1fa8501047611ec2a686c917b20f441cd89d9091e2e9c528876288f7195c122870111f6) (ReplayFast.packedGroup 6 0x2524512812680cf28740338949042e00242a4812797861832033c217001215242f885550a9a2564149860d10ea0f2c15b83ae801302843d481270b52226c3fb8a1105721e2c335806705f600243c481cb05261d7c0f6829b124e090a0f6c7f70f21072e3c48067125a0bec15c878b0b52226c3fb8c4b0f2202843d487890cd6072c09c827d0f35072e0f687f2833304ec5174009824e0ae4033892d05f60b2c05087a90cd616a444d87f714220eac0048951129206b414a8411040e0f5c0cc84690d0a293c18281cb0472139c2158236847311a45278685125a0bec16587a90cd61aac44c8429046f186413d820104d61e6c40e882108aa2af2100c81b107220dc3f58cb708aa308a0e5c4690266072c11c84df0a49066610383d7052a25240508379046e138c10082ab0331080610383d7052a0de411b84e3075616a444d841112a22524033892d05f60b2c15c87f7142202843d4818d04020e32135ca0b047a1bec38984e50f2908060028003014600d406e827b04d61e6c4108455040109ae505823d0df624345068794846f25242d486af149e18bc18242079292019c49685a90fee0eac44d82950822175c4a882fb0596284405087a9149618241ac82070c0606ec21c8469102e06341008cb714162b1a100c66b0fd22aa440e418d831a1faa004c1270572019c49682fb059616a444d83ab01421ea41008469046e0f445da84eb146618242ed80511506002402442378f1616a43fb837b04d61e6c163881b106e1f3c65b8455046e0b8614c8c22846f20dc22a85a90fee206c11b87ea858f19ac2d487f714220b1c410807b050623e437d88cd121a1da43a98a850d290b1e5088791058b01ec14188f9119e289a135c689055602c434d80d718ee028a100c12700ce24b417d82cb0b521fdc44d80a1040202b4155826b058e0664162886f0872208c426829912890b1609385a90fee0ae43c58067125a080417d80ad04d60b143c842c781420f44239832b14790b1603d82990272350c468426b81421ea433582b90f1616a444d87f70fd21fcc3f687f500f6088c21f83e308f61fe44ef848f14a21cdc3954201817e019c49682fb05960ae43c585a911361fdc50880a10f5207ac100881b0fd620e441d807b196e0a4c21f8237856e11ec41f420181421ea42d4889b0fee284415c878b00ce0b2c17d892d03d619ac1a6869f0be2080411b87e9116e20941498699044a10fc1f182b70b1a20a211bc07b196e0a0c12088cd0ed21a54513843f0fea0a4c43842018b521fdc44d88230fe621fc14982b710de220c2248a6e83d706340f58823109a2d1c56f8aea83d707ac40e8825087e1c6a0f5c28d00f6234461786fa831b061440d883910760a6465b8c61087e2962033c2b90f1616a43fb889b014223fc35a86b1091e18c431a862f058a0b1c0c6835b03d609ec10082370f12240413580670696047438e8379060a0b8416e8838860b16a44a8812d10e50b8618b858513090b7640d8c5d107509ae27184730c1218342c285d6846f09ec05087a90cd6284405f82bb149e0cac19083d7147a10e434a87730ed2253447882430f36209403b8a68840306342d486b506b609ec16286b10c6618bc24788ff05721e2c3fb889b01421ea410087890576293c135832107ae182430685d10bae08dc26082dd1046220c309824285bb19ac03b845911aa1d9c3b4878311e2114c35d42018b521ac431886b503d618d447f82b901422404234806705ba0d2a0c6c2c7058a16a435886b5091e23fc05087a90cd60ae43c5889b0fee28440fa8a33042206343c4890104020b84414881b02760c1423482dc860b0a344bf882485c301ec14c881314fe234216ec6330c5e133452442018b52226c3cd418d946608440fa80bf18960804411888318da204c4688701119a1b843b4818d09a621bc21c844d1775080622c82010f210b1e16288ff01421ea433582b90f1616a43fb889b0ff21fa43f982c70422282c16e89010f12242c13e42dd81421ea433587eb0b46313413e8a850f110b1e2d4889b058a1fcc3fb87e90d6218cc31786350c621ad424788ff05721e2c050835b03d609ec62e87f5058e1e24480846900ce34bc1a54067937e0c941eb86090c1a175c2cb80670b0a0b24015896501a90b1e3f480bf0896144415d42c58b5202843d4866b11361fdc50882171292300c1498b4d0f12327c162875f0d2a208c41c876704422ce2162c2170b521ad41ad87f7180602843d48b4d0f12327c4a4829306f61ac4319862f091e23fc33582b90f16226c50882c500ee1a543a287730ed2253447883f9058e18243068597033a17ec100882906be2082163c3d709be138c4df842d048620920f5c5db03d50b1660180a10872115421f845910e21e242198a3f056a25da15cc4ad0626332215bc5a9075613d432d8a28852b0f442ba8a4a8527085c53a427d88b2235403c8918824f049c50e80a10f5219ac1d784a9150232844ef82fb061a1e2c2a5827d0f120a841428243119a1da434a84390fa10a16186879084fb12a405087d108d22aca131c18510262b72093ca1d024e0c345d24127824e1e420e5c6350d5d049e1d784a913be2874650878b15020bec16588310796049c3fc87ed1416088c0e58439158e29644858bd908de1fcc03d845c824f028410b860d0c1214b42bb40e58596)) (q (ReplayFast.packedGroup 6 0x126c0f68bb113be293c60e8c9f09921e44028824303e607bc4668769062a15241438540816b0314071878b01421ea433580270f12002424d81ed17620914508883113be13141f6848d01be071c1e283d7016a17f42fb823d193e258c4df826b059608da135c6b30c6218bc08a834b03de24d429f423d838e0f5c52781ec816b071c1eb83c50012126c06280e30f1602843d4866b004e1e2412281ed176220c44ef86b505960bec05a8a4f03d7312c50881eb0ef627bc5058cb70ff20b3c3f840b5818a009c0718009098a0fb424d848d0d5e18bc0f686b505f602d41bd81c707ae205415b8050846f07ac43b8243196e1bec38987950d320b020f5c75f01f20c543b98771129a1c94121810d10520e0441040b5886e02d44b141c78012126c0628027048a2662074c0f9062a1dcc3b4894d11e226e4074882311a21fca074c0e705da282c51540e79052316441040c58012126c1e880c5098a2e0a062c009093607b45d8824501421ea4013878901c61e2c07c866b13be072c07380c5052603a40938a79062903a61e881ed0012126c2ba89bc81cf009c3c48009093607b45d88c4b046e327a062c245004e1e240e580e7046e0312073c59d01d20f4405087a90cd6009c3c48009093607b45d88245142220c44ef85f101ce07ac67184c1038d08de0f680a1043103a612280270f12072c004849b03da2ec4508883113be208c441887f01d207942a689d10189072e22c8b6a818b002424d81ed17620914013878901c61e2c07c8a111062277c06286e90dd605a4466810d0396206c3b7883e83970f44004849b03da2ec412280270f12038c3c580f9142220c4684882511de1c9a086c8231072223447c40c583da002424d8bb1048a009c3c480e30f16031407cc07700ea208a073c027048a002424d8c1d004e1e24004849b13be07b44188bb1048a167407380e99422208c441823710fd039e0048027093607b45d882bb0642130413d859d01421ea441889df0be203a405087a9004e1e24004849b03da2ec415d8321098209ec122866b142220c44ef80e681c702843d4866b004e1e24004849b03da2ec41228a1110620d344ef83a90be20c4c45986b504fa167413d80e307a213b4671846709821224135810d021e03e421a8c03038f03a4073c45901ce20943bd89031435039e22c813f01ce158c62989c881cf1fb407387f481d31e2422c866b1746223c42980e785aa1b9c5cb40e38012126c0f683130d6618cc317827d004e09145d88831075202844cc83d704d6122407480e301ce293c60e834b016e0aec4158436804f002424d81ed176209145088831069a277c05085f117b2071c21c8469004e0de40e5831311661ad435989010f2609f42ce86310c5e09ec15a80d1021a12245b785fd0bee14f414386950ece1da448689b9047a2e8c3a987f8847b2c2c54a87f083971e2c0e38439048a002424d81ed1062277c05087a9039609ec0f5829505060a6415c80ad196e20fc11e883885731e2c3fc87f30bda08f215bc4c912ad0a56004849b03da2ec43c8427d83da002424d86b506b628cc300839283d707b417d87188397002424d81ed17621e440e384390012126c0f68bd9048a20c44ef80a10f520bb40f5813f03961e541118a5913de1584437823d80f611ea0e5c13f05da0bec36f86b50b3a072c63741eb8012126c0f6883105da2ec405081c708722f641228a1113be1ea434f888310ea07ac42982fb0dbe1acc48087f90722088461141eb80f60bb4111824118461bec3fc80ad136620fa0e3c009093607b45ec8bb1048a284441889df075202843d48a6309da139c013837907ae13242448a3300a209ac3c5823d0d6a1acc5a6890106b617f4318862f137e07bc13d85430f220a1c17681c703d61fe211ec0090936277c0f68831176209145ec8a6309ce13241d484ed07ae1224135805109820de4050802714220b2c17d827d0f22071c441887510a6223c22a822307c6308c20e87f90bbe05cc4b441c78f1604fc11e88cd0ed2071c437887f0ac20b4a0e3cc0700f6134c0e3427d8012126c4ef81ed10622ec41228bd914c6139c26483a909da0f5c244826b00a20de450880a10f520ca40f981ef04fa20a43cd881d104a206c34c843f07c60894146858d12d21fa213ec78b05060a6441c883f0f9e2a140e3426b8626043c5fe8046848b002424d89df048a2f6423783de848b002424d81ed17621e246578009093607b45d88789048a10e43c881ed14ce0bec4f8878b048601d44a342458012126c4ef8c1b07bd02d6344843716c202d4077423987a2182a11bccef03c9081e45588c90d0a0de2004c00903db02842b541e788d21592033c6cb10c900260048549069a02842f8806703da081c2a68557101e049c4ac8be90fe61fa41e88c3d08fe277c32d8a1103ce0b2c17d83131466123c5d98a350fda1e2c09b835d044601ec12287030dc6269c1fc87f508722ed2103c00900ce07b42a482070cb622f45ae8295075d081e0338009040e12a411b85630ac20ebc14a87f0846f15244f387f907a227ba103c067001207b405082370ff2081c4f7423780ce00240f680a10ac615843f88207852a0e6c55983ae83db12944ef87e5039727bc3f885610ff1049e2a685570ff1019e00485f100ce12944ef81270aaa15344ac829310e9049e10b80090a92) (ReplayFast.packedGroup 6 0x17ac193858b001204cc50880d50902134441886b50d660de416c859d0c6214f42a4857702ae1d2c2d1818d0d2a1d9c4868b431339055e3a585a30d2a1d9c48681570f36208441487e908c6206a0abcb43100903560dd8525066228cc1978051079e0ebc00481bb0a221494198858b09ae17ac519832f00a20f3c00d81331422115c2eb89490b52332418283070c12123c25b84250856152402c879306b609ec15d80d500e6021c03e80070366055c3a581eb0f36208441487e908a20d7c09d8a9883d7282c4e3888d119a11444cd415794221d2c3cd84510d2a1da438288f102ae2082099c65d0c3e2f8200dc1bb0a4a14441988a33065e01441e785eb064e162c00482cb125a0c4c1868353003615242bb83a909ae07ac32e83e7075e0ecc099889883d70f3c22b85d700120ebc2d483050c12109421583c500b2036c508874b0b46237c34a81eb0ee6253421343cf8b720f3c30443a9803615dc2a481bb0a2214941a9830d062624b4165833114660cbc02884570bae162c26085eb064e00241d48481090e13441bc844300020014024837302fa151c31886af0bfa017401b844714220b643b1852b0b46063434a8767121a05a44604447810227d2221c3a90a92002405e8443172232e423c85fd088e27d469680d2888f023c06780490db9110e508847505b21d8c29585a3031a1a543b38773121a05a44a68447084e035c63b80a2884f1eb43d784430f65006e0dd85110a4a0d4c1868313125a0b2c1988a33065e014422b85d70bd6162c3038cd10c1616a43548059075e121c26883790a8218840be875b0356000400d8017084e27d450881230f220a0c6368ae8824720dc40d8839107e048c3d840eb875e03ac25f462b87f61da22d1c5a30f21188627d86208c3f197460845d780121ef42d9856f08be175c18341bb8d920022099c1330375115e2ba84568c331cf463283468c2719743594603807a043a2fdc575180917ce24a8c5c8bdf022c372433986720cdc0be45ed893226aa2f4c59303c112ce259823c8bcf13e42b6858b0a8e0d8c1bc45e387a60172049c0930106001a2eac5d50b1508f611e83ae8bc3133c02845dd89560eba2edc49d19c5176619f833b106a2124275822508ce17a4430459994722f522cbc5ab0ea10c762d583ae81ef03dc18e44b781ee12da25dc0f709750c7e07b831e813b03dc04e40a381ee028a024c0f7009103c607b80f081e703dc07940ef81ee03ba04fc0f7013d0426084878a821f043c3c5410b82161e2a256c4ad0f1512ae255878a893b12743c5403d807a1e2a083c1070f15021e043878a8127024c3c5410182021e2a082c1050f150be617c878a86270c4c3c5430b86161e2a03ec07d0f15020e041878a811302243c5403f807e1e2a259c4b30f1503fe07f878a868f1ae41a3434b8d720d2a2cac6b90d15135635c84d48b1b1ae42f743358d720cd226cc6b909b1162e36187a8899f133c3d4456d8bc61ea219cc3390f510cee19d87a886630cc43d4432f865e1ea219ec33d0f510cfe19f87a889a313443d4456b8bce1ea2193c3270f51153e35f87a88a9717843d4452d8bb21ea2292c5dd0f51148e35e87a88a3b1b043d44337866e1ea2288c67f0f5113de34087a888fb1a0c3d4428b851611f21fdc65507f513d62388a9e83cb19240f244f18caa3022205c663081509fe13f870a85cf113417344e58c66148a1d5c3ab0df9133614c8cd68327115463f40c58532031207ec44d01f905060a0819289970e343e344c78ca21cea262c2ef0ca5118e3388784857b02b415e4043951a010a1cdc46307350ab61568a4080cb0c3403244b18cae24da250c4730e390cb649688e484330cb410c41a78afa069a235c57108d512263368a1488ff19345a9447b8542187a22fc65b1179117603d86fe88a70fac2ca41238536048a18dc65914850a5e14b831a88870a644ee44418a3a28c221ec6630be510ee32e898e886f0acc4e5443589e620f2214c47316ad10762398aba882715bc3f3441189ea2932161c20d05850f7e24d8bb084df140413743cb8cba305a1e3c68710a10eee3318996876716a44a843b18cc60eea14fc29f051e20d21cec0d9054a12e4536895f008509d627989a304e901ae05e8bed00d50e5e00487a487271acc35885b116cd0e4622f858a871b05b444f841b06f10e2626387a883db0d3436b86d90f4a07b460a43838cba1ac2105cac30f35061e105818680df19841d5806e86c31d9c0fec90d029b1e4c00583608077012c0fe803b029a07821c0c07315d10dfe36687a486c7132c3d4434188b60b82199c30d049d0c6e03a88d0862f2564358430788861812169c3e908de126420942cf88e62002088c1110f150b1e158892e8583177c0f785408573119c26284ea856f0f543eb429589ee05244e6427d8cca0ac41e3412d825a166a137c95917a622c2135c09108de0ac44b3424585f628ec396424387a21f9c279866306c627641d7423d89421e2a11bc66507d22cfa0e3c56d13a6056e004887a816f05ec29f4069823209bc03480b681c70dac0ad40df8cf221aa062c5690fc102d632f865d0cb6206c41c88bb0895028641c883b04c21ec2013c4c5186500260f68027137e0024013c245018a009c05a84770142012c1eb8a3c801302d40628379048a02843d480270f12038c3c5866b0012))) (q (q (ReplayFast.packedGroup 6 0xcc0588577002209ec1df800902de063c30083d709c60f44103808106b626fc05380070156254c0b3831f180201f4579805081570c2c22987aa814f09ec648817300a2046463b8953061605443d581ab0cca026454687568103081c13d829f0f120204003802501ba005c0d5408184f6020406b80a7015601441bc81730a81020603f80810605063e2bb80090c16085c14e416f8aee14442c584df023a2db20b6c3bf00ce00cc00483bf0b9a004413d829d0a120556362812b908a0a0c41740e781ce1e6a06ccb0d060500ce058857704f60efc00485b70b4e00cc0a9816d042e0d6c30583d7137e0c7c060c49d075d00ce1df80b10b4e16dc019827b0aee068c0b78173035613cc004860b09be0f5c27183d100a2046408a80c10a7a18ec31786ed001e008449d8155000d03061d7837909062aaa033c625075d00ce2d385b7016200441df8217147200cc26785110b1500ce14f83af04f600242408499093a0c0c36586630f6a144c37684a101ee0dc4114895a8043182c0d583d700650046004806700220084059c6d10f2d0086578886a8023030403380b104f60efc0048217180617ac527832b064208641eb801102560dec06c848109ba1364344802101660fbc219412b8aee05d40d140d98162300c13d80670182293c1eb84eb00120c8400882190bd60efc1bd802116c211dc24c84a708120ebc095831f0b5500864e780d88023085c1df8021132a15f408381d700220c7c171812b0f55036610b827b1242068c2be86c50f8a001c14d8231105e142428185cc818303042f580b10182300c0e9821704f60efc00480d90b9a063c1c2817515fa09620c7c57d05ea300a06cc0b10182300c03383bf00120eb406c829b031e1eac1858846831f002403380d9053616441d686c507ea02c40608c0304f600244178989125e089c25c824d1196190c253832b01e609dc03840d98d8a1f12060c067077e00240608499075e036448f82ea81b311f403380b104f6169c2c785ab0b160cf419f84df09ba0d8c0288a390b3225ec0c78167044e0e72060c13700ce02c41df859d00121e6c181814b02a617343df83c70b1e28843a38169053a11f42c584c106c6141421189b680cf02c413d8009015a019c06c83030182050c0a8800700fe02a406b40d980ce02c405680d902db2c743cb40c180ce02c4247879b02da10fc325866f015a09ec004829d067a0ca415684c10e71019e058816d083602b413d83bf091e002421c84dd08de11cc3cd830306f20f8c060879900ce0a74194c47d067a0cfc0288a39005206ac2fa858a80cf1e6c09b814b02a6143c2e680670b1e0c8e23e858a86072c7418142c996ee014214ec6cb05d502c63c6827b05920a7414682990f26007e1df8009003e120c2f58a4f06560f5c362882f03621eac23783e709b213aa00fc0b10932129c23785eb149e0cac19083d7003e03cc27584d908521d3c5498a65146e0dec0bc8006816324041df80090646120426e87ab020a035c08d80b109b217aa191c009064620bc192c6c50bd50c8e1df80090a6606c43d583ad05c605fc1dd8049060a198c4808a4f06aa0bd41eb805d0a3613ac06789f2860b198c2798b3e853b0a743cb417f88fa002424182e30c4a0eec21e817f000d06c6185835b036228ca164c2c90f110bd6527832906aa0f5c2c6860a85b30f442ba83a485930a843c6425f877e123c00483f50f56120412f8a3306b5097e5d7892f0f3600241ad85090bfe0b8c06381cf935e198c1ad82170942267c2ae8007002e0e2a0dec1bd198e1ec207fc0ed175e24bc3cd879306b6085c51981b101fe06f6146828f0f5906c608e84a101120e2c12740ed8f3606c401183ad137e0c941eb84d901da13aa0d8c2b1055e0a8c13d848f001203fc063c6c50f8a211442c889500ee031c3878a5081ff0efc004849d0f260ebc2d386770d8a0c143e287ff10b222542b180c7122a2352076c2b108ee138c1df800905ea08a401183ad0b1e26fc56a87ab06ae03fc305839900b9008e1df848f05ea1c64157827b058e08a45de8009075e120424284830932127416489bf0f360c8c1ab832507ae13ac05d847701da06c40018023037a073c02e40ed81da01c42db80730d8a1ffc45388950ac61d120d8c007013a06c44fc85cc81e30bd41df89bf0592012c1eb848509b22594275825708ee129c07883af0b4e058c2d541778d8a2112084c94f0d8a1f143c78858808f182c0ab80470902120c08483d107ae138c4df81ef069605f408c84fb086229f2084c6c902ad011e02381ef02f9011e305860702ae006c00184fb02ee08ac09283af0a7a169c2d5825f05b20f441eb84e306f2014402389250f361eac185879306b6046408a827b155604241f080730cee0c1455b856108aa0d7c4c043058d8a229a16cc4bb096a0c2c314425f845613ec26f84b5124a13520abc01b0a2214940ab81eb097a182c2c5832f0902137c69c817d01aa12d20abc52502ae12f40f5c3311465055e2b785490a4a144400d858b064e0cc41978481146634e40be83af01aa28b43cd87ab096a0c2c1b1835b0f2609ec15886690a0a04ce34a8767121a097c112879481ab08ac3328621080a278200dc1bb0a2214942c58331065e28cc02883cf00362ec43fb84811819006e00d81bb0a4a14441988a33065e01441e784570bae) (ReplayFast.packedGroup 6 0x1e341fc828b0e6905562c78009077e029c2e6801f029617e41d7849d02d60274001815506b505ae4978009077e163c00f814b075e1274241879b014e1734331848f02da145c5e785230b1e05aa0b6c22d000a24bc00483bf0b1e007c0a583af093a120c3cd80a70b9a198c247825102aa05ae331816b09e60c145e78685018d05ae0f9858c82ab0b2c497814b0f36192c2c78009077e029c2e685f70ba200042ce848f0bd6152c292866d0306036466781550f190276331809d000e0524102414b8b1e04661df8b0c803f163c1df801f01af2c343cd401f877e163c00480a70b9a035c33185f70bf217d42e8823b0002167424783f50c96052c49781050f1a1eac1ad80d903e6007c24082cb09d61284234874902aa149427986c50696071c44a81190e8a01cc463838b01a624ac3ef4155846a155c0558bf70f81052e1df858f01820fd41df858f0012029c2e680d70f56046c14e817f108a1b4441a411b80120a7412d80090ba21494055823519bd035e2fc858f0bea00240438024814f029c06b810786122eba06bc0a7044e16dc06b8107012219944a081d31a01041e3cb85b7014e035c004896b0bee163c00083bf0b3a1e6c36585250cda036436888a70b7a1534240869509421da467b887a81b310e459b40d7801225ac2c78001077e167424783af093212743cd87bf15861ed443586c50a4a19b42a6833711aa21243b482df0d2e320a053c5b70b1e00041df8009014e14241d784990f3623cc3df8671158617443da886b0d8a1494277854d157214ba067c6c50a4902c63688678814f17e42c785f50ba20efc00480a703e2177c2a580cf0d8a02aa053c5f90b1e17d41df8009014e02c4067c087034502c629985b70bee163c00083bf166e00244b5843908de11a4239879b0e920a74292880f071d02ae3ff82351089029e2998009014e060414e8524814f14cc2db85f70b1e17d41df8009010e1e1c454802900a2029c12781e705fa1d2405584dd02360652055c00912d617dc2e8800109d610e419a8525050e1a543b3890d121e14bc2778ce9107d029e0488089019e004640887aa8003000413d85f50bf202c400483bf0b1e035c04381a303e200442fb80ab0b9a142405340ab84f606ac0d180090cc600940558b1f020a1eac24084eb1856149c00786630a4e0e543ef40258cc606ac5018a9b004a04c408340d7800217e42c785f5002202c413d83bf0012254c06c80d702aa149206bc1f30b1a06a4019c02902a10006008803312a602c400483bf0002036409583af093a1b14027ca2300120c9c0a8831f07ae075c475403380120efc0588001010e013c13d80331406035c29985cd0afa09ac3778855020d00ce00483bf01620004043804f006609ec10685ff0b9a198c0d388551702149c0988371075e1204250413188de33ca06bc009077e02c40008087009e00cc06b820d0bfe28e430085cd023a069c42a84a109d611bc083cb810fbd035e00483bf01620004043804f0066004413d859d1406035c2be8107163e0ebc14e879b0902162c27b86d110ca21742cf886081af00cc02780b100120efc000808704f6280c1bd80110c16068c0d584df07ae138c0f7802500a2060c08c8131075e035c217849900e61e6c3ef879705122ccc41d83fd107d021e0a985cd0295013e0008033002202c413d83bf0156020410b80090a1217342be8153199e00840f78003030500060198011016209ec1df8009075a16ac2c88001010e254c0558217020a01243d58665009e138c23084090802182c4f28007045a0954321819f0b2a01740a8410586160d6a027c0b10022021c055821712a6169c02780010b2616442d5827b077e129c2298049000e08ac0a18021026a05ac2fe819700ba291c2754087877e09ec05883ad0b4e004402785ab020a17fc2fe8087020600041b9800902da05cc26e846f053a1eac2c580890c7615e20b9c18f0f56022406e819f049d05b61df827b01620eb42d38011009e16ac08285490bfe17f4043810300020dcc004817309d605b40c7c0910cca2a3445c8c2082db0b2c1df848f0f361eac14e82ff06c6301c0b64173859615241df848f087211bc3cd87ab05fe05b608386d10f2a219424b885c820f2c8443541038012288c185816d08de1eaa043c01101620efc00480871446040c23787ab020e2c940aa815186620cbc028410384f613ac081811d02e5041605880110b4e013c2d583ad04f60efc0048151042e288c30583d709c626fc0b6831f020a035c08c817380a20554197416d86161eac048867a82a3004400480a78f2e0a240ef4087963a2c0c3c8404f84f6020402780aa810316041e88986809f11cc01788d712362f1a000c001075a0044058827b077e002402780ab004a020423784690f56021c06981190179020604080aa809f00cc05385ff00060044058827b009e060c0a8802502da068408c86f082a3000c0088183016209ec004895302a2248402881730661013e00880b104f60024027832f03de05b40b9c6c50f8a0a3c422416d800200940d0801702cf037406984690179029e0018033002202c413d80a7042e32440f78182814f0eb400880b104f60efc00480ab004a029c271846f0c161eac51c80870232034a055c29f05221ed2053c29f00121e24040c02504f610dc06e808f060500ce0b685ab075a)) (q (ReplayFast.packedGroup 6 0x1eac1854031803e0204018878d0a1224bc010800f000200241718045010d00c6010879b003e0204007800105460ac41ab8031064e054404a8d350f5a1fac3f688d5044a2aba04ac2b1054600843cd83d1001e00042478009012a1f144228087093a0ae42c48894812b00c400f83d10c160ac41518021145a1e6c040800f00020efc24780450b560ebc240849d057213ac2c58505073218ec317805d03aa22d403980858cda1a543b38769121a23c44dd80a0808b28b42478793038a1e52018c2a30042007c04083d1001e000400480ed014e0ae404a4021803e02040078001001212642af803100420a8c022808506c6029c04ac6c5010f167445385bd108a25ac587825d0e8d0216236871c808b007c007803100420ac4151854908da157c24c808107a2002427584c1023a136419380450f5a1ffc3f587f50fda191c023c22501f90116253849900020efc2ce848f00120c744d8896b008a010e3e288a7112a1134585403188da02041e8860b14662ed41be8d2700610086497846d0abe129c00f808107a2003c000848f0012152428484eb136213043c680210bd605441b1880712d6010c022c045107e2fdc3084045838a1ecc351884e80871f1442286a31129009629982b1077e002410b8105004a1eac5948102804b00241d682e3010e15f4012402380121e9a010c0090ff5003e1df859d001200343cd8021001e15bc2bb8023008a0eb42d587ab06162ebc0214045877e0ebc006879b0042003c2b78009077e173429980230b3a041c00081770cee152424e86c50f8a229c43d831500ee1da4478819280470efc03385110042003c2bb85ff001a0efc00483ad0bce1eac0ab826902090086006801f077e00241e885750c160844010839b05c61eac18580ff03d500862ba801f001a1e6c1df848f0012169c279806710c6008c12183af0906127418280c6801f0084006801f077e003c15180450b4e198c279806701da1a1429f83af090618840234045801e0ac41518021001a007c0048a2d008a182c1e283d702a205dc33b86c50f8a1ffc50f887a80d31d7c22a87b6808b0d5c0074043808a1e4a007c021001a1e6c00f83bf0b3a0024007860b0422086c02182e30f560c2c5d7879302a2011636287ff114e118c43d4043803e003c3058211004200341df80090b4e198c27980430dda24ec00c800313e60954470863b0a7d010e1df801f0b4e003c3058a3300420034004815d0292010c0d887ab0902073c0038249049a03aa021c5a7077e002406084f30cc61eac04e8481179e13ac3428476801f24bc010800d0f360efc24780090c02137c1eb84e3020a14241ad87ab05c6054452783ad0906198c279800f0a3e05740a48249049a001c3218b4112521a14644400f89e6198c376893b001e006406e8255018e01a45554021801a007c1df8009055e085c04081050f560eb428480870b9a00940d586630dda003c010400d803e01141168085001a025415782170102010c271860a812b003408c8045045a164433283eb0c86249404285ab0b4e007c0b1809504aa095c2a0835904720de2006c119008a08b42c8866507d6190c2888925001a16ac2d385490aea15dc13e80ce808b003408c85ab0b4e011431d86390d0a144404c80ab0a9215d4067846f0da5033e0048177014e0024000859d0d8a1f144538895123a25ac09d8c5301f9026633282af13da001c04c8cb281570114342801f012a15041bc83d108da182c275811d14650256006853b012a0b040be40958a761444342863b001a04642c985a70cca007c00181250062025427184090c16095c1ac8254812b18e431d86650012324c369807301e202540bb40a78d8a1ffa04ac1090f1900c624c83d108da025427580310745011600681190b22169c3328499003e0efc02280a70a7e02ac1e8808108da13ac02380950006188420182d9006313d401840ab8cca0de423083e70c42001c04c87571172011c1578a08808f238402340a7808a003408c85910b56169c33280010b3a00242a485750aee14dc1bc85e708c227ec1f388e302ee08ac33b8007013210541ae86c50f8a1ffc453887b02760e9c0704045801a046445688730aee07bc0be8d3901a9004e4b5894f0d29003608c85910cca007c15182270d0e2cfc492840508060fac200881704aa001c006801305b20de445685ff0bfa263200fc58f163e163c1df83af0f361274053801f008a0ac415782a3069a17dc2e880010b3a123c067866d0156116403b811b0fd6155c46a87450ed220ec47884c705720fe42db86ac823708d43c640ab97e208d43d840a7803e011415882af054617dc2c785d100020efc00487c5075e211405587ff0932127433885250f3603b406c80770c960ae443d874d05161dca022c01f0ba2002402282a70566029c43580ab0d961492053c045003e0acc15386d1023620d2022c58f077e00241d784990166037a00fc009003e052c08f80df0002007c0a5879b023e0efc2c783af093a1204053804508b205aa022c00902aa01140b5c6d10f690116292866d0a96163c00485f70b3a011403b84c70ed22354513855710ba1fbc04385d916a905563c4804505d5047e0f981550b1e00241df80a70b9a007c0a585f9075e12740b5809d02ba120c3cd86630bee123c2c680d9060a1bb4362835d001e05dc3e2811f00ee) (ReplayFast.packedGroup 6 0x52e2cb814a82db116409e856309a61dcc48c894d0b3a13320b5c36309cd055e0f6879682ab04f42b1864906be1154294867314b1053628885e68297084c1d7414388ae054200fc3d10bf6007c2764127899e1282092c2170aee013a08fc35b023b0cc43bf411b8cba187c18b40038006070447d41198936009a06fc0df0221033602b80cc821311cc53b880a808b0114276410788e2201a081c2b1061603fe0f5835a81fb147467140f199c6007c30440ed8ba208d4292404f8a4a013c30540eb842a0542070c1c3096d037e0418ce3022e043a021c469008503660a883270bd6086c1eb881d1036338c276822506c6147423788250c161ebc2a480fc81af05441aa80d587aa1822057c469099e02ba067c0310b8d031e2f481d8818314442b6812d0a8d02c6279851117de172c2b680ab8a7a003c1bc40a780162ad2050c003184a2f2c377409d8456050c12b40958ab61e92043c40d0ba5011601884eb0c12120426c851c80870d8c275403180121e9c00fc6c50001004e0a687908003002400680130902126425080b10002003400984810942127424c8009003e14941e882b909d610e43cd87a70cda032c41287af0043189c1304013969e0006007800d0002004c24084990c4a19b401880210f36192c21f838f0f360f4400485570942037c36887ef0f6a17642cc4021801a004c24c848100620c8c1e8800901020084198815109d628cc20e860b057615242bd839906b601140eb805c8063002444a887f006221840658042806300243a140138012004c44a8095077e004c1d785ab0062223c0048895001a000424780810fea158c26280438042209200ac4cf1465004e018800d07a22cc4009860b03d600341e8860b03ea16ac004896b0002167400a80870086229c055886a808700042ce848f0aae154402182e910c9021e00683d10c1607d42c880090a2214fc2c581e309ba133c028805705b20d7404385630141021e2d580010b3a002404388a70276061a043c1850b2216ac004800d00020efc2ce848f00860bbc17481b9010e207a021c1850da2219413386db0de90056004801502de031a00ac00d000200241be80150322031a00ac66f001225ac1e880c70b32133c191833b09d610e4236879b0f7e037c47983e309de153434a876709fe1e52009cb310b560024018800d000216742ba85810026005428381fb0da2010a00ac013001a15d41be85810bfe152459885ab001200c44b583d100020efc2ce8473013a029c06380c106460cf4267805117422a0c00a8048818f337c3ff40c192d61e845b98747121e02ac5b18834815704ec0fb8ae4814f13bc050ccdd114d02763378001094e1e6c21f838e802700342ba837d0b0217fc2a48b310b56002401883bf00260114239809d099e11cc1e88151065e2a0c5d083bd002a012425340458f22282c2f58327057632dc1ad82cb063e2b1c25381cb087e1ee2009c021001b00342d383bf075e029c32583f5008a00342db80010b3a123c0048481093a18942c58323001e19b431b862f0f4e0bcc0558013106e21c41f180a10f021df44a6872f12de0c6c1fb869510420d742a48bd7101d028635286970da20282055c66d1626289a053c3bf001a169c06b4045801a169c2db8001077e00242f8801f0a4a011405380d6808b21ec137882f093a0bb402240a78a4a007c00687990b4e00041df83af144e1da422a849d08ba1e42006c7a1001a0a1c2b089ef0a4a05bc3f8400d801a1e62009c3bf10de10fc438800f0b1e17dc06c400d801200344b5801308aa1e6a04ec4eb009f0f5c0a840138002167424780130d2a1da4027835f0f35013e2ce848f178a1e6a009c61b0c3a1e6c1af84f0801b00244b58001077e126400989ef001a21ec1d785bd114e163c09d800f112a19bc2248c38801f0d8c27b858a801b004c4f784a7091e0274179800d001e0dec04c888f0da218440278860801f00241df85cd0b1e25ac000859d091e14442c5836310da223c5a48825001e02563688860801b002404e84a705e6004c4f7896b0002123c3378095014e13144d487690da21a54224885d001a2082053c009013a123c0008013094e0bcc04a89ef10ea11243688865001a17ac1938263105102564b5859d014e025443a40a78b3a184458586d10d2e1124050c0a70f29027624c83bf0639004e24c85bd094e00244b58001077e167424785cd0b1e004c45387f910ea0bcc0b7837b0132223c04ac8dd0ed21b443bc88650d4a013e34b8025864e1e52009c009077e17342c784a712d600042ce848f013a008c179804f012a0dec3368287013221843fa80a1104a0c9c012884f00261a5c38340a1827e2d22027c4a700120efc2e6858f00460bcc04e804f02de1fc43f78449001a17ac3f48a6f0fd5013e337841b05e600244b58001091e0a1c05088dd002621743f88025009d02862ce87670ed205a43bc86a50c461a5c3ca80a1014f0c9c42e40a18cde1124210409d8012305204cc36309ee1f2204ac16f0a221fd41b1858a810f0f4411485750a22182c2c5853f03c6137419c821d0006015c16c83750cca100c44c4045891e126424e888900f6285a018c5a716610086010879b07a2007c018857b0c16086c519835706aa054408e84eb08ce097c07f40318042007c040800f008a049c0184045877e00240838baf05c6)))) (q (q (q (ReplayFast.packedGroup 6 0x13c2e4858f001e1d243fa862b11a9013e3988b66808b00040ab83270f42011402780d9023211a40078b9f00d606c206cc04502ae0ac40008009012a0d4c533832701b204060c6883305aa206a06cc15702a2013c20e800100120ac404a835314ce0c9c13d87a101b21e52044cacb0b91013e022815705620004004809506a6299c0a8832704f61e841b1854f0a3a0224256879505b6013c0c6408980121e843598631023a160c035c64904f60024035839704f62f9c28a898a80d7215c5f387ec808b055c1588001001202541a98a6706ae0544193827b0f4201143ca806b083a0224080811909ee11a4007816b173e13ac02a81050c661a9c21681dd06f614e40a641058e620eba080ca6700120362044c0891072206c41b82d702a903663a586490f36325c06c8b890d29036664b86950ace24f2035ca6706c60e2403588391116315416e4095812a1e82035ca67009f1e6c3ca82250e9619243ce843f11cd0116256807c800300043d3404191d6338c15e83c1009100a61c081e6803f156c02787a480031e84327801f02ae0c9c19881510406000403580290b4a0bcc36687a5024a013c1eb80f10cda13bc67185d1091e1e5434b86a5120e1dda014c06b0002055c0a8801f0662080c19785eb064e1e84327837f024a013c1eb80f10cda13ac67185230a5a10e401882930c1a0364607850905962c7c014846912a604cc0914029981e080c0228029007e2c94333804103a20ebc0d084830e66060a06cc03105261e84327827b055e0ad41a98795033a1a541d5869705be076c3b381ad075e1c4c15f8499044a048a035c00102ae054400f833104061b343d283d701e2338c2ed852d0bb900060ab8151003e0cc410185eb064e1e8432783630a3a000403586cd0f4a013c1eb8609018e1e243ce8795008e1e4a063c203164a0af41e1804880d7055c0a883310d9a052c3d2404584060dfc23b83d7008900fe23780848003055c0a8801f018e303c2f583630a3a0cc410187a1020a0c3c0008c9f007e129c0358081887230c448e406b8b4a193c36687a5024a036409f80fa807f02fc10186cd0f4a0f5c0408477008900060ab8151003e031c607830f0662080c082851d0a9e0d8c2f587a10c9e1b343d2812507ae02043048045000200fc23780d913821ec201fc30f0406199c23b8b25007e04042e68beb0b2201aa067c7bb0e3e20940c38085050604fc43884391261031e0ab85eb06c61d2428e8151003e0cc410183270f42193c13d82af056a045c063879505be1b343d28167009e0f5c04086090d2a011423b80010ee603644a68cb718d5031e3d08157003e0d4c15a82af0bd60d8c28e838902a20cc410183270c9e031c36687a50f2604941eb80810c1227040228477019e0362063c03d00c2137c255805d0336031a030c03d0c0601840884117856a0abc2f5851d0f621ebc36687a5024a270408b40df8a960202042c2b51601007e3d3801f0f19013e2a4854d009d007e00f80850f42055c36682a10b4a0cc40a880df038e2c2c3d283d70a4a28cc07840df866217ac19386cd0ac619241b180df1466215c42180471125037e2f583630e92147419886cd054204ec2b185a50c92059c585869518a61d9c3b98769121a1be44dc8bdd01be050c0c48ce9106d037e4218ac1112502163c68157003e1b342f582a10f42158c05f864902ae0c9c19881510efe06ac06f81cf10860f5c0a581c701e213ac6718525091e00c4068860d0f36161403b84670109052e1eb83890a3a052a0e7c15106621dfc15085630c9219c40e781c717e5073e33882a10ac619241b18bf302cf10e4226891d11260f4402240df82ae1dfc187803d0f26059c3d280ed07ae1d4400080de83570544198877f064e0a842b180bf047604f465b82bb06b60b2c1878ac7035611340e383631075031e06383ae838f10e455d891c838317ac3d84163887213b427383d106c6253a044c5eb0fd5007e00f808881a3210c2968b1e8113055c2f58792803f1e9c3c6808901a21e243d0828d02ae05440e0825b003e11bc36681c3105a09f40b141c3866228cc0d1401f851a158c0a882f3027616943cd849508c626a43668acf0f321c24239841d14c2147400f87a4811303443c487a1051a055c0e083310b4a096c04486cd105a28cc0d1846f08e61e6c2318820838304ec0cac25b032a25b2068c7a702ae03440dc87ad0d9a1f0c076811784220cc408b815083730c24158811e81a303443c641a38662068c0a840d18f42034412d85a3047e1e420d8c56d075d06ae193833102a21dfc0b38be30961068e1eb8b7706c601120b3c167105904761e9867c81a3055c1a680d103462fc408e810483470cc40a8877f0d9a1e940b3c0ed022f0f5c109859701e20e241d740d182ae1e34366830f04b60c9c19881510efe0d6c15d807d093a12ac3d280ed07ae165c1d7407d807a0444301807d01a2045c273416388de2b5c025810713f602f2084c46102d5033610f872681130c2c04482b1049e04140848163071603340b3419f80ae15620cbc211154d05de44d85c50b6205da0cac1fd0df505de1d7838902ed064e004819192261e920c7c38919c5061e017847315fe1f4a0c0c20b0f2d05fe1d7852d0c0905f609f82d082ef129423784e68047008c3d2417388fa162c20e856b067e01420b7c52d001d) (ReplayFast.packedGroup 6 0x11c02dc5450001011e00180810562016c3d0865f061a17ac07f806b008e022404e8a2d0f4a1e4c1468be6813b000c1868bb10cbe0ac4000809111d21a3c19986410b160e2c45c846504f10226040878d008f000c18682b101fe011c030408180b6000c00087a101021b54348808902760a64367887b08b6297426940898f4a022436787fe81131a443cc845b015a288c1658a6f1109020600086d50006016c00087a1011206142c28081104220b422d85eb0b46206c0cc8b0b01da208c2ce843b060d020600180810bd6027a040c7a500060c4c14c8185017e240404040898f22000c3d0800100b61534038879908b631341a684fc80e301843c6405b80021b54044800300021e8404e8071027602ec02d86cf1161016e163805b0bd6211405a883280b7016c1468649161e1d1c3ca8225167102ee158830d0bd602ec07f884281771fdc2ce828d01f611443cd810702a101c6038878c816b0b6c24988be813b000c08187a48113000436a8003011202742f5809f0f21029619881511466035204fc2ed0f261e8449189ad0df502760018071011217ac00187a50fd20bb43d0854d00021fac4e08c4d09d21ffc228859d0f36197465c843b0d620ebc29680d68113000436a87a5000601c405f85eb00021e842d180890d22153432484ef027e25543c989c10ffe2ce437986fb0e8e297c49181c916e502262d180030cda1e842a6864900020c4c3c980810fd2029409d80ed0f36114407d89d50b3a07d430483d502a1020600183130f261a7c00087a112aa02042288445111a183c509879b0b3a0e0a040c13f0cda1534324869518be09fc16a83270fd901c60008071112d011e00182b50002197c18681e914f625cc0234079815a0212038c7a1000600bc15a80ad09de085c2c08a03035204dc2a586070b3a153433689111441018618980eb1699016e2d287a680af281c0d44055813a2e32029c07902d9013e29283e50b15011e66c86b101c21aca022c525140100ee228807b0922330c053401f882e03d40854003975200060ab8001003e01142528003007617ac0848043061a327c3d082fb0f2a24b416580090f4a054432480950102015200fc1570002000c01d85eb008a010c18687a113ae00243d28043125a0bec18682cb02a20d5400f8c9f013d007e64f801e808b00ec00180010012055c3c480ad008a11bc44d84a509da0edc27384cf06c6061c04283dc808b055c3d08001000600ec0048095008a0a140214041815a021427184dd00810116197815106621e2436f8043061a0c4c3ca8a73059600243d2804502320d8c23481e7001e2e7c0398071075d01162d080ad010a061c0678439189a20e40be88368087303c0a8403b8f4200040ab803b05f60c341898795125a0b2c00180090bd60cc40a88649012a1d2c2d18043008a0d8c0e386950ece1dcc486894d0b9e1fa44da881a808b002404a87a10c92011444d84a50b3a02043b1804703ca206a021c30d0b460bec49682cb0f12010c08c836308d2003c20e84eb173e05ac2e88059094a037410083af00e615b43e582350fd1010e3c4804308de12941e584ed017a016406d4043861a168c49682cb0012010c3d287e90fe61fd421f850c80870bec18683130f2a24b408082250f12168c165813b008604743cd879114b2055449e40438202123c3cd879d10061e4201dc003000200240ab87a114ce17ac19881510076197c3fb8bb10f360d6c2ce848f095a083c035800f012a1d2402181bd001e19540cf843909ba162c31d851104a213bc09b850b10d21d1a021c7490cbe010c3c4850500ee23543a2876907f61fd2021c74900ae19544d0819f017a10e406986950f1a01cc315403b82ae17ac2d1815700020c9c0a8800306b6016c029803b041e1e843ca82db0bd6299c00480950e96010c0228363001e071c275806b08ce02d40748c4d0b4220b2022c9d70396040402387628087016c3c4804300021e24004809502ae083c3d080030202013c0cf403b895a0444529810e8007055c1a98157008a0abc0008a6713ae000c15a8789055209ec00487a1064e0d5c03086b5003e0d8c0078ce30b1e022200fc0090f4a168400f874b03961a543b9894d017600ec40e40bb87fe0794427406182ae05441ab8327008a0abc0008a6713ae000c15a8789055200243d2827b0f4212b43ca82db00c2027e1b181c70a1a1e42038c1610ad9018600f81cb00ab143401dc81b008e2092001c00102ae011415a878905520abc13d80090f4224b453389d700760d8c193833102a20cbc03086b509ce338c2ce85b10872119c02a88a1000601c43ca80f90e961a543b98769129a23c44dc85cf01cd01c63018b15022101861938209056a1e2415482af04f600241a684ad093612a43ca8105003e1d2c1738695192e02d201dc92d14ce0ad415482af064e0cc40a880bb00c2027c08b80d9056a24b453382af064e0544030809f05520cc405d849b01e62d9c1c985b10c6a18cc01d80710282001a08bc15106620c9c49683890a3a03cc08b888b0d69045e49684a9020a18d431986a700e200ec5b381b3000d0186256806101b3139c5358ce2808b055c2f5804480d71ac466c858f0b91013e21c8c4d0f21011613d80010012055c3d0835314ce0254022878905760e5c32f87f717621e6c66c8975091e12b422c80770e8a)) (q (ReplayFast.packedGroup 6 0x34c033816f06f1026e12f837e812f1a4c09b8194807301b436787fb06fe073c3128038809b0134595406d816601b436787fb012e01341bf409783aa078c092809a80db036411d837e80ab01b40774039829e077c06c81b501f6061c2b6812d0075007e3d289d315f5007602a879101421e9c06c801d0122079c680811104dd0076362801d03be089c00f811102f200e434386cf012e15b44928258812f089c0bc81df022204d400f868701b20ebc0c384a3098609642b58337037d012e152820e80730d14083401f83be08da00ec6c512be02fc367801d022e09ba00ec01d044e036412b833701ed007604b81bb04e2046c1f58c270336040c0ef82270d0e025c253823f01b21f8c1bc81bb04aa00740b5820b0ada09a42a3401d8206036400e80390096007a05fc227017e1a1c0ef815901861b3c0588107027607f40a24107830e0ebc083814284e3077c06c809705fe2cfc3a083eb033508fe06c81d7047e0834137cc27023502863d3832500a90006050800084d7175c00042679702000208dc305000102f605e811a84c709ac000406f80de0002130c2e50001097e2af8000848b091400040e381c6000212ec26f0001096e3b0800084b309d40004243871a000211fc295000108f63ee800084772104000423989160002114c391000101960328000843f102c000421d8882000210dc6170001053e0a7800084332e14000415982b200020dbc1b700010856188800084271d740004147828e0002107c4cb0001083621a800084171bb40004209880e0002103ca050001081647f800083fb139400041fb96ea00020d3c1a7000107de3b5800083eb11ac00041f3882600020f8c855000107be42d800083d7104400041e993b600020f3c3bb00010796522800083c715cc00041df89e600020eec55d0001076e22f800083b3209c00041d78ae200020eac80d0001074e687800083a3202400041cf8ade00020e4cc450001071e396800083770ec400041b5868600020d9c2c3000106b634e80008357106400041a9879200020d2c79f0001067e6058000833b2294000419b92c200020ccc93b000106364e18000831325f400041878faa0002097c12f000105f65e9800082db0d24000416b954200020b3c9af000105861cf800082bb2e1c000415b95c200020abcbfb000105564ef800082a7260c0004149817a2e8a0a2caa50001050e3ba800082832a8c000413f834a000209ec5a7000104ee2d78000826716b400041318a320002091c51b0001047e0a28000822f0574000411182920002087c57b0001042e1b58000821316d400041078b860002082c5bf0001040e1b7800081f7148400040f58b6e0002079c57d000103ae2d9800081d3054c00040e78cc60002070c65b000103761b3800081b715fc00040d98cc2000202ac7a700aa02ca06bc0010122227202ac0010f22015427986610d8a14443c482b10d9e04c40ae8149157e309c124864281ab00041858abe819f2afc000405580aa1e9a05fc0010a2213cc330856f0a4a14f4471864306f20fac0da40b1800219841c4849907d20da204dc00109e619840584055817e1e4436280d501ae015436880010d9e268c48e8647053e20d442e86710e9a1dcc37c85e5000213cc3308b270ade01bc5d9806680ab1b3c3c68001134613cc330857302a6033c293837906da026c07b8055010e042206bc00110ce339a061c00102b2144427986610ae606942e080c3075e0fa45e7843d000d03560008661012e1b3c25389a30fc60de41bf80d380021444279856f00de22b403340cf8002144427986610ae6054c35b85270a7a0db4292856d0b95015600084f30cc215cc0d2815300a902fe05f86cd030a1b1402687a48137000427986610452238a026c00109e615bc288852502a214fc29e858b009a086c22b8d3906f2134404d40bf8d9a02fa058c52706da02c205fc0010f4a13cc3fe806f0d8a144429281510a7a086c22784570b160de42d384d1075d02f62808000817709ec2d18a73025502d636387a4814b0e5c417409f8fd220bc4c98a72812b0a8414687b08113056c43c402383da207a009c6c50045000600086c7002501c6153822704e229940bc88c280b70bec3094053894e306a023c30d0f4d004e00086c50f4a00040dd87a680070c3c08f400180061b3c000400380061e9c0238001138a225a001c01300061e9a01dc51109f215b429f4003808e0cb400140138f4e004c00185eb0002000c4eb87a1013e0202009c0130f22016c001804700a600044eb87a10ac604f401d879a80b7000c023878d056a29ca029c1ff04f629cc2d140138f4e016c009879b0f421e4404480530f11016e00086d50006016c00d87a480b7004c00088970006011c0ff81850b7608443c980ed00b6181a009c00313ae000403880a50036025446f85eb0e96254c34a8767121a004a052c00100e2000c4eb80a50f4102b611e86b2814b17ac04fc54d0cda13bc46f895317fe1a52038c0710005016e0528584808f011c02d409d8fe602b441c408985361e22023c0010006011c040c01b112d01ae03085eb0b45011e0008545000601ac3d08001008e225c33686490bd61fdc2ce8bb10b52020458789b90ed211ec3d888f7051a237c58540818f1a085c3d1406b8f42011c00087910cda153432484ef0f120a6c5ff834e808f) (ReplayFast.packedGroup 6 0x43c0b18b51002a13aa00ec5450f220c9400e402386fe007e087806e803b0d3400e82ef0046032c36687a507a2007c67184ed0f5a1fac2608467134a1fd200fc34d01960a4c1e8801e8047008c3f9805306fd008e1bf829307a200c400fc13d0212338c1d786c507110076187837f032e03d4149401b81b6008a00cc02d0d0e00740ef804f01c200640328227003e018c05a82a703ce02e4180801b01260dc4022802b01c2089c15380b90d0e066c126812316120154357853509ba162a015c0e100e20a9c08d801d1a022a6c46183f30cea032404b401b844e0a9c05c801b0056066c1268b0902f6231c1a3402b854e089c34381df1a0201ec461401f805a006400d804f02360f8411380e100ca1a1c00e81df03ae083400f802b072e01141ae804b054e11cc0fa805500fe0fcc0cd8007012e27a403dc1790c310156680826d0152066a025c01d0f361e240b280ad08b201dc2b489810cd619bc4db81d106ee0d8c2338273085d01160e48189011a066a015c04f0d921b54022401f809e00645cc80551735006e05b804a8033006c00c801f009d006e00d8019005a02d405b804f01c200740eb80bd0f2e1b64365847303ea02ac04b817307e6133c49c822f00a2001c1e9810b0749006e00c802d009e006c00fc26b0321006e10c80e10d0e077c0f281d901c6051c4ae800704120fc41d787970d9615b40db81cd0b35006601680b5016e0074027801b017e0c8400c81ff0f2217ac176801f15ea00ac111878d053204e436388af14b100ae03d884b0fda14a414c894b0ee5006615580b7003a075c10a80bd018211cc527802b07a60b3c1d280190145030636485ea816b00740c0802d009e17ac00d80b4817f018402740bd81c21a1c119815f041207641f88152817326840cd825081072e4c0418b8a8097089c073868702ea012c0dd82a503a202e2033c22701ce0a8c18580668107020c0cd40b7848600bc0f740ad82e21eb2055c68703be15ac05b40a187121274273402d80c6013c0168397010a244a04bc49b0712139a046c0e1179e054a042c30d07be024c01dc205075d00b6031804f0326018c0278085003a085401685a300760914046802d0b4601cc10a8791012e0d940474097842a01cc1768cb7005a024c004801d0fe6221c43780c503f211243c4887f023206c4007409381c204145ce403b80c6013c042802d01c2075c0f28151065e0f4c01d8d3903b2054c24d818e807714440ef803b0a7e0ebc28e8350805b01cc10a851101c200740ef81e303b60cc40a88203005a024c0cf8133075e126c1c486b306a606b400383f11a7a0822016c1e9009200b42f14093823e056a047c2ed0635023640d812f040102160318039009d017e02f80a28103126c0a9407381c212b418986b2809f1e9c03187fb009e0dfa033c1670126094a011c30b0045013e29281cf009e0f440d481f300cd01be1e8821101ea1832027c51103be149405540458a22077c3d28045009e0552031c063175101b608b800680470abc073814102ae059c011406381021512030c0e1062633640708313040a02b202ac2050965009e4cf8167000e0ac408b808d0665008e116815d000d00760118027003a018c130401d8d0e007406c83e9093e24e4104823300c2001a013c023003a0154013805a80c70214011826b112d0186047825a804f009c5d44055812e008a013c023003a009c02a805b88de018c13040558046009c288801d00da018402a80d701220c3447482b104560de4127821d00b50156011806f0036009c288806d00c20c9c06c83f503be168c02a888d196e021400f837900e6041409983af07d2127c20781310a86188402d4073804603640ef8072810b008c00e80dd08e2075c0f281eb079a0eba02ac055004501ce3578cb9018223d2030c023003601bc00e81df0452078c09f806103b601241ec88eb02a101b60118027003a03640ef846511c601b4039810502660ebc24f84d1127e17bc52a833101dd01ce037802301b2077c3578cb90d6212bc1d7856d13ee166a036c327004f008c00d801d01b2028436484a508de01b446d8a6704c213b401382cb0bda0f341238073010a168c573864d196e090437d86c7121a1c5442140b1861a033a050c02305f61b24533406f80460864103801d00de09ac44b817680df008c10c820704d602d2011c7fb0a8a008c3d3403b829a075c01d402386fe073c011400b80160a0c4698d0680c70e2424c84e680b7077c2a18bdb0a79015636a80bc8047097c037401d83da1e5c01185eb0039008e00e87fb04721e243358055004607b4485864d0f2e006c36484a500da299c48e801f038e0c4c34a8773129a0a5c2e787ec804700743fd81df0d92226c082813300b60ebc11b802280b7036403286c70291015606c805502da08c40bc8147068a0e8449c405583be08641098687184e001c1198208803b028428881df017e00742528a671136041409981ed0f2e016c18983af071202c452a811500a9007636a801d0a22018c13587a4817b006c416830d0179018e06e820703aa09741f489f50412005c094824b13c6018a061c32710b102fe00e87a681431fec04bc6c9007101b610381f703ca013609983ae8073002405a401d8d3e00743fd80390d9e01b404b81ed106a028402640b381e61e92050c1e301360dfc037c1df00de))) (q (q (ReplayFast.packedGroup 6 0x2c01f883b013a1a8446e40298032193415a866d0052245c03c402180320ad460782cb0c9a0004039887b108a00a4451826511b900360c280110026005c00180090be20d344178319001a027a00ac05b1421003600c8073005a091415a803300020cc40a8832f06aa002c02b80410d5e054c4628123071200162c581a10c72060c246800501dd002e00c809306f602641b184f708d2159427385d50d360054043818c8013000404480a5001a19342d1800b0042211400488428043006411a85d1003a003c44a80091125002e3d280090ffd000e00880170026136c366802b000200342d1800305de002c41b87eb004220ec224895505c1008600c85a300020dec04c83270401002e015800d0b46000c3c682210272002a001c01900020034407837b00060cc40a8877f005e210c0a583d7004203c2017c01906621dfc00182f100020034407802f0ea624343b380a70872070c3d2402f8032003400087a50fe2068c162846f0fe50086421854b004220ec2f9883908de0344273402188d202bc1644003801a1a7c1a68003061e1e4c193815100fa032c25388870fe629c4010400d816600343d2402b8d9a0004410882d0036168c00e882508d2070a00ec0190aaa23742248112803702cc0064017802e004c2f540178032004400b87890002004c011866d12a6007400d8553005600bc32680750d2a1dcc4a685cf1a1220cc1228844805f254c00880170f1220bc01780191036004400b882f048a2074112800112a6004c011866d06f618545088099104a108439f8711158100be00c881b048a2074112800110422abc244402b803200744a980170f1200040098215128620bc43d84890ee625342e780c28037006400e89530022005c3c480010026008c3368089014a00ac2aa864d00ea1e9400d869500121dcc422894d1a110076008801700e61e9a00bc0130bd6254c00880130f22136c00b80190002008c336801c804700641bd894f0132008a006c217000205441eb823d0c16003407e402b803200040088789123a155c0178031014a19340158296806300440178789000202240c28073105e22c4166885905f21c6419082ba805f00040c2821511620844017830f032e0cac52783d7007a01740ce8036805f00642ab8215105e00043c4891d1286029c3b9894d030a173c17b88590642065a009c6c70025008e48e80690f71004e0088012803700643d280090c9a19b4000887b0f8a1ffc2aa829b0e4606941c381b280231b5436485eb0f4a1514011801b00220854070800101d6107c35882cb0f2232dc017883706821faa017c0e101d6107c65b86b10596000410a802f06821e32017c64d0e2e1fc2011c6c90bd600642a286c901c208543d280eb0d620b2c20f800115b619b44a987910c9a32dc011880f158e1a5409c8c610ee61eb44a680e48047006407080eb0d62107c0aa8061000202cc10b86070a5a008c41b87b1106623dc2aa844b1071008e00c864d0596000401187b711ee0b143dc40238c9a0b2c03a81210501008600c8221061e03d410881510ea600f4384853103c100762aa83610d29004613d80110b45006e15a8010802f00043cc4011803200043d280b301d6055410b860d076a0f6a000c0110036024c0178000802b005c0514001803600440008819072d000600c866d00360084508801d002201cc10a8015004601141cb85530f220bb40008245003e04040478701119a1b843b48695087e23f43fa401f8032154c41c8221003e1fca000c019003a006c239802100220004039401d8022006c049801d005f0c341ef803a803b00742f58023803600e4008401d803219b4008801b0f1201cc01080f914220854004895300721e942a98023062a1d9c3b9876912de05a44a688f1021a011400e881b025e0b74120848f038e32da00ec01900e608546848245103a20940d7801c805b038435980810d61008e0108439005a072a010c011012607dc026889a8037004436486d50f4a03ac087801a803f23f437b847e802300443d3401d87c60332008c01f0d8a007436680108003036c15a8000802300640258010802b006413d84730b46036c000c02f11ae000402f401186fa1e942a28473002a2f641e8810f14b6004200fc01d0d8a1b3400c87a500960df400f80210bd606f2010c0190f4a012c1be801f0046043c2a283d10cda1e6c32880210f5a155c34a87730df2070400c855701da062c30540218032012c00a879b092a01dc01085570e8a1e72010c019002a1e6c3d2804b06fa007c011866d00421fd200fc545052600c42a283d1003e005406f829302c204240248ce307721782025c545008b119c016c36315760542011c505177d00762a2809a80370adc0a84015802a03543d380190a8a0054239834d0036008c00e86c5014200b43c882ef0d9a032c08e84e706c6133c4498051087e0cf43ed8842805b2f641e8810f024e2a5a00ec02d0eca2f641e8810f0d8a0072016c4730116129c0e940238a8a008a00dc37f069a097c5ec83d1093a2e9c67840158a8a00543d3830b01ce020c00d837f00320f440878793046a1744302860b006228cc67184c902f9006e033801b0f1900762558031093a05fa00ac7a70a8a007401180150f2100ae4668769014d0056192801902720bbc3668557030a255456384390d8a02843d2843907a2) (ReplayFast.packedGroup 4 0x59c2c3806d03b9005600182b101ce0004048826308de21f41698111022e033c01a8059184e092427584150a9e06aa009c00f10890046001800b01621512003c0070012000c3c680470025001e003800b8006002c04280110f4d004e00182af0085002e00886d5001500463c986cd0032191c33680090002004404a85570d9e008c34a8767121a23640048024802300243d286cf00361e32007c30d004d002636387a50d8a0022005c7a50013000c0fd87a6800f1b3400c800305621e340f880e901ce00043d280b3034e099c0cc80070122086c115821e800b0d8c27b846909ce2e7c56687aa8007004c2f580190022005c009800106f6000c00485f1000a168c2c3800b003e005404c836309ee11a42168b9f0c7a18cc1f683af033e163c007401f8002004400980170006001400585a3108a0854097824500b6080200ac0190c9a0004110800d042a01cc176805b003e0b1443887f1087e0312006c87b003a2252005c0190b462084417881b0fd208d42e8800f104a005400e4005803200440098017000600242f88001056a00cc006832706620544197820300ae008409580bb00d60384049800b00f201043578133018e231409183af09c20012010c019056a054460782cb064e32dc197864d030a00242a985f1000200840148845106e)) (q (ReplayFast.packedGroup 2 0x39c00582b1002e004c001800b0562039c0078019000e0a3400480110006002c0c280150f36192c00b800106f60354002800c802f0024008800b000e1e4c00c8003030a00543cd801706161254000837b0d3e00141468647064e06e42ab8799003a071442740178032061400a80030562039c000899f01fe) (ReplayFast.packedGroup 0 0xf6879700021e9c0028085000500063628000800b1b24000c5eb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447005 : (runProg 6 (evenMask 217) (s2447005,get4 s2447005 0) p2447005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h64 h80 h95 h124 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2447005 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1212,Z2144,Z2901⟩,⟨⟨Z470,Z4133,Z470,Z470⟩,Z1397,(R u101 Z2304 101),(R u121 Z3037 121)⟩,⟨Z695,Z1533,Z2541,Z3568⟩,⟨(R Z968 u67 67),(R Z1839 u35 35),Z2692,Z3879⟩⟩,⟨⟨⟨Z179,Z4022,Z179,Z179⟩,(R u57 Z1239 57),(R (R Z2194 u11 11) u35 35),(R u57 Z2923 57)⟩,⟨⟨Z490,Z4152,Z490,Z490⟩,(R u60 Z1414 60),Z2365,(R u64 Z3162 64)⟩,⟨Z771,(R u95 Z1580 95),Z2588,Z3653⟩,⟨Z1017,Z1868,Z2766,(R u3 Z3927 3)⟩⟩,⟨⟨⟨Z289,Z4045,Z289,Z289⟩,Z1311,Z2227,(R u121 Z2944 121)⟩,⟨(R (R Z567 u4 4) u11 11),(R Z1470 u31 31),Z2382,(R u95 Z3257 95)⟩,⟨Z891,(R u95 Z1600 95),Z2643,Z3746⟩,⟨(R Z1075 u69 69),(R u101 Z1940 101),Z2797,Z3955⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4071,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1364 u11 11) u31 31),Z2250,(R u121 Z2980 121)⟩,⟨Z628,Z1511,Z2466,Z3335⟩,⟨Z912,Z1749,(R u60 Z2661 60),Z3830⟩,⟨Z1128,Z2064,Z2841,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1219,Z2156,(R Z2909 u128 128)⟩,⟨⟨Z478,Z4138,Z478,Z478⟩,(R u60 Z1401 60),(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨(R Z699 u80 80),Z1537,Z2562,Z3574⟩,⟨(R (R Z994 u4 4) u19 19),Z1845,(R Z2699 u124 124),(R u3 Z3895 3)⟩⟩,⟨⟨⟨Z184,Z4028,Z184,Z184⟩,(R u121 Z1268 121),Z2211,(R u57 Z2927 57)⟩,⟨⟨Z522,Z4157,Z522,Z522⟩,Z1425,Z2369,Z3202⟩,⟨(R u65 Z845 65),(R u95 Z1584 95),Z2592,Z3666⟩,⟨Z1021,(R u101 Z1891 101),Z2781,(R u3 Z3937 3)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4050,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1319,(R u60 Z2231 60),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z576,(R Z1498 u125 125),Z2412,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z899,(R u95 Z1604 95),Z2647,Z3776⟩,⟨Z1091,Z2049,Z2802,Z3960⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4075,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u95 Z1372 95),Z2256,Z2999⟩,⟨Z635,Z1515,(R (R Z2485 u80 80) u128 128),Z3432⟩,⟨Z916,Z1753,(R u60 Z2665 60),Z3859⟩,⟨(R u71 Z1167 71),(R u121 Z2096 121),(R Z2855 u103 103),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4011,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1223,Z2165,(R u57 Z2915 57)⟩,⟨⟨Z482,Z4142,Z482,Z482⟩,Z1405,Z2342,(R u64 (R u60 Z3059 60) 64)⟩,⟨(R Z704 u80 80),Z1541,Z2566,Z3579⟩,⟨Z1000,Z1852,(R u101 Z2732 101),(R u3 Z3903 3)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4033,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u121 Z1276 121),Z2219,(R u121 Z2932 121)⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,Z1432,Z2374,(R (R Z3206 u125 125) u128 128)⟩,⟨(R u65 Z853 65),(R u95 Z1589 95),(R (R Z2618 u19 19) u35 35),Z3712⟩,⟨Z1054,(R u37 Z1910 37),Z2788,Z3943⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4058,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1336,(R u60 Z2235 60),(R u57 Z2952 57)⟩,⟨Z588,Z1503,Z2420,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z904,(R Z1627 u31 31),Z2651,Z3783⟩,⟨Z1119,Z2054,Z2806,Z3964⟩⟩,⟨⟨⟨Z436,Z4106,Z436,Z436⟩,Z1381,Z2264,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z647 u69 69),Z1519,(R u57 Z2499 57),Z3439⟩,⟨Z948,(R Z1760 u97 97),Z2676,Z3863⟩,⟨(R u71 Z1174 71),(R u121 Z2109 121),Z2859,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1227,Z2169,(R u57 Z2919 57)⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R u60 Z1409 60),Z2356,(R u57 Z3118 57)⟩,⟨(R u95 (R u71 Z748 71) 95),Z1546,Z2579,Z3615⟩,⟨Z1009,Z1864,(R u101 Z2745 101),(R u3 Z3915 3)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4041,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1282,Z2223,(R u121 Z2937 121)⟩,⟨(R Z541 u67 67),(R Z1443 u124 124),Z2378,Z3211⟩,⟨Z875,(R u95 Z1594 95),Z2639,Z3718⟩,⟨Z1067,(R u101 Z1936 101),Z2793,Z3951⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4063,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1340,(R u60 Z2239 60),(R u57 Z2956 57)⟩,⟨Z596,Z1507,(R Z2434 u103 103),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z908,Z1643,Z2657,Z3791⟩,⟨Z1123,(R Z2058 u103 103),Z2834,Z3972⟩⟩,⟨⟨⟨Z456,Z4110,Z456,Z456⟩,Z1391,(R Z2274 u124 124),(R u57 Z3013 57)⟩,⟨Z683,Z1529,(R u121 Z2525 121),Z3515⟩,⟨Z958,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2683,Z3874⟩,⟨Z1195,Z2139,Z2889,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1213,Z2148,Z2904⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,(R u60 Z1398 60),(R u101 Z2307 101),(R u121 Z3038 121)⟩,⟨Z696,Z1534,Z2544,Z3569⟩,⟨(R Z969 u67 67),(R (R Z1842 u4 4) u35 35),(R Z2694 u124 124),Z3880⟩⟩,⟨⟨⟨Z180,Z4025,Z180,Z180⟩,(R u57 Z1242 57),(R (R Z2195 u11 11) u35 35),(R u57 Z2924 57)⟩,⟨⟨Z491,Z4153,Z491,Z491⟩,Z1421,Z2366,(R u64 Z3173 64)⟩,⟨Z777,(R u95 Z1581 95),Z2589,Z3656⟩,⟨Z1018,Z1869,Z2768,(R u3 Z3929 3)⟩⟩,⟨⟨⟨Z290,Z4046,Z290,Z290⟩,Z1312,Z2228,(R (R u121 Z2945 121) u125 125)⟩,⟨(R Z569 u11 11),(R u95 Z1474 95),(R (R Z2406 u15 15) u39 39),(R (R Z3258 u125 125) u128 128)⟩,⟨Z892,(R u95 Z1601 95),Z2644,Z3752⟩,⟨Z1076,(R u101 Z1941 101),Z2798,Z3956⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4072,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1365 u11 11) u19 19),Z2251,(R u121 Z2981 121)⟩,⟨Z629,Z1512,Z2472,Z3337⟩,⟨Z913,Z1750,(R u60 Z2662 60),Z3833⟩,⟨(R u71 Z1161 71),(R u57 Z2067 57),Z2843,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4008,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1220,Z2158,(R Z2910 u128 128)⟩,⟨⟨Z479,Z4139,Z479,Z479⟩,Z1402,(R u101 Z2320 101),(R Z3050 u124 124)⟩,⟨(R Z700 u80 80),Z1538,Z2563,Z3575⟩,⟨(R (R Z995 u4 4) u19 19),Z1846,(R u37 Z2719 37),(R u3 Z3897 3)⟩⟩,⟨⟨⟨Z185,Z4029,Z185,Z185⟩,(R u121 Z1270 121),Z2214,(R u57 Z2928 57)⟩,⟨⟨Z523,Z4158,Z523,Z523⟩,Z1426,Z2370,Z3203⟩,⟨(R u65 Z847 65),(R u95 Z1585 95),Z2593,Z3707⟩,⟨Z1022,(R u101 Z1892 101),Z2783,Z3939⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4053,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1322,Z2232,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z580,Z1500,Z2414,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z901,(R u95 Z1605 95),Z2648,Z3778⟩,⟨Z1104,Z2051,Z2803,Z3961⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4077,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u95 Z1373 95),Z2258,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z638,Z1516,(R (R Z2486 u80 80) u128 128),Z3433⟩,⟨Z944,Z1754,Z2666,Z3860⟩,⟨(R u95 (R u71 Z1169 71) 95),(R u121 Z2100 121),(R Z2856 u103 103),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4012,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1224,Z2166,(R u57 Z2916 57)⟩,⟨⟨Z483,Z4143,Z483,Z483⟩,Z1406,Z2345,(R u64 (R u60 Z3069 60) 64)⟩,⟨(R u71 Z742 71),Z1542,Z2567,Z3589⟩,⟨Z1001,Z1856,(R u101 Z2736 101),(R u3 Z3905 3)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4034,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u121 Z1277 121),Z2220,(R u121 Z2933 121)⟩,⟨⟨Z535,Z4164,Z535,Z535⟩,Z1434,Z2375,(R (R Z3207 u125 125) u128 128)⟩,⟨(R u65 Z854 65),(R u95 Z1590 95),(R (R Z2619 u19 19) u35 35),Z3713⟩,⟨Z1056,(R u101 Z1932 101),Z2790,Z3944⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4059,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1337,Z2236,(R u57 Z2953 57)⟩,⟨(R Z593 u80 80),Z1504,Z2427,(R u64 Z3279 64)⟩,⟨Z905,(R u95 Z1633 95),(R u60 Z2652 60),Z3784⟩,⟨Z1120,Z2055,Z2807,Z3965⟩⟩,⟨⟨⟨Z440,Z4107,Z440,Z440⟩,(R u95 Z1384 95),Z2267,(R u57 Z3010 57)⟩,⟨(R Z649 u69 69),Z1520,(R u121 Z2516 121),Z3508⟩,⟨Z950,(R Z1761 u97 97),Z2677,Z3864⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z2112 u97 97),Z2882,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1228,Z2170,(R u57 Z2920 57)⟩,⟨⟨Z487,Z4148,Z487,Z487⟩,(R u60 Z1410 60),Z2358,(R u57 Z3123 57)⟩,⟨(R u71 Z749 71),Z1547,Z2580,Z3616⟩,⟨Z1010,Z1865,(R Z2748 u125 125),(R u3 Z3921 3)⟩⟩,⟨⟨⟨Z285,Z4042,Z285,Z285⟩,Z1288,Z2224,(R u121 Z2938 121)⟩,⟨(R Z544 u67 67),(R Z1444 u124 124),Z2379,(R Z3237 u31 31)⟩,⟨Z877,(R u95 Z1595 95),Z2640,Z3721⟩,⟨(R Z1070 u69 69),(R u101 Z1937 101),Z2794,Z3952⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4064,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1341,(R u60 Z2240 60),(R u121 Z2977 121)⟩,⟨(R Z597 u80 80),Z1508,Z2435,Z3324⟩,⟨Z909,(R (R Z1658 u80 80) u128 128),(R u60 Z2658 60),Z3792⟩,⟨Z1124,(R Z2059 u103 103),Z2836,Z3973⟩⟩,⟨⟨⟨Z459,Z4112,Z459,Z459⟩,Z1394,(R Z2275 u124 124),(R u57 Z3014 57)⟩,⟨Z684,Z1530,(R u121 Z2529 121),Z3563⟩,⟨Z961,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2685,Z3875⟩,⟨Z1200,Z2140,Z2892,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1215,Z2150,(R Z2906 u128 128)⟩,⟨⟨Z476,Z4135,Z476,Z476⟩,Z1399,(R u101 Z2311 101),(R u121 Z3039 121)⟩,⟨Z697,Z1535,Z2545,Z3570⟩,⟨Z970,(R (R Z1843 u4 4) u35 35),(R Z2697 u124 124),Z3881⟩⟩,⟨⟨⟨Z181,Z4026,Z181,Z181⟩,(R u57 Z1248 57),Z2201,(R u57 Z2925 57)⟩,⟨⟨Z492,Z4154,Z492,Z492⟩,Z1422,Z2367,Z3183⟩,⟨(R u65 Z840 65),(R u95 Z1582 95),Z2590,Z3658⟩,⟨Z1019,Z1870,Z2771,(R u3 Z3931 3)⟩⟩,⟨⟨⟨Z293,Z4048,Z293,Z293⟩,Z1313,(R u60 Z2229 60),Z2946⟩,⟨(R (R Z570 u4 4) u11 11),(R u95 Z1475 95),Z2409,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z894,(R u95 Z1602 95),Z2645,Z3763⟩,⟨Z1080,Z2011,Z2799,Z3958⟩⟩,⟨⟨⟨(R u65 Z422 65),Z4073,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1366 u11 11) u19 19) u31 31),Z2253,(R u121 Z2982 121)⟩,⟨Z631,Z1513,(R Z2482 u128 128),Z3339⟩,⟨Z914,Z1751,Z2663,Z3840⟩,⟨(R u95 (R u71 Z1163 71) 95),(R u57 Z2070 57),Z2845,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4009,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,Z2161,(R Z2911 u128 128)⟩,⟨⟨Z480,Z4140,Z480,Z480⟩,(R u60 Z1403 60),(R Z2325 u125 125),(R u64 (R u60 Z3057 60) 64)⟩,⟨(R Z701 u80 80),Z1539,Z2564,Z3577⟩,⟨(R Z996 u4 4),Z1849,Z2722,(R u3 Z3899 3)⟩⟩,⟨⟨⟨Z186,Z4030,Z186,Z186⟩,(R u121 Z1271 121),Z2217,(R u57 Z2929 57)⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,Z1428,Z2371,Z3204⟩,⟨(R u65 Z849 65),(R u95 Z1586 95),Z2594,Z3708⟩,⟨Z1023,(R u101 Z1901 101),Z2784,Z3940⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4056,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1331,(R u60 Z2233 60),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z581,Z1501,Z2415,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z902,Z1606,(R u60 Z2649 60),Z3780⟩,⟨Z1107,Z2052,Z2804,Z3962⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4078,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u95 Z1378 95),Z2260,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z644,Z1517,(R (R Z2487 u80 80) u128 128),Z3434⟩,⟨Z945,Z1755,(R u60 Z2667 60),Z3861⟩,⟨(R u71 Z1171 71),(R u121 Z2102 121),(R Z2857 u103 103),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4013,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1225,Z2167,(R u57 Z2917 57)⟩,⟨⟨Z484,Z4145,Z484,Z484⟩,(R u60 Z1407 60),Z2348,(R u60 Z3076 60)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1544,Z2573,Z3591⟩,⟨Z1004,Z1859,(R u101 Z2738 101),(R u3 Z3907 3)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4035,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u121 Z1279 121),Z2221,(R u121 Z2934 121)⟩,⟨⟨Z538,Z4167,Z538,Z538⟩,Z1437,Z2376,(R (R Z3208 u125 125) u128 128)⟩,⟨Z859,(R u95 Z1591 95),Z2627,Z3715⟩,⟨Z1058,(R u101 Z1933 101),Z2791,Z3945⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4060,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1338,(R u60 Z2237 60),(R u57 Z2954 57)⟩,⟨(R Z594 u80 80),Z1505,(R Z2429 u103 103),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z906,(R u95 Z1634 95),(R u60 Z2655 60),Z3787⟩,⟨Z1121,Z2056,Z2811,Z3968⟩⟩,⟨⟨⟨Z452,Z4108,Z452,Z452⟩,(R u95 Z1385 95),(R Z2270 u124 124),(R u57 Z3011 57)⟩,⟨(R Z651 u69 69),Z1527,(R u121 Z2519 121),Z3509⟩,⟨Z952,(R Z1763 u97 97),Z2679,Z3868⟩,⟨Z1182,Z2117,Z2886,Z3991⟩⟩⟩,⟨⟨⟨⟨Z87,Z4018,Z87,Z87⟩,Z1229,(R Z2191 u35 35),(R u57 Z2921 57)⟩,⟨⟨Z488,Z4149,Z488,Z488⟩,(R u60 Z1412 60),Z2359,(R u57 Z3124 57)⟩,⟨(R u95 (R u71 Z751 71) 95),Z1550,Z2582,Z3620⟩,⟨Z1011,Z1866,Z2753,(R u3 Z3923 3)⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,Z1309,Z2225,(R u121 Z2942 121)⟩,⟨(R Z545 u67 67),(R Z1445 u124 124),Z2380,(R u95 Z3255 95)⟩,⟨Z879,(R u95 Z1597 95),Z2641,Z3722⟩,⟨(R Z1072 u69 69),(R u101 Z1938 101),Z2795,Z3953⟩⟩,⟨⟨⟨(R Z386 u80 80),Z4067,(R Z386 u80 80),(R Z386 u80 80)⟩,(R (R (R Z1362 u11 11) u19 19) u31 31),(R u60 Z2242 60),(R u121 Z2978 121)⟩,⟨(R Z598 u80 80),Z1509,Z2462,Z3331⟩,⟨Z910,Z1712,Z2659,Z3805⟩,⟨Z1126,(R Z2060 u103 103),Z2837,Z3974⟩⟩,⟨⟨⟨Z467,Z4113,Z467,Z467⟩,Z1395,(R u37 Z2278 37),(R u57 Z3015 57)⟩,⟨Z685,Z1531,(R u121 Z2532 121),Z3564⟩,⟨(R Z964 u67 67),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2686,Z3876⟩,⟨Z1209,Z2141,Z2897,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4001,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1217,Z2154,(R Z2907 u128 128)⟩,⟨⟨Z477,Z4136,Z477,Z477⟩,Z1400,(R u101 Z2313 101),(R u121 Z3040 121)⟩,⟨Z698,Z1536,Z2553,Z3572⟩,⟨(R Z992 u19 19),(R Z1844 u4 4),(R Z2698 u124 124),Z3883⟩⟩,⟨⟨⟨Z183,Z4027,Z183,Z183⟩,(R u121 Z1265 121),Z2203,(R u57 Z2926 57)⟩,⟨⟨Z520,Z4156,Z520,Z520⟩,Z1423,Z2368,Z3201⟩,⟨(R u65 Z843 65),(R u95 Z1583 95),Z2591,Z3663⟩,⟨Z1020,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2780,(R u3 Z3935 3)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4049,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1314,Z2230,(R u60 (R u57 Z2947 57) 60)⟩,⟨(R Z572 u4 4),(R u95 Z1476 95),Z2411,(R u64 (R u60 Z3269 60) 64)⟩,⟨Z897,(R u95 Z1603 95),Z2646,Z3775⟩,⟨Z1083,Z2048,Z2801,Z3959⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4074,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u95 Z1368 95),Z2254,(R Z2998 u124 124)⟩,⟨Z632,Z1514,(R (R Z2484 u80 80) u128 128),Z3341⟩,⟨Z915,Z1752,(R u60 Z2664 60),Z3858⟩,⟨(R u71 Z1165 71),(R u121 Z2093 121),Z2850,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4010,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1222,Z2164,(R u57 Z2914 57)⟩,⟨⟨Z481,Z4141,Z481,Z481⟩,(R u60 Z1404 60),Z2329,(R u64 (R u60 Z3058 60) 64)⟩,⟨(R Z702 u80 80),Z1540,Z2565,Z3578⟩,⟨Z997,Z1850,(R u101 Z2729 101),(R u3 Z3901 3)⟩⟩,⟨⟨⟨Z187,Z4032,Z187,Z187⟩,(R u121 Z1274 121),Z2218,(R u121 Z2930 121)⟩,⟨⟨Z526,Z4161,Z526,Z526⟩,Z1431,Z2372,(R (R Z3205 u125 125) u128 128)⟩,⟨(R u65 Z851 65),(R u95 Z1588 95),(R Z2616 u19 19),Z3710⟩,⟨Z1032,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2786,Z3942⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4057,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1335,Z2234,(R u57 Z2951 57)⟩,⟨Z587,Z1502,Z2418,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z903,(R u64 Z1622 64),Z2650,Z3782⟩,⟨Z1112,Z2053,Z2805,Z3963⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4105,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u95 Z1379 95),Z2262,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z646 u69 69),Z1518,(R u57 Z2490 57),Z3437⟩,⟨Z947,Z1758,Z2674,Z3862⟩,⟨(R u95 (R u71 Z1172 71) 95),(R u121 Z2106 121),(R Z2858 u103 103),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1226,Z2168,(R u57 Z2918 57)⟩,⟨⟨Z485,Z4146,Z485,Z485⟩,Z1408,Z2353,(R u57 Z3112 57)⟩,⟨(R u71 Z746 71),Z1545,Z2574,Z3593⟩,⟨Z1006,Z1861,(R u101 Z2742 101),(R u3 Z3909 3)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4038,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u121 Z1280 121),Z2222,(R u121 Z2936 121)⟩,⟨(R Z540 u67 67),(R Z1442 u124 124),Z2377,(R Z3209 u125 125)⟩,⟨Z864,(R u95 Z1592 95),Z2630,Z3716⟩,⟨Z1062,(R u101 Z1934 101),Z2792,Z3948⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4061,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1339,Z2238,(R u57 Z2955 57)⟩,⟨(R Z595 u80 80),Z1506,(R Z2430 u103 103),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z907,(R u95 Z1637 95),(R u60 Z2656 60),Z3789⟩,⟨Z1122,Z2057,Z2833,Z3971⟩⟩,⟨⟨⟨Z453,Z4109,Z453,Z453⟩,(R u95 Z1386 95),(R Z2273 u124 124),(R u57 Z3012 57)⟩,⟨Z652,Z1528,(R u121 Z2523 121),Z3512⟩,⟨Z956,Z1799,Z2680,Z3873⟩,⟨Z1193,Z2138,Z2888,Z3992⟩⟩⟩,⟨⟨⟨⟨Z178,Z4019,Z178,Z178⟩,Z1235,(R Z2193 u11 11),(R u57 Z2922 57)⟩,⟨⟨Z489,Z4151,Z489,Z489⟩,(R u60 Z1413 60),Z2361,Z3158⟩,⟨Z770,Z1551,Z2586,Z3652⟩,⟨Z1012,Z1867,Z2757,(R u3 Z3925 3)⟩⟩,⟨⟨⟨Z288,Z4044,Z288,Z288⟩,Z1310,(R u60 Z2226 60),(R u121 Z2943 121)⟩,⟨Z546,(R Z1469 u31 31),Z2381,(R u95 Z3256 95)⟩,⟨Z882,(R u95 Z1598 95),Z2642,Z3724⟩,⟨(R Z1073 u69 69),(R u101 Z1939 101),Z2796,Z3954⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4070,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1363 u19 19) u31 31),(R u60 Z2243 60),(R u121 Z2979 121)⟩,⟨Z599,Z1510,Z2463,Z3333⟩,⟨Z911,Z1726,Z2660,Z3829⟩,⟨Z1127,(R Z2061 u103 103),Z2839,Z3975⟩⟩,⟨⟨⟨Z469,Z4132,Z469,Z469⟩,Z1396,(R u37 Z2285 37),(R u121 Z3036 121)⟩,⟨Z687,Z1532,(R Z2537 u97 97),Z3566⟩,⟨(R Z966 u67 67),Z1818,Z2689,Z3877⟩,⟨Z1210,Z2143,Z2898,Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447005 ok2447005)
