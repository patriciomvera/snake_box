import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2484000 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136354743648356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 172627486793754) (lf 57731273498665) (lf 3539303)) (node (lf 1269907) (lf 1630279) (lf 69826572574823) (lf 105563317338136)) (node (lf 35736342749213) (lf 132506252353737) (lf 1720444884026638398) (lf 139649520484396)) (node (lf 129205167022243) (lf 53332555816989) (lf 3522861) (lf 14362894422))) (node (node (lf 1237127) (lf 35738356244511) (lf 136904835916005) (lf 3424633)) (node (lf 47832447049751) (lf 8560226109437932765320) (lf 62129722695761) (lf 10469408796)) (node (lf 123708011454623) (lf 12617996333166656798742) (lf 70926620958785) (lf 16912449588)) (node (lf 11879702699) (lf 9298167940976811278492) (lf 3350935) (lf 117661166649416))) (node (node (lf 110512261243017) (lf 106115691372719) (lf 9150634525732254580904) (lf 11275395112)) (node (lf 119307817394313) (lf 5436448837) (lf 991285) (lf 11274715176)) (node (lf 15369347235) (lf 48933972287513) (lf 3195149) (lf 139650191573046)) (node (lf 35737416572945) (lf 106390194929471084095537232) (lf 3424585) (lf 15435874383))) (node (node (lf 927837191354318982) (lf 565315) (lf 132507057873125) (lf 15033491552)) (node (lf 1286299) (lf 1695943) (lf 1761463) (lf 139649252048936)) (node (lf 8486322024707295297670) (lf 123709622493337) (lf 3391773) (lf 13087801408)) (node (lf 1396149973036613654) (lf 15906709733) (lf 3490135) (lf 139652204838996)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 12953542829) (lf 66527500755017) (lf 3309933)) (node (lf 14295474323) (lf 127008023060679) (lf 69826438291503) (lf 13892780056)) (node (lf 35736342732825) (lf 8855378520966094717072) (lf 70927023841377) (lf 548916)) (node (lf 11068532859376786292748) (lf 68725987057693) (lf 3473717) (lf 15435874371))) (node (node (lf 22541666164741) (lf 69823350956087) (lf 136904835915977) (lf 3539321)) (node (lf 6715326495144419672198) (lf 745549) (lf 111225898279994892218925104) (lf 109961632350236)) (node (lf 123708011454617) (lf 48934106603593) (lf 3252619) (lf 13087719478)) (node (lf 16040452263) (lf 69825498701911) (lf 3473729) (lf 131954818023496))) (node (node (lf 42332338626565) (lf 140200686117023) (lf 7449960491) (lf 12214255623)) (node (lf 32437539397651) (lf 5167947789) (lf 827477) (lf 13087604776)) (node (lf 15302230184) (lf 66526963769369) (lf 3293455) (lf 12482895930)) (node (lf 132504104607917) (lf 123710025212121) (lf 3195211) (lf 16643981391))) (node (node (lf 5435957257) (lf 1613893) (lf 139104396091621) (lf 16107233392)) (node (lf 4228128799) (lf 53331750395977) (lf 16712016057) (lf 105564659515436)) (node (lf 1333122667527872550) (lf 136904298930377) (lf 3178785) (lf 116561118134336)) (node (lf 106115288719529) (lf 61029942616103) (lf 3318163) (lf 131955757547606)))) (node (node (node (node (lf 4630585349) (lf 138554572243056) (lf 4630585349) (lf 4630585349)) (lf 16980074653) (lf 66527500738601) (lf 3375473)) (node (lf 14228357272) (lf 1646665) (lf 140203907735787) (lf 125354526933016)) (node (lf 53330676293661) (lf 121510599237829) (lf 70927023808577) (lf 1695796)) (node (lf 1417387) (lf 123709890928845) (lf 3408183) (lf 16644595832))) (node (node (lf 40133852274697) (lf 34638576148511) (lf 136904835899593) (lf 3359103)) (node (lf 48929945346057) (lf 1794253) (lf 1085498367919587504) (lf 123155772080156)) (node (lf 1335331) (lf 66526963769431) (lf 3449251) (lf 116560447045686)) (node (lf 62125695688749) (lf 69825364418591) (lf 3195205) (lf 14227767375))) (node (node (lf 9887797121270329483268) (lf 1581121) (lf 1941613) (lf 12886007872)) (node (lf 837756402579759250) (lf 14832738501) (lf 2040039) (lf 116559507521576)) (node (lf 30239724216359) (lf 136903762043093) (lf 3375385) (lf 123157785346106)) (node (lf 132504104607889) (lf 1013431976714764496) (lf 3178833) (lf 17046683727))) (node (node (lf 11879456905) (lf 97926681115943859833552900) (lf 139104396091565) (lf 17046683655)) (node (lf 10805829787) (lf 62128917192777) (lf 16980476124) (lf 116559775957036)) (node (lf 12416589993) (lf 9150562459341049888920) (lf 3326247) (lf 126456722931776)) (node (lf 136902151184553) (lf 1612349146718330918) (lf 3440993) (lf 125359358771296)))) (node (node (node (node (lf 188423) (lf 139654889193596) (lf 188423) (lf 188423)) (lf 105565599924380) (lf 62129453998121) (lf 3482023)) (node (lf 30238650343447) (lf 99135754491495030974873608) (lf 9372026984762097385646) (lf 138548666662936)) (node (lf 87045020344130017658339344) (lf 1761367) (lf 70926889590897) (lf 15301640244)) (node (lf 7449485359) (lf 139103322218653) (lf 3522871) (lf 17047249022))) (node (node (lf 79791760605864921497911300) (lf 69823216672815) (lf 136905372803241) (lf 3473791)) (node (lf 1261056276323049480) (lf 1794243) (lf 1085497268139327664) (lf 136349911810076)) (node (lf 1400995) (lf 66526426882073) (lf 3547567) (lf 126456051843126)) (node (lf 62125695672361) (lf 8265145767599913156766) (lf 3227975) (lf 15033172047))) (node (node (lf 1433745) (lf 1441222253865320480) (lf 68727060930637) (lf 14228185172)) (node (lf 1279039888305635340) (lf 647239) (lf 2089175) (lf 126455112319016)) (node (lf 56628540203047) (lf 136903762043081) (lf 3490073) (lf 136351925076026)) (node (lf 34638307581975) (lf 1013431976446263456) (lf 3391829) (lf 126458065109076))) (node (node (lf 14027202705) (lf 125908377247941) (lf 8855504637150434525356) (lf 94568200896536)) (node (lf 10671579287) (lf 101553901283135817486237712) (lf 1720445434923434078) (lf 126455380754476)) (node (lf 32438747504683) (lf 14967087323) (lf 3457321) (lf 139650862661696)) (node (lf 1116998273120780440) (lf 1908841) (lf 3359079) (lf 138553498501216))))) (node (node (node (node (node (lf 1204359) (lf 138553766936676) (lf 1204359) (lf 1204359)) (lf 12819325099) (lf 66528037642343) (lf 3178857)) (node (lf 10403111059) (lf 56630687899719) (lf 62129856897071) (lf 13087473688)) (node (lf 53328528793629) (lf 132505178546321) (lf 140203706269886) (lf 12214255668)) (node (lf 837765199746654370) (lf 53332555767885) (lf 3457327) (lf 15033172035))) (node (node (lf 1368199) (lf 69823350956091) (lf 128108608659657) (lf 3449251)) (node (lf 100615985504407) (lf 8560262138234951729288) (lf 111225898279995991999184976) (lf 100066027552796)) (node (lf 88521223381137) (lf 999917878962077846) (lf 70926084087873) (lf 17046683700)) (node (lf 16040468655) (lf 1826911) (lf 3375425) (lf 123158724870216))) (node (node (lf 756688309946753158) (lf 106115691372703) (lf 9150666052579047833768) (lf 11543830572)) (node (lf 7969822190145161576584) (lf 6241787981) (lf 1024101) (lf 100066832859176)) (node (lf 15369347241) (lf 66526426865689) (lf 3162383) (lf 105565599039546)) (node (lf 62126769446953) (lf 106390194929471084095537184) (lf 3457353) (lf 15436734566))) (node (node (lf 2214731789) (lf 581699) (lf 139104396091627) (lf 15301640199)) (node (lf 1319069) (lf 1827023) (lf 2039929) (lf 11543150636)) (node (lf 1384489) (lf 136903762026697) (lf 3490077) (lf 109964048269376)) (node (lf 12819292327) (lf 15906676933) (lf 3539287) (lf 123159664394326)))) (node (node (node (node (lf 1597603) (lf 138553901154406) (lf 1597603) (lf 1597603)) (lf 12953542813) (lf 66527500754985) (lf 3285391)) (node (lf 14295474329) (lf 7896134315035445444742) (lf 110620845065368920025317422) (lf 116558433779736)) (node (lf 53328528777241) (lf 8855446076609906966672) (lf 70927023841345) (lf 1597492)) (node (lf 1351139264859291660) (lf 123709890978005) (lf 3506485) (lf 15436636262))) (node (node (lf 40133852209157) (lf 69823350956079) (lf 136905372803301) (lf 3187075)) (node (lf 7895918115861830975622) (lf 12175328519692063703106) (lf 132507192107241) (lf 10469629980)) (node (lf 123708011454609) (lf 66526426882133) (lf 3350935) (lf 109963377180726)) (node (lf 16040583343) (lf 53332690001951) (lf 3506497) (lf 136352864600136))) (node (node (lf 24740957921293) (lf 140200551866543) (lf 1630363545496281130) (lf 12214919222)) (node (lf 50031738724379) (lf 14027432133) (lf 827445) (lf 109962437656616)) (node (lf 1368103) (lf 66526426767385) (lf 3326223) (lf 13893058618)) (node (lf 106114751733905) (lf 123709890961617) (lf 3244363) (lf 16644694136))) (node (node (lf 3288604689) (lf 42336097181701) (lf 132507057823949) (lf 16643981319)) (node (lf 4228112411) (lf 62127843418185) (lf 136904768684216) (lf 13087637548)) (node (lf 1333122667058085896) (lf 123709622395033) (lf 3359011) (lf 117660629778496)) (node (lf 106115288719513) (lf 57731273252903) (lf 3342687) (lf 136353804124246)))) (node (node (node (node (lf 4630618117) (lf 139654083887216) (lf 4630618117) (lf 4630618117)) (lf 16980123821) (lf 57731139051561) (lf 3408241)) (node (lf 1237015) (lf 57729796874311) (lf 132507192058031) (lf 126454038577176)) (node (lf 35736342700049) (lf 14564368581) (lf 70927023743073) (lf 14227767348)) (node (lf 1450157) (lf 139103322218709) (lf 3424567) (lf 16912449603))) (node (node (lf 40134926016521) (lf 69823216705591) (lf 136904835899561) (lf 3383707)) (node (lf 1261056276323049494) (lf 1925325) (lf 8892402629997261095088) (lf 125354795368476)) (node (lf 2886000675) (lf 53332287348761) (lf 3457285) (lf 117659958689846)) (node (lf 35737416622121) (lf 105785658228184424664121374) (lf 3227973) (lf 14228774996))) (node (node (lf 9961593105864873607174) (lf 70922862469153) (lf 68727060930667) (lf 1597575)) (node (lf 981871590655615122) (lf 15906480325) (lf 2040023) (lf 117659019165736)) (node (lf 56628003282983) (lf 119311441764505) (lf 3408153) (lf 125356808634426)) (node (lf 7084346957107568115856) (lf 8302034753247350751392) (lf 3244369) (lf 117661971955796))) (node (node (lf 14026940553) (lf 117111747322053) (lf 139104127590605) (lf 17046757502)) (node (lf 10805829783) (lf 53331750363153) (lf 2089087) (lf 117659287601196)) (node (lf 12416524425) (lf 1794139) (lf 3375401) (lf 131954281152576)) (node (lf 136902151184537) (lf 1612345848116068390) (lf 3490145) (lf 126458870415456)))) (node (node (node (lf 319495) (lf 138551351410844) (lf 66527500509225) (lf 3539313)) (node (lf 47830836387863) (lf 99135754527527676485877768) (lf 9372022478413690945710) (lf 139648178307096)) (node (lf 123705863954589) (lf 1540282755513507910) (lf 70926889590849) (lf 15435874356)) (node (lf 3154468903) (lf 139103053717709) (lf 3359035) (lf 13422420040))) (node (node (lf 92919001391241) (lf 69823216672799) (lf 132506789159081) (lf 3506559)) (node (lf 12416458905) (lf 1925315) (lf 1024121) (lf 138548935098396)) (node (lf 11476983971) (lf 53332287332425) (lf 3383707) (lf 131953610063926)) (node (lf 35737416605713) (lf 9371954918371161129118) (lf 3342663) (lf 15034081376))) (node (node (lf 1302663) (lf 11806492703664705503264) (lf 68727060930605) (lf 14362001415)) (node (lf 1279072873855819802) (lf 778319) (lf 2089143) (lf 131952670539816)) (node (lf 88859811084653856798556166) (lf 136903762043033) (lf 3522841) (lf 138550948364346)) (node (lf 170428463505446) (lf 1013430876934635680) (lf 3359063) (lf 131955623329876))) (node (node (lf 1812127763) (lf 954875284611965122) (lf 1957999) (lf 10200973336)) (node (lf 14966579351) (lf 123709085556937) (lf 1720445434923434046) (lf 131952938975276)) (node (lf 32438613270563) (lf 122060556427418) (lf 3522857) (lf 13423370312)) (node (lf 1531963) (lf 62129454243941) (lf 3424615) (lf 139653010145376))))) (node (node (node (node (node (lf 1335431) (lf 139653278580836) (lf 1335431) (lf 1335431)) (lf 12819325083) (lf 62129454243913) (lf 3441003)) (node (lf 10537345171) (lf 98530627489893313900199942) (lf 69826572574767) (lf 109961363914776)) (node (lf 53330676293663) (lf 132506252353681) (lf 70927023841401) (lf 12482723892)) (node (lf 1417261) (lf 53332555767837) (lf 3375413) (lf 15033983072))) (node (node (lf 1630343) (lf 35738356211759) (lf 128108608659625) (lf 3473785)) (node (lf 118209782161559) (lf 8560262142083443769480) (lf 111225898279995991999184944) (lf 102265050841116)) (node (lf 123705863938193) (lf 1777753) (lf 3195139) (lf 102266795671606)) (node (lf 11745452199) (lf 53332690034775) (lf 3408193) (lf 125357748158536))) (node (node (lf 900803498022609030) (lf 140200686117047) (lf 1925227) (lf 425991)) (node (lf 1269787) (lf 7315529805) (lf 1024085) (lf 102265856147496)) (node (lf 11544101026) (lf 66526963769417) (lf 3211535) (lf 13087752250)) (node (lf 106114751783081) (lf 106390194929471083827036192) (lf 3490121) (lf 16107044943))) (node (node (lf 5435957261) (lf 1614019) (lf 139104127639781) (lf 15301927012)) (node (lf 1302559) (lf 1958095) (lf 1693423836756508760) (lf 100067101294636)) (node (lf 57727649128487) (lf 119311307448473) (lf 3522845) (lf 12885549120)) (node (lf 12819292311) (lf 129757943210180) (lf 3391835) (lf 125358687682646)))) (node (node (node (node (lf 106663500726406) (lf 139653412798566) (lf 106663500726406) (lf 106663500726406)) (lf 16980123835) (lf 57731273269289) (lf 3309935)) (node (lf 10470228114) (lf 8486430125394151096454) (lf 110621361578709332567638062) (lf 117657945423896)) (node (lf 35736342732817) (lf 1744981) (lf 70927023808625) (lf 13422362676)) (node (lf 1351139265060642828) (lf 139103322218715) (lf 3522869) (lf 16107724912))) (node (node (lf 40134925950981) (lf 69823350956063) (lf 132506789388489) (lf 3219847)) (node (lf 7896026205551422750854) (lf 1695949) (lf 132507192107217) (lf 116558702215196)) (node (lf 7084274890716363292816) (lf 48934106603545) (lf 3375365) (lf 12214460470)) (node (lf 1450033) (lf 69825498701855) (lf 3522881) (lf 138551887888456))) (node (node (lf 24740957888517) (lf 140200551866527) (lf 16040960235) (lf 12483354682)) (node (lf 10404368998033204142098) (lf 14832771277) (lf 696373) (lf 11274936360)) (node (lf 30239321546787) (lf 123709622509781) (lf 3440913) (lf 116560715481146)) (node (lf 132504104607913) (lf 123709890961569) (lf 3293515) (lf 16912449615))) (node (node (lf 82209907429036952849055752) (lf 97926681115943860034904130) (lf 132507057823917) (lf 16644104312)) (node (lf 4228112407) (lf 62128917192781) (lf 2072701) (lf 109962706092076)) (node (lf 1333122667527872520) (lf 136904298930329) (lf 3227943) (lf 123158187999296)) (node (lf 136902151184567) (lf 61029808136231) (lf 3375457) (lf 138552827412566)))) (node (node (node (node (lf 1170973287317045253) (lf 138555109113976) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 16980123805) (lf 66528037642313) (lf 3441009)) (node (lf 30238247673875) (lf 44535120437257) (lf 140203907735727) (lf 131951596797976)) (node (lf 53330676293657) (lf 14832804037) (lf 70927023743041) (lf 14362001460)) (node (lf 1941677) (lf 123709890928797) (lf 3473719) (lf 16913031292))) (node (node (lf 40134926082057) (lf 69823216705583) (lf 128108474212521) (lf 3408255)) (node (lf 1261056275853262856) (lf 1794255) (lf 1085498367919390896) (lf 126454307012636)) (node (lf 159432004911139) (lf 66526426882121) (lf 3482023) (lf 123157516910646)) (node (lf 35737416605737) (lf 123710025195735) (lf 3162439) (lf 14362001487))) (node (node (lf 1187975) (lf 1441187619047604256) (lf 62129722712109) (lf 13422878792)) (node (lf 1286173) (lf 15906611405) (lf 2039991) (lf 123156577386536)) (node (lf 56628540153895) (lf 136904298930391) (lf 3424537) (lf 126456320278586)) (node (lf 2523189) (lf 1013431976714764448) (lf 3342673) (lf 123159530176596))) (node (node (lf 11879587985) (lf 125907840344261) (lf 139104127590573) (lf 85772107743256)) (node (lf 12819112095) (lf 62127843385361) (lf 70927023726655) (lf 123156845821996)) (node (lf 8560118009301034123400) (lf 6376087579) (lf 3408169) (lf 136352327729216)) (node (lf 136901614182553) (lf 13208364209916567142438) (lf 3514795) (lf 131956428636256)))) (node (node (node (lf 581639) (lf 1564735) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 47832447000599) (lf 8560262142083443769540) (lf 1974385) (lf 92369446043676)) (node (lf 106113677910169) (lf 1540282755513507862) (lf 70926621089889) (lf 16107044916)) (node (lf 7449468967) (lf 139103053717661) (lf 3391803) (lf 13893173320))) (node (node (lf 110511187435657) (lf 106115691405487) (lf 136904835670185) (lf 3539327)) (node (lf 12416393353) (lf 1925339) (lf 991333) (lf 139648446742556)) (node (lf 11611218083) (lf 66526963769429) (lf 3227913) (lf 136351656640566)) (node (lf 62126769446957) (lf 9371950412022486253726) (lf 3375433) (lf 15301640271))) (node (node (lf 1433735) (lf 1441222253865205792) (lf 62129722466349) (lf 14362402902)) (node (lf 1279072873855819788) (lf 909391) (lf 1892567) (lf 136350717116456)) (node (lf 100617059377319) (lf 123709622493385) (lf 3244315) (lf 139650460008506)) (node (lf 170428463505430) (lf 1876069) (lf 3424599) (lf 136353669906516))) (node (node (lf 150634838016019) (lf 1026932878649893058) (lf 62129856929895) (lf 100065759117336)) (node (lf 1318945) (lf 132505178579145) (lf 1720445434923302974) (lf 136350985551916)) (node (lf 58827831877675) (lf 1810525) (lf 3375405) (lf 14228676692)) (node (lf 1414164371814563866) (lf 66527500755045) (lf 3457383) (lf 126459138850916))))) (node (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (lf 104466155389082) (lf 62129454243881) (lf 3457387)) (node (lf 14295441555) (lf 98531217785703672605851654) (lf 69826438324327) (lf 10201194520)) (node (lf 18143888220177) (lf 8265082710607389065360) (lf 70927023841393) (lf 12885426228)) (node (lf 26941055131661) (lf 53332555702301) (lf 3391797) (lf 15302418532))) (node (node (lf 1122313) (lf 35738356211743) (lf 132506789404873) (lf 3506553)) (node (lf 100615985488019) (lf 8560262142083443753096) (lf 111225898279995991730552880) (lf 105563585773596)) (node (lf 123705863905425) (lf 53332287348821) (lf 3227907) (lf 105565330604086)) (node (lf 12819226791) (lf 69825498701915) (lf 3440961) (lf 126457259802696))) (node (node (lf 900812294115631238) (lf 140200686117039) (lf 7449976939) (lf 1105972)) (node (lf 32437673631771) (lf 6241755205) (lf 1024053) (lf 105564391079976)) (node (lf 15302230178) (lf 53332287234073) (lf 3244303) (lf 109963645616186)) (node (lf 132504104607919) (lf 106390194929469984315408416) (lf 3539273) (lf 16107823216))) (node (node (lf 2214731785) (lf 1630403) (lf 139104127639725) (lf 15436144742)) (node (lf 2214846491) (lf 1712209) (lf 16712016089) (lf 102266124582956)) (node (lf 57727112241161) (lf 136903762026649) (lf 3440927) (lf 13893107776)) (node (lf 855785096552431766) (lf 1892455) (lf 3490139) (lf 126458199326806)))) (node (node (node (node (lf 872488965) (lf 136355548954736) (lf 872488965) (lf 872488965)) (lf 16980074669) (lf 62129454227497) (lf 3342703)) (node (lf 14228324498) (lf 8486466157489704943750) (lf 132507192090855) (lf 123155503644696)) (node (lf 53328528777233) (lf 1531274456747122756) (lf 70927023808609) (lf 647220)) (node (lf 11879686315) (lf 139103053766869) (lf 3359031) (lf 16643981379))) (node (node (lf 22541666230281) (lf 34638576148527) (lf 132506789388457) (lf 3416479)) (node (lf 1253401) (lf 1679555) (lf 1085498367919587536) (lf 117658213859356)) (node (lf 8264866511433774596240) (lf 53332287348809) (lf 3416479) (lf 13893025846)) (node (lf 35737416622125) (lf 69825364451415) (lf 3547567) (lf 139651399532616))) (node (node (lf 42334217805837) (lf 9371806279240076607646) (lf 130857723322538) (lf 12885426183)) (node (lf 120409073868947) (lf 15906513101) (lf 2089209) (lf 13892911144)) (node (lf 56627600613411) (lf 119311441764553) (lf 3522835) (lf 117660227125306)) (node (lf 132503030800529) (lf 123709622460577) (lf 3342667) (lf 16913129596))) (node (node (lf 10805715081) (lf 97926681079912863791333380) (lf 139104396091597) (lf 16912539772)) (node (lf 86441664369572614550798358) (lf 53331750395921) (lf 16980484317) (lf 13892943916)) (node (lf 11879653543) (lf 136903761928345) (lf 3260711) (lf 125357211287616)) (node (lf 106115288604825) (lf 1612349146718330950) (lf 3408225) (lf 139652339056726)))) (node (node (node (node (lf 73735) (lf 139654620758136) (lf 73735) (lf 73735)) (lf 16979959965) (lf 66528037642281) (lf 3457393)) (node (lf 47830433718291) (lf 99135754527527676485877828) (lf 9372026984762365821102) (lf 136349643374616)) (node (lf 53330676293649) (lf 120960776315076) (lf 70927023611969) (lf 15033172020)) (node (lf 3288719399) (lf 139103322218701) (lf 3506487) (lf 17046683715))) (node (node (lf 79790579942186610048679940) (lf 69823216705567) (lf 136905372803273) (lf 3441023)) (node (lf 10330573015638421454856) (lf 1925327) (lf 1085498367650955440) (lf 131951865233436)) (node (lf 1368227) (lf 48934106505241) (lf 3514795) (lf 125356540198966)) (node (lf 26941055115281) (lf 140202833862875) (lf 3211591) (lf 14362992726))) (node (node (lf 1302673) (lf 1441222253865320496) (lf 62129722662957) (lf 1695879)) (node (lf 18143888236557) (lf 663631) (lf 2089191) (lf 125355600674856)) (node (lf 56628540137507) (lf 123709622509721) (lf 3473689) (lf 131953878499386)) (node (lf 1499191) (lf 1013431976714698912) (lf 3375445) (lf 125358553464916))) (node (node (lf 14027071633) (lf 125908377215173) (lf 139104127393965) (lf 92369177608216)) (node (lf 14966595743) (lf 62128917192721) (lf 70927023595583) (lf 125355869110316)) (node (lf 1400875) (lf 1558297154291458074) (lf 3424553) (lf 138551351017536)) (node (lf 864792845495894168) (lf 1071984270166769830) (lf 3539297) (lf 136354475212896)))) (node (node (node (lf 1122439) (lf 35738356244535) (lf 132506789404901) (lf 3375481)) (node (lf 47832446984211) (lf 7969930299079227113608) (lf 70926084202545) (lf 94568469331996)) (node (lf 123705863954585) (lf 1540279456911376406) (lf 70926621089857) (lf 16643981364)) (node (lf 91277957943850287122169894) (lf 8265136760400524181660) (lf 3522875) (lf 116561655005256))) (node (node (lf 110512261177481) (lf 106115691405471) (lf 8855486620552901755048) (lf 10201653272)) (node (lf 101715631349897) (lf 1053962173398220994) (lf 991317) (lf 94569274638376)) (node (lf 15369314467) (lf 53332287332377) (lf 3326217) (lf 138550679928886)) (node (lf 62125695672337) (lf 1843297) (lf 3408201) (lf 15302516836))) (node (node (lf 1433759) (lf 869299194036617376) (lf 110016824868412175078228012) (lf 15033171975)) (node (lf 10805813403) (lf 1712335) (lf 1892535) (lf 138549740404776)) (node (lf 8486285992611741450374) (lf 136904298930389) (lf 3277083) (lf 12885450816)) (node (lf 170427993604118) (lf 130307766132933) (lf 3473751) (lf 138552693194836))) (node (node (lf 1237139) (lf 1026937276964839618) (lf 69826572574827) (lf 102264782405656)) (node (lf 18144022470681) (lf 132506252353741) (lf 14093889002892771967038) (lf 138550008840236)) (node (lf 129205167055019) (lf 53332555817045) (lf 3457325) (lf 14362001475)) (node (lf 172627486793770) (lf 57731273498697) (lf 3506535) (lf 131956697071716))))))
set_option maxRecDepth 524288 in
private def p2484000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b429b40018c5a00022d8c62d0b61150631685408a8718ac2a145af8c5616d203ec5af00f915ee2d7857a8b0316bc2c045c18c4617022a3c62f0a8d1676317859c86ef17d41bb45838bea17822b5c5f50b89152630c8548833f18640cf40158c3200522b3c6190c2d153e30c85fc8a9b18642e141358c6604d2225c60508951526303844a86ef179c1bb45478bca0dda155c5cd0555067e2c1819e826b15ac09a40ef8ace03ba03ec54f00f901b62a6806c80a7152402945438a86014a299c54700a5005629980148a5b14b400a48c38a26230a48ec91d123d237e20c88de91ff006447f4929865a166a45bc513116d22661338898911b07cc2f8488b83e6222a0adc01b02b5123616e848c85f30b5c17c426d84c209b2137c26104dd122e16e848a87670b6c1d9427184c209c201cc017007100de00b8036850f00741434285803a0a122eec267111909ee132827a808f007c0234043803e010a022c01f00890c2616f8308860f0b7c183430b85be0c2a055c021015502b601080ac82bf008c0af4161804605821ddc2e3077509f6132827c892f0b9424b449985ca12621dec2e307790ee617183b8851f099c147428b84ce0a2a24dc2e509350a36133828c81070084041459f89020fc22cdc09d0639149604e874e8003149400045698b5e167a2aec6330b35149e06680010a4e157228cc6210c3d141628c850510250296052832287631d2c2ee43af87620ebc436411980a604642a1862b0ad1093e02c8057049d249e17182df07b124960aa848107e9248e3a8875d07521d3a48fc91f124509fe132827e924712dc25c82d5089a0afa490c2d1059a0a72120c243048201820e5c1cb0836102436c491f84ca099c14e41cb8d96102c3d341c58396071248ec2e505be12da48dc2f109512466013816a922f10b41f245dd8c9a01821d2c3a5063516ce30e85b28a7b187429e45bd8636176c2de4531878614c42ee491588de13c2489c43909d5244641a82588b9f173c1554845908a0962487c40f02d924360f884ea92170e3c1bd490985e60a6a483c36f087a01041514905843e095442288fc920710dc480c36909d523fe04c8095107923f604e81dc91f70a0c1f948db868e238a2adc34711b5155631185548a7314e42ad488f837a223a47cc43311dd15162a2805291ef075442680b891eb0274437c86f03b923ce1a481bd11c923c614183ee91df132c40248ed843a097a475c4c1102d23a6260872291cf201426587228af3169c2c988cc8a6b14d42bc488f8a3e223a472c5210222223e44784e4907f20fc0b645778c4615da41fc83f0aed238e17883c68b97172c15548e18212096246fc115038600d40b680b90af218642ab48db8216236a46ec34111b700d405c48d9899a1c8a46bc2130e0123560a8822f03b515662fa855891a720fc2aa48d1868a1392467c34b09c923360aa81da9197006400d81de919310040aa8168918f0554206816a918b08a428a8256918712041d484a7063618442edc6330bb5230626086a0917f04a41ed48bd8452095a45dc1db07d30fa427d48b988c20f920e8c1d1038e018245bc481075213fa45ac1dd03b6027c0ac8157107922ce2408407105122c60d481a302e922be11981dc915b0c041ec45c984ee0f922b1c481094514de2e482aa849b14dc2b1424b84960934030423f8ede11a43b9423d847a08fa455c3a909f922a60fa843d0be1229e10a87de86d70c041b583da8493091c124806090e704dc0ba45f990e617e2452c4cd098e1f7a451c08b0d71228638f889f899a1f7244ec8930e26226e26487189133009444645618c5e158207bc3d107b603dc096489785a60b44278489586da13aa449c4cb099a1f5a448c007028d223e420825c911b1344269828e911704a41b680c29113003413282670545221e25e8718847f08fc030488585be0b8415245f186de13aa2b2c5390ac915fe30c857e838b071403045318a6217c2441c2a505460b2c185477d8efa0032440c301054921fe1b783650fb921f632c87b300c121ee18083da8e8b1d14326800c90f31c64216871c8c1707340ba456f8c1615ba428c85104ad21de31085ec90eb210c2b948738c661842438c23309f921be059858f8b1e18cc2a8486d80a60aac2a2862d0b9121ae2d585f38bea17ca434c6210c21214627d863190a218c2433c25910b70ea42d6c5ad10b613f229dc31d0bb614ec2a880b290cb17e429d857302d117ee31185fa8b3314e42cc4863870a04441e146218c6618c207cc5fb0c4618da054c6230c41020e07c8083015121861d483c290bf042412e485d84ba161e2d2852f8a5e161c0ea485b8a7218f242cc6370b27188c2c94857863a215631b88538c461772428c6330b45213e19c87a08b1b14e42c6484d8b0e18bc2a9454b8b7614ae029852b0a95212e08a8258909318cc2fc484783b621162d188438c66163a420c621107f188c2d3483d8002014c292862d0a8914a600085278a52149a41dc4cd0f3d20e626587a4906f1e94265870c906b14e42d645d98c5e1762419c39309e120c63d5882f89821c32416c3e3062d073e18281cf096d20ae317858685770aec006482982aa0fc2413c0a107560c72412c2ed070e0f1a411c381074a0f0a410c82106620d143d048218fc60cd43d1481f86620d24346481d84ee0c5a40dc1bd04ad) (ReplayFast.packedGroup 6 0x1d5e25c84af0346126a3a8c3330a82168c2ed831c8e9f19341f247458e8a129a3a3c45709491d162fc83ee8e870fbc2ff85830635158e28985628e5306e43cc46e7836a26722bcc1c3045215e446246c589aa07da326c89704f5166e0dc894c811f26f43ac808f0cfe166c4de87590c9a1d1c21b8705098e1334265875b0e9a1d4c352c27711591936047864d0cfd023e0478705099a1d3404387448c9b22644dc86c5006a26f43ac808f0e0a131c3ad874501121a940a281d50426162c3a18559021202e419b89c4811f26fc4e18899135a1d5c04783f9000e26e4362864d0e0a132c3a9842108621d543a389bb09e20e4c3948751135e1b9c0dc84d311860cbc3a749bb811e1c14265875308621d1c00389b90d8a13bc1ef831706ce0d7c33f808d0ea2188c10a8742935b023c21589ba811f023c33f89ad1132022c38284cb0ea6050410c49ad811e19fc44c89bd0eb21d760f9836709d5023e4df808f0b371d5c4dc86c5099e135426884d30eba1c943aa874f0627027420381550902077c4d183f0811f02bc003808f0b3627043ad83130e0a132c3a988ad88d20f922cdc9c709aa1c944dc86c5099e134426987550e9e055404e81df135a165c3a385590b0602cc18e859b01fa0e8c45649c7937a1d644e38747064a02bc00389c90e9a1c1404684c709961d6c3a9839d1039272619689c4938f0d2c19b8759138b134c3a749c38eb627062638704937326e44dfc759137b130438249b9937210cc4dd49b9937226ee3a984cb0e091ca63a5838f0e5126e64dc8705099a1d340f88143027e1d14044821893732264269874f09aa1c942758325099e0d7c1b387510cfe04fc04e859b0e8a178c04485390d4a26de08580b293330a0c4cc49b58b0617fa461c2f1099e134c3ae874f0506230a12ac5a704a926ce0e187989363212c12e49af82820aea4d6c15513570a0c4c549a981260e8c317483f907e0972491c34511c91ca61cd87288b371d3c491859a934f041412c484b8ace16a22a0c517109503ae11481dc81b70e8c07e83d480a3036c06e80eb00a215042a2454b87e20fbc0a9854b050926960aa88cd07ea268e2a7859493430e2c1db83d4933f00a405c409b8136025c41e499d91921df42b9499b8b2e160c18e4999881a05544cbc3f30c021664466486990d2128a4cac40d05060a6c17384af08f60fba4c9c3a909f1264601a88c6931f0c041b483da91bb042446e498d886224024c5c6c903bd26262c18596930f070c42f4985846622ac42c88fc88531c34214871a930708cc4668859123d0886118822f0a65039e110825901ce0802465c1b30456095a1e9c3a307a5044e0e0811304b91926465864893031304360497f837a1afa4bec4bf0fbd25ee3e7800b0012181a4bcc3a309f925de260871292eb088c0e182568c571ecc315497388d213c23cac79512e311a4239896f8f8e002c004800c8f2b1ffc3df846f00161e524b6c71d08d21c624b5c6b708d21aca4b4c23b047215124b3c11104b12596111877a92c70dfc1e142c185860b04187496185ae0b6c1e2495f8d42255610b86e28adf0b7416d84f88abf0eb44aa40cd899a1b0204cc21f04b2168c421855d0c4222bc0ed81ff0402256427e84fb012a02640ce813306ea03340ad856f0abd2576360895b899a1b424acc223123d255e24084f892ab08dc27e491784ea245a4a9c27508460f924a8c8690949253e01380b8929b15d43cc48e1844623822bac52f0ae9252e084885c92931354372478b8ece1e2a3a0c4cf09aa1d024a3c41302d9251608a885c928708ac1168532928311cc232878c927f088c455478d8e221e3249ec11502121ac249dc5db0aa124e62d68256926f22ac399493589f224ce42a831a9263088c497c257125b18c448f492b85e60ba4415491f890213ea46fc5330b6a0a1a44cc74d099a1c12427c2130df920ae1d383ad10d91e6601a841902d904d60bd81348f2b00242e64791899a1da23c6c00b0012179a3c5c00b001217a23c3c57b0b8d1e1633d84cd0d151e06004800b0b711df642188cc8ef706d412b4761919a21d40b44729801600243a2462b801618aa385c00b001217f22ebc17910790a9e2eb85ed061e0f1c13482e7054d1bae05a858f115d1b262cb86838b060c7a330c15503bd196626884d30fcd195e46980b88ca70edc1bd464390561642319c633109e1a12319c33506961a32317c32309ba0a32316c0cf057118ae00486188c470d1c46f461d85c22262006c6690019185e33086168c0f19bc30346058c7e18122fec66d0bf917d632585f48bd319442f445e78c8e179a30cc6590ef9179632e85e48bc3199c2f045cd8cca17322e2c6730b89170e32085c28b73190c2dc45a18caa168215fc657057d099e01282668bbb0b842ee428f85c20a3a145c2e105150a36170828c850f0b64143428585b20a12143c263050d0a161318284857f194c15f400b80160afa004c009057d00363c6800c8c2f1e1400646078f2a0032302c683001917f63c8800c8beb1ca400645e98ec200322f3c70b001917963c0800c8bc31e2c00645cd8f0e00322e2c7990019170e364800c8b731bac00645a18ef6003215cc2b90019099e133800c855f0abc006426584ca00322b8c5a10ae114fe2d0853e855717a415540538bd2014a2b6c61d0ad916d630e85b88a6f)) (q (ReplayFast.packedGroup 6 0x129a533c1c30a2a161c12b4a59800e2964532c4d10f8529662bc82b4917b18c44fb47c786da22f23dfca590f7d0ad638882b505cb132c3df42b58f8e298c17282df056a10ac2574a638f9613043884a61843e259a52fc20d0f9d29764fa8628924f0e4c1e848bd8252249a423c1b50452211c45e48858082221215ac2b50f9e296e2638710856b0ad415b8a590f292416084890494b3132c3884a5783fe16742c84a5589961c82304c4810e45117e05e87a885570aac304845e94a71c740e186c094a31db43b987630ef2287c3b84a4b8daa1b2c3698a4b0db124de49b8734949f293c52887fd080e1ffa528c401081e201a527c6d70db60fec36c4a4d949a103c20c87a4949b1ffc20987a8921300cc4844a4b8db6287c3704a498466076a523c55b109b21340ea4a4586c62072521c4b7059e12c2306c4910a05014e029860c947300d43954a3583e6225250cc90303e6235a4fac58d03a9278e18a83e493b72014114873687130e2408883a9065e27524e7c46b08c225ea4cbc58f03b909562bb825492eb0554200899692e30db40fa891292b30e3c278475988d61d6249fc513123d026628a80988e8310343a0492b866e286248ec2db125511fe16e847e922f006c4ed409b8032026a1d7c2db075d20ae16d882a9107221444148f98a2a25d246cc329139d235e21b891c91a711ac48b48c98a2e24fa463c51512b1194e1c58652918713544fa47fb88d2278a3c0c46512e11bbe37787808e171f2c385428f804a0a3a146c02505191f4609d815e8f2f101c461478783e613aa3a0c8c70bbb1e1c14d4299899a1f82098c07f0185001e267800711b21f82003c4cf11ce04c4267800702821e5a098c4cf05321b8433985dd09a61fbc268880d0e821f443fd869b017a04c43d78845886220f613b829d054601cc02147fb8116001a3e8c29902911e5e04485c48533133c4738007099e022409f85c4827b10cc4864007899e1d0426987ef0d7a001c39182990ff607542c585590d4a1a6c1b3813d0ef223e4486413d899e1d0426987ef0d7a001c3fd872303aa162c2ac86a50d36021c2e282990fa21e5c088852310ba06f409e87008fa307d40ea869b0b161564352479790261fec0ea858b0ab21a9434d836712251a9604e8333136d19c61788405052d0a662678723147a133c51a88190e82134440684d30fde1c8c370813102aa1af400387fb03b619c4088821f011e083c38081b50532055442e81d50a461624409853502d2232420688050d4a1eba338c15503be027434d877903e613ac46b829987f205542658805085610c440987af03720a0c0b4857310920fca134c84503b504c61b183670f5e02f434d40ed91a602ca003c4cf000e1c8a05ec15513b1001e51c8007099e19cc2ee88ef017a1ebc046874102620d7c26784d30fde134440687d10ce21e5c521831704d229140fa81f301761b843bc83db05ce07542068155050616142c588430ad623340ef829901da089404f8033005a20f2522c4cf06be13ac1ef88331481290e26783931483131c40c40bd86be09dc21882a3011a02f44c64a3f80ae00ec05680c291df133c4774a399472133c4734a399472133c2e284cf09a220343a086e102aa134c3f780870e461a6c04e81df147b14bc2c84a3986be133c35e86730bba134c3f784d1101a1d04219890d0ef228e40fa869b013a042451587af04ee28ee0b982a294570a0c19b80b31456154251cc35f146f10cc2754a35899e131c3914a338e1a287c38a4a3185960c22517c32f09c21faa516c2831457176c18f4a2981121ae2513c4df1011213e4278814944b09dc511c43507c90a2e012828a94430ea44d64a1f880a12043a14a1d8bb60c6a08bc2f3022e0f1a50dc2f3078923ee1ff88fa93fb142427c41cf896212dc1678077060d06a60e681a902ea011402c81cf060a126c22684b8835307340d483cf060a097c0d38161008a21ca225c4b913fa12da0bec47d02fa112a50cc283013a26e41f745f98bf2129250bc1430de908ae115848909f52856106808e942708440474a11859e0c2a507c43d06d22432506c2331155282e3b581bd0de528263b481bd0de1281e105808e940b131c501c4c30e312806119891e93ff21cc0b041a9897212dc0d489fd889a126a4fdc3fb07e127e60de867893ef145c45549f589b6138440b83a90fd527a608a89e893e700ac05c49f1808e030a4f7c4c70e2d1d461d487508e870a0c19783a90e8524c628a893093db1f2c23284730e1527ae3e5846f08c61c2a4f4c035068e02e2040c08106f521ee1ae887a93cf0e041d383c293cb0bc41e0456d8ada14ca4f1c41f07c92786008827080cf01a403383c4917b142c45e49df8c6215024eec5510169276e0a8814d1079276604e8337135524761b48301054a010c0378071131e0f641bc891c93af14e431e49d589fa21dc1e149cf813a273a4a8c95109f5274e310891e93a310ac27549c1890227024e7c283063d27362078168939708ac242c22d10d911fe242847f10d9272617884050ac5271e0a583f4938b070c12b89c38b4e15dc4d949c1923e26fe07c83f4937b1014141829a937712041f7459f87f6167a4dcc9b5064126b617883c490d721ac1e2499d84f60f924a6c65704b5230e0e18168913308a40ed4799822e096a3adc28312651d6621583e50596) (q (ReplayFast.packedGroup 6 0x2bdc0458aa495ef19b44008435054604fc1324ab981161384552833b10121fac1088ab895af10ec57b482187ba2272244c3a90a2e1c7c32287090e1e1c6c38686a110421024141875b02221d0c50e8487091217b427e8a1b045a2b5a58ccae90fd52c5e260871895731eac55c808e962b2b1c38d4b1395e21be2588c4cb0fe1218e1938862961f131c3bb4b0d89961dba585cb07161328143904b0789962c162638802937323ec197828313712c0e2188b0189961b5a57fc08b0d412bf626587fe95f7132c3f24af98d6a1adc50f86a895ef0c0c152494389aa250a57ac9f50bee26b2579c1c312612bc637986ed143e1bea577ca5d0e2d250e4a18a271286137c57645ad8b5a259a576c4c10e352b664b2895495071c14464871492872a0c56141019196040412c894304b92a0e541887e95af0b0c411886c80cf06dc0334a838a2e2b8c5418ad915062b5a574c4c10e292a0e571851701162ba436e8a830e3d2ba654b89810a2e2b8c04584e115d20cc420584e50c5220d4460811109822a8c575c20f0dc52ba636987150d5e044442e8ae7841e1bca572c277085a0a72571caa511412b862ed8a8495bf131440a4add89821dd256dc3a906392b66047822301161ae44b385a30c42230c27e4a838d7204445588a830e3d2b5e26086c10e0a102c56b84e10e292b5e28b83311192146628c84e495ab161c12c496385ce0f1a3d9c3a712c5121655187b28533121456a82990e452b562428723090a23aa569c7d5099a1c5a4ddc4051375121626a848495a31e443834acf8e362b3626687d8959713342f34ac9899a1c5255ac5170e2a1c3438986a107522ad2563ca330e392b162668618890b1214561c717158313043fb4abb8be6189a4f3c4bb097a200a242c48510ff2a7c3ba4485956e2aec3ee83530fa20ea426f880910fe1eac141866b0f1e1f2428b832501162abc088831b126a176c4298487091217b431b89e714360b0c24284fc95730ea455c4abf810e17f255ec4c10e412aee55b8abb06ca25da55dcab715760ea4260871306a61c5255dcab70a2e137c19284c10c8a1c24387871b0e1a1c4c20483530e2a0a0c3a1808b12660c6c24384890d4213f42ed8111045a17b416189e7143621b255cc2831266232255bc30d097e228255ac28302220e142988a9a956713143904ab1898e205214cc36705312abe35c83670d591f463f583670fa506960d287d080cf019c0b64aad84c62a6c3bf4aab8c3e18844fb4aa98a421394314858d03aa1c52472c1b511c92a9e237878c9543083c5504aa5897e25da551c1b504b92a8612b8259036a044434f4a9f89821c1a50dc10f1435250e0e08942820304040868532953b12fc389437f87860b0c1bf8536934f08b44d34a9b87520c6a46fc2d911bd2a6631089f70efd06ce29989430366096a547c2d1151d2a5e2608a9589761c82420c84109c92a4e31088c8952313042f34105820a0f0a547c27b0ff5215e1d488571155279628989e4951b13343ea4a8b92ce2a2631888c8950f044428b885c950b16140ea4a83841e2a0637e885d836a217253fc5a312cd234620d88d094fb1174027818c94f711ac230870a94f304fc2fe4a7783ea0d6c2754a738012002c2e64a6f80f212c2535c2170cf10cee535832706761e82535c7d3065e1e7a534c08b0d45299604586ae94b70e6c52d4a638012002c2f24a5b8012002c30b4a5980160512514c279057e0024005826493af00d447b45e18012002c2f04927873611cc27848e384ee108c3fd85c90fd21e041c78688910b0c8c3f5486b871e27b242ac41b082e1ea2425c4c90ded1f3e3ea83990d591f1e29188e28f8708740f347bf837a0454291825c8f770e4c3a547b7822a21ac12c41c587be13c205bc0b70389002605b8008801702dc0054241816e0902125c0b70495092605b824883a302dc0e8423d816e08f2030c0b700c111b623685c88f67083c37e479d842a02323b3c38f07361c2a3a5c317112e09f2397c20f0dc91c46039807902e91b3e51485fc8d130d3c40e42e5886e13aa171c0fd01650b8640484dd0fd50b7e3ee86b9073a2052161c3c305860f1215ac22304b102de5318a5b0f9e0b7c17180b70f7629ac3d9835f124d02de05b8a64855b0ea44cd40b794de0ab43b3800705ca0ad417082df143e1e7421e86cf0d12045438883330f660d8c15284d5004e1cbc04e8229016e275c45b4711856a001c156876714de287c3ce86cf0d1229a41d482291252215445b46cf85ca10f41b78884856f212c12d42ad855a29bc17284d10f86001c15a82b711521f1c52c42b78f7e0b9452d87cf0866243427883e5042a0c4404842ad8d9e1d2c52d87cf05ca13443e18007056a127415b82ad042611e421984d5121a134c39787b704661c4453c868914ee13342c987b30c6e0d7c5394a7985ca07c426987b7086613443e18007056a22544548a5994b21eea53bc8fd0e5d29d610f82568ce30a0c3384a73916e1eea52fc14b0126079a367ca5b14bd0b9617286ce94e30a0c18d4a6d86b60c8a3e5c1550b3d0b9638882e509821f2a535c4cd0e21296650f879c85cb1c440038a590ece29b434484d30f6e1f1c3dd81f314d61e742f8843105c929be26987b694db135400382b50e5e134426987c306261eda535c2b5143e299252cca5914d31354397484b9096) (ReplayFast.packedGroup 6 0x187424087690452145c19d86ad06b7259c2d188430c4203ac27f88b701260e8c19187d286771da41088217011e2824498432786b60dbc3e9879f0452145c193875f0d590c9e1d48211011e232431d858309a229c43ec411982322b4a091c30b00b201e44ff871082332b8c08c8327099a2b4208cc9690452043457181f50246133408c891309a2134c28b87150e3a2a2c38d4119899a0462091c969045204345718ab509a22c3c14784cd0d4207d4489851706761c54020843d120e215c152809305960c2c09180c2961f134c5714ab586b60dbc266833b8d421c543868211150618ec2c18a9b05062622042c32503ea0cec1478084951722dc43b8862823303541ad836f156a2622042c041087a241c15282cb010a0c2a082c3ad020902160918085147d043608681190e2d246614189a482330464086876d0daa0a6439a89a910b713443f941199582043608681190e0d1cbe31d85ad8b062a2a08cc10d161e0434383872f09a2043414c8727023216b4397885b0ed61b1c3b8828f02aa132c3b789190ee608fc21589e312e524663b8849d080e294455c8277086215cc48c82a2964b27d431e4a8b865e29c2534cb0d0e0d27961d4832f13c9216e269872f821a1c1c56e810d8532216c086851705321cbc59287030452134c54585a30c4229a2545c2290a2e2a2a534c8ab0e291cbe3978299162e08a414c872f164a2c5c0868b2914d2168a594c51712ce2bde26386ba8e5f0a64397885b8b5a043426986d30d8608a428b808b0ebe1a72397caf70b5a0a6439785170e2a1c0c114808b10b62a2a550c62111551cbe57b810d0a2e16b439782291542023c0458a690b46259c35783a909a229740aa86b4954308a428b808b14d2168c5504a698452145c4218621119a22ac32c472f95ee16b428b829914d21c9404586a30222161c551872e94d329a428b8967164f168c310893695ef134c0864a8b92ce1a824d4c229104f28f44664799886217223bec11115a9043657b856f15ee1b0457b810d0e3d198e28b8a8a821b1df4114810d15ee145c2d684bd13521f9433183a9066222ac31e863b0c6e20d42cc85830152076c466882706362344272815111be05943cc49a9897a08a428b8715066222ac31b80a911a2139438683f9082e09dc4b683e48efb2bdc14c87028adf2a5c38f41b3935213f2086caf70d8216b4045831915ee0a6438f8703142608a428b815508161df446688d11182165442185930222153c2d1863707e604342b784fd003a0a141d685b503652c8e1c78a2895ef2bdc59185ac964b022c2d64b238a2e0a645778229114713043f588ab0c7a20d412c811111452c762638a9710292c5e263873e95ef2bdc26086dc95ef0a642d6808b15de08a428b84c10d720444134815509ba2022577c4c10e792ae62408ab895a7133438345ad8b5a2b4c3834ad98a9e20a2569c5ad0f21296e15681dc88ff11fc27d45ad8b5a1b042d6895a922324442fb45ad95c6296c4b485ad07522aa426685ad07522b4626987148b5b08a428b85ac94b7296c3508ac9899a1ab2555c20f0d3d296e52d8b2114b62c7a52eca4910b213f252dc96915c6296c108808f14ba18f44648aa989a61f4a52ec2290b32233458e4a5b95c625a428b84cd0422023c1148a5b119a262252dc8430b462b62509c4dd0e352626268871a92d30a64398829915ed25760aa840b07e123ee0aa8a4890c70ea443141c189961f5a08cc32503820d9c1b281190daa1db43fb87a30a22106c57784e490630e3c52d411983820d941b381190d8e1d8c4188706917b055447d483192d21dd4192841b14ba139208cc1c106ce04640f0c9810db9046614c832503820d9c1a9836502320c344b481e1117a20c4114811112d2219c3f5841b155122f64b4873d0e562344314858d03aa1c0a0f0c6a3155e1a7435786a904522aac46841c183c22b4a086c1c1021a096a0f0c1e115a1193e4da83f283c3257408c829915c60d6c19281e10c9e08a458b464f8a2e193c3e9875f917a259a327c1110a2e0e1426689d507521c520f0c36f06b61a8c35786a90452266426886b48033006400d81e08233022c5698ae306de0d6c19281190d8e1b4426884c514261b7a08ccae306de0a64564835b0e4e02bc3b1876b0ed2193c3af876501aa0c94268877102322622564cac9163e2c864528712963f13345594ac9962e0dbc1ad822915921f4c3cf8999163b13443ec4ac98452145c1088217011e2b24464863d106a1dec58dc4cd0dc52c5e3988af7899a1c0a4b4c5170a1e1dd22a6caa50fb913d60e58809081a1eaa1bfc2170de9046611c823b07520554141840d1536177c2ed854d0a9e17b448483f5023225a427a848706fd262614188cd13122a6a509c6cb0da61b641418a9b10a618dc4648a128efb08a43be47258452088c392477d8efa187a561c1c102d10a6614c872309aa0a644754ab990920fc214cc4d5053121fe3f284c30fd90a66561829910fe250e558871e90ff2a5c14cc29910fd122626588008533137c14c848909961c7a244c4bd0533138414789430532122440488010fd6228455c87ab00822bda55cc66d143e203c217846907ca04fc043826489132ae4270828f12860a64552848900822c5c57bc277086a0a8a244c4e10982122438a4ab981162084270828f12860a6455c8041010a)))) (q (q (ReplayFast.packedGroup 6 0x153c45e870d120610dc1b58301017e0a920b9c6e715d502e612884f300d205cc042801309aa1cc444e84c70fbe13443ec8193086602e20c9c2510da2064c2bc87da82e705cc389456586da0212034c5650cee15c434c88d70c1e134c34680130d16135433e822911ba1a3c034869512e60e741ad867480d3145c45b80690c792376009868b09aa19f41148393028619e44b986950a2a24b440d48d7891619ea307c4d10d25159633d825102c6183c26a81f7091613444e885648c1f19ec009868b06be0d44347868d0a2e131c34c860f0cc6232433a863d106a2594535460f8cfe084433a820f150e19e22b8c4c70cf5122e2658690833b1354513415b908615743108a4903fe13ec0ce844902b6122c2b8860e91a3035404848b5841e22d2465c71f15021b7245ac109130e25fc12e41a3932e068a456c84311f9228e46086b882b7056c524489b84222aaa44cc4cd02e51d6e19a875a82fb11540be4895803222d2440c23314b9198e111866290d7145c4d34867880220a2431c01d11bd215e01f8ad690631484468446d883e11b23e8c345145d1ece28488aa8f2f283c50c44f582c613d23c8c39310611d7e23489ce80d3050c41a80688eb3075438f443b8d2e105c33b433f897e1a5a137c013156d068e08480b282e7004c38f417182e212e2009c4cd1312133400940cd8a2a206a05cc1f51129004e1f380cd067e004c279830d0172134c1478ab3054e12cc13d8369120605cc13740b9819a0cfc0098ab309a6135438a81a3065a1c7438185150452027405c808f0876231a0d1c4330346225433d427f887209fa05cc21115d61a840de8109017109fe1b4830104fe0a723a7c43d1201068e0fa867a832710ac234836d0c3a19341808192819b068c06645a5837a252a0d1cb1f002616941b484d104a20cfc218861d0e9e0c0423f846903270a9425784b9007a064c0d181d28e9f135426685528a7f14fc38e474788e61bba2d2c4cd0b491936215846907ca09ec2ecc397122916962d28b1f061a226c21584690e9d169626685a48bab114425289f50c35169626a84d10aa5159634a867d0af21a4a2a9c71d0e0614fe2bc871a89670acc3ac447f8c3a235a21dc859115d0fa605e873682b707fc099c13302b50e16266871a867f0c3444e4329838624ba13fc89704fd0c3e25b84b908c6126a164c2c915d50bae17583ae859306f43a342c18c9a0a9e21788ac80db1704036426f88762202089c409081a1b72086c32914e104061948283063e26d41fa4095812a149a009c4f304a20c341c48013156503b64b184b4816b0c7c49d80b4817303b412d405188d210bc2594039836a251a009c0b907121c5c0288ae3002608a408240138d82045428b81010d42004c38e89110071004e1c28115067e127412c85a50b4e16ac2b085d90aaa17cc06e8013061d04061088100820b13543814101822a145c160825880730e1408a833f0a2e1ecc4318105078e04343e3871505ee1c341ac843d007215444a782a68073145c38486450c4211fa009c0130071014605c83890e2e2b8c08a833f0a2e1c3c32283e90d420e1402888dd133e134c38a88630bee17bc26488350aca176408080dd061e16cc164826e80a3154c2aa85610bb2169c06e830f04ba0964465811300260b240da805087d3145c1088955011e088c3bd82c18b4618842698a82852b284c38a40b98712021433d406993f2095a01cc33f061e0f1c05c806905820a5417c80390a7e17521c4c791114a2b8c04284cd0d161f5408a85170712023c11182b50b4618844558aa887131f5428b82110d5a1354398822912ce168c31089f715510e0e04e8a5a86ff25cc54787fa86a70dfc358410d87060bb41e34085810a1c8c042800702190a660aa8796824700cc48b410d810a23aa075c229108618841f48898810b021438b80eb010a1db414c873504520434091836703ea134448987f30fea14544e98a848247021456040eb810a1c5c546808581d61c1c0758085021a0a641c4876b06a60d9c0fa84d1122618740918a508713134c1a9cadd01d703ac042810d05320d4c269875f0e421c0c11488a907111df604385e68713145c38a870d07122bfa3afc08506a603ac269875f098e1fb41ad808b0d751d7e0758299162d0d4e075856f163a03ae042810d053203ac1a9836703ea1344489861d09a6048c58a44ff95f21aba1a9c299021a021407585170e061c7c11484ff0d4204441a982590e2a169c054875f0e1a12f438c82770d12288c1c789408ebf145c1a284e50812284a27fc08b01090d4e114851710cd03ae042810d053203ac1b381f509a2244c30e84d302460c9c04583530a2e08a43be435386ce07d448984d115f22992193c73904e71cec3998a1f0e55048e0fa8367008210f448382a504e6048a075c517010a0c9c11488a306a60c9c11480850a2e043404584c10cda1ae44b385a3108618840758093099613f440083a30c5e09dc40e886b14450d4e1938085061a0d4c26087d106b6022c557435b8a2e08a43af432785322bba042c085064e1c4a042c08515660c9e04288a482332c742b740858232043457181f5064e0c9448987db09a21f64240861d12d21da4114851706b6043457181f5064e0c9448984d102320a643568b0f01090c9e4b481190ed2043457181f5064e244c3ed84d10fb2) (q (ReplayFast.packedGroup 6 0x193632b864d0f421e8c54488f88caf1fa433187f48c9b270c47c44598c9a134422c851515e627143d3445989a2201c26a84588c9b05b4326425384a61b2c36983370cae1b541c184d50d85195e00986d104220e4c34e84d112e61b6436d8515125a22d2129c75104a6195c38687a30a2e08444a7465784a60ca401a8211127a161c28b88f70e2d161e49e8656864f0c9c39a425384220e4c419897304a61c343d486a90a2a1752129c3dd006a094c28a871d0fd225ac19b810911ed094e1ee89c50e3a17544b5403991d6142c0348039011e20dc00982530da61b442c387f18daa198e4ef88c88b0f0efc41f425384a6161c2eec5170b79161e2c381150b7b2c4438b45878b0e0ad42d1862109961f9446487f08b0f1c5438b86630b0e257a12ac4f307121c4a129c035121e004c01c894d12ca0d7c1c984d112c60cdc12a80fd04a60f6c1ea82e70746177426587fd081a0a0c2de829a8bbb1c644c48413050617744a34255802625944b18337006a275c128871904aa255410c8471106525960e08712929b00d444e835f0726258c19b865701fa04241ea83a309fa18f441a896512be24e426582170ded24e626586b28caf195c12c490f92720ca449d8911121e1b4c36a87b785e20ea43db490f92c600d40e188f90b46169c31085771192243c3f8493992721b5c26586c0927300d444e8963066e24e428a8910927324441c9835f0386253407e83d5074624e24b1c7e509961c5248bc6af0d4602f435a4255836a09544a3489b80261f6a01cc89d0f76084401c870d0f461aa428b85d4807322743dd8211127a0ca401c85170daa275c38b4039913a1eec108893d122e2c04108803504b2169c2ea85770d6600e444d494f8baa1aa249dc5170a2a1fd2497c71514421c5a48bc58715d5244657e871c91d7142c03482230452023c47584d30026041448084d50e561ccc19b89110e6a045428b83a9122e25cc1be88270785245e268832692230e4c108883309a2083c4b986a308a21ce4372873b021210142408515037a26c4252490788d225cc275890386220f923a8c01309e60944368871307121934108820f0fb61ab437885150ea1240626a873091d708a446fc10509aa2376265873691af2c4c37a483f8daa1eee1af87ba904f27d42fb481b8e6e132c3814751836a252a2c3c6c10e32104c01a85868a17250c269850b00d21fb4268880b09aa1cfc04e87ad066e08a414186c903b9142e034850b09a6135419489ef098e1c0c38a8229070511ae23583e486530ca43d1832906661e823a7c7a30fc61cd405e87f28a17131c28546e784a2086a2bcc53f0db210643d3453f880a101c365450b8dce2c2c034853f06be135438182290c8e142c2698715115a168c12c81090d4204fc2bc453f8dce2c2c03484d506be02bc12886c10e0607dc4e884d10a7d1d161c480b88dcf229405f460f803a005c14d45d582122b520d9c621108606cc4574587836a20fa156c2ad11f915e61ca8317011209922b8c7150e061c5c2b2c229013a1d421e9c5410b4e15544f44329868e0cdc3f1419381aa023205fc26f0e2502e6009871280d301a438f8489017e0ca412880690dba1cf405c871f09e61a5c0428193072615941e9848592e6203a1e9c22914cd0ca619480690d2e02e40438a790ac90ca60348697017213cc128808503260e4c1b08329103a1592194c1930aca0f4c0348697017213cc128808507261b744b9880f0a2a0ca40ce43d380d21a5c05c84f304a202140c9839306c215943d586dd0446023c27087eb09be202427a828312e6203c28a81c3090226ec3a286010bf60b9c41a8637090a255c07e83d28acb01a42a9c4890e3d064e0348942817f01a434b80b9027e2afa05ccae300d313cc12880690aca02fc05c818f83ea28da091c71b0177131c40540b9817e02e4034818f09aa02ec26886d88177094405d84f3010a048c26884c7101605b61c9897282470944279808503260ebc26887c10f121ce440387a70452070c46284d30832168c2d387e7108615dc0ed81dd013e0284091816c832702ec0c981a1898e20420c9c0bb0386131c0c9873e831f01a405c80bf017613cc1288085031e0e4c26a83af09a625cc0d086c30db608a428a89d30b46206c35f8475106506860d084598e761ea43f482291331114e14184530b290ebe1c98a448343145424081c3080e1754419418f80d202e405f80bb031e1b7c26a89a90e7d063e03480b9017e131c05dc98909e6094404286c107ce02ec390839309aa25cc2a940bb87ce13cc12880850d82159428583af0e3a13544e8842b09a61c0c38a822902aa12cc05d838b0f1a11842e4870d081a0a0c22c847b0962113c25780790342063c0e94459937e13ea05dc155148a1c3405d840d05060f541d184fd0c72114e2a783f2875f15e4082436b890221242fd86110c6e1294253895708a6116417a83ae817f02e412884f300d21594042836b0ae2200c05f86d703ea05ca05fc571017e13443fe40bf80d202e405f857109e6135439b89db104d05ce1c981728ae301a405c84cb017d048e016812286d701a405c84c7017d064e2c388c4817f094427985650e3202142618721072602fc0fa81738e9e1d2a05fc4c30e42262412884f3010a1354360870304520e4c2b281550af21c7430e84d30e2a05cc3828a490b2a) (ReplayFast.packedGroup 6 0xa2438a40698006181200bc013013201ec04a801701b61bf438f806901c61fdc28b8217041e1ae40d1808e81b706140098069002e025403d809901c61fdc28b811501b61a242778a251195036e009871f00d2005c04a807b0132038c3fb8517022a1f2433582910fd6094c04782110d7216944a581d50baa06ec0d7858b045a150c2f980da81c70e4c1ae881c81b7174419983a9078a0b0c17c40cd8666218204cc0130aa50256009871f00262c7203dc01311321f7201cc09d06660ab2018c3631089004e2698013002e01a401884d5012a15c401c8b1115f6159446e403986c610f403d4031802e01a4057825101320d8c0188431007100c6018801300d213542b880cd01b61b4c2b286c281b701a406d808f04a62bea06dc517022a083c06d856510ba1b9206dc85d0de5033600985bc8133004c04ac4f304a21d12018c013002e09441378b0b0862134c018825506c601ee268827709d60a3c51d4031802e2c2c21884f30026094403480af00620e241b180398d8a13aa018c01309a601a426a85708027005c03480af002601ec018803908620ebc4c687db060211fc2348170807300c400b836900f6134404a80130072134c147809907260334071898f15f9033600b8069015e094457e830110ae03da04cc4d109a60a3c13f87da807300c400b809500d202bc23f8afc8063005c03d84d1002601a405782510a2a00e41d7898d09a61f6426a80310fa60cec0fb82290d5a22b40a181090b46282412d40398a2a005c1b4807b09a201a404a80990726134c26a8039011e1c9406d88dc80731454108881b058208a447e85930c6e132c01c40b989961ff204cc893012901ee00b836901720334075807b0132204203dc51501d6005c05c80cd09a2202c26a873f045201a403d86bb021224b412c40eb898e0252066cb07012902e64528095802e0da403480af04a202e404a8393019a1c74180847f0c3a21ec42b80e301ed033605c8017012a134438d83af0e320e4c1b480690a2a12041fd84d309aa1c54381822901b622b4047861105910266180861d15c9025600b80b9161210c403d801704a2086c13b819507c901ee1ca8a448073247c3fe403189aa004c398401780d2005c38f87ab0cd61e3c28582510072023c11180310fee045428b83470a82168c2d3855d0c42155410081ff0abe13f44f983a700f6025437e82170baa1ae204ac18502f6086406a852680f701ec05940318072023c11180950132142c03480170cda02bc1c9834d006225cc4078515019a1bf410b86b9011a238403f816d0b45033600b850b006202641c98095069a25cc40785150072023c111866d037a033449885a3101206cc07540398a1601a400b871f04221ae401c87f70a2e175400b80950452138439e4095802e01a43f58095011e094c0ad87f684a7088c331415b802e142c018815b0dfa11d441980988347088c2ea415b812a142c128818504320e6401880170a16121404a808f002e088c3f58069019a06f449885a3101222b4075c4df0e79026600b8ae2812b005c01c87f700d21eac3f5850b04221c7c35c835b0e7a137c4048337050607541d48a1d0b0900e600b850b006200e428a880f08d220cc5714039802e1c7c034850b04221ae4084820f0dfa00c446585a5101e0a9c2348897106609ea018c553002f134c129803911d6142c034809501320ca400b808f02b6134426a80eb0f421f8c28b803081d7198c39a809d12e6068c1ce86b080631ed43bf865b0fc61ccc3f381150a8209a42d185a702ae0564421862101d615542e088af09f613f44f9848707da247447f80310535056e194893b0cae0ad41e9815b0f6e1cd447e88430b46033450b415b89a2056a15ac93b0652137c0ad82b50286235a0adc7e30fce150431888c6802f0ca426a815b09a225cc108837d07360e3c1a9893d06520f4c12c85870b4616ac00b85f3056e21844568734856f1dfc3f187330fce298c1e183c704d211140ac891c82b71354194815b08b213440ad893b06520c9c15a8383142d056e49d814309a2056a15ac0cd0b4616ac31085f3056a04541d488b7135a1e9a15ac9d30fe5056e12887a10fc61fa43f38a0b022a0bc42028481056d026604a82530a160d7c1c9882d1065025601c816311d6142c03482b50ea2023c26a80990bba127419483d30ef6193406a8b11022a15042d185a7108615743108a990aaa192410089370abe13f44f9837504d2056c457815701291dee38a8717130a1c0a04cc32902c624ec32b877b0c9a035458881150a820264593477b86521c3438b8115150621dc497475186521354108864c86a7145c3f1873506a61ac2326c81b12c602741c181a30d6111663fa83830e750f4e39583290f420e0c3d142b584a61eec28540db81b623f44b140db9086164c2d1863709fa036c15a4353813a068a160c71515ce1694357425389a600e4475850b00d2004c3e9889d1202050c47e86f11086168c06682c1113500e6269803882db18844bc862e807323ac28580690072094c04783530da6004c36883d302da1fc21e9c35300261b4436d83d309a21b64419893108ea25fa1e9c4f309a2292a1a9c4590652193426883d30a2e15041a985a315261e821e9c4d50e9d0d4e1e98663006a11a421583530b46169c42485c1132a216a1a9c8e10ef60d4a1e9c3d30fc5))) (q (ReplayFast.packedGroup 6 0x2bb4404824f0eaa011434984d50e722614003404595da202402287a70e36223421880b8808b1c6c05c8013100e2bb41278755031e1a4c15586b504b6202c10a87710c460112155c8090d26042c0098807055626b42f68621000e21c421fc4d50e710aae1d48006831f0f74009880705e20a4457688090e361f043c4808b0d6a063c36c8579087e1dc40e18111043621742d485ab098e159c2f98823104a0aaa21fc3670e3607cc263880b09d6096627883df062d063e4048367031d093e38d80bb04b21a4c12786f90e36073c00988070e36138c10687710a46045442e804484b31c6c5768809098e202c1df84cf041a0212127c71b041e02ea009c71b0996004a11ec2150ee105960f982888027004c35a81330ee21c6c10a80ba80271ff438d81cf00261e9c21681330ee21c6c26687d90eba0d8c4868146802704cc3b8829102ca1b64217823d03e2004c275423d839e1c6a0b2cacf0e3605940e7c4c110110596099877108561d74349810b075e1c6a099caed0351039e21685c880d7087c41a85990ad229d412c81db03fe039c0cb806b02ca15b409941a99012030600b8006808b005c062880c8027199c2718007099e135432c80130e720fb40e681a90fe6073c0228367007603043ec825f047a1314127880b03560c3c24d82b3060d01162718013008a0fb20e7c1cd10e605d40b088b1034e073c12f41a9946a06a2022c1cd0d26011401c806f11d90c5610081ff018e03242eb403d83e611ac01e80f905121e7c18a87d709a210ac3ec8a35099e001c26987d509661f4c1d4899d0e5e11a43d987de862b132c3894289886e17c207cc1f306ce1354275842b103607cc1b384eb0856134414481f306ce134c268800709d610ac21b80f9062e0fe418a84cb0e2a1c343608283117a17fc2c1843f08a7130c390443f87261c5c1978a9a862b1b5c3d287e502aa114c46640f984fa0c5444b82cb117e0a2407c8a05100503e652a84cb0e2e1c5438686c1117a03e43d942898ffa132c38d403d8fb613442698289087e0efc1b3828f122209dc21883e505460a7401e8a10887f07cc3fa898d12210a26267881306ce1b6c0f987a9051213ac26984d50fd2134439d8807087e233424287f510660f7c1a94485875211fe2d6859688d711ac590836703e613ac21c8433140a2042235c1f31152134423589010fb61e7c3ec81d7099e244c0e6843912e21f8426983250faa1f4c1d48283041a093c23d847992661402127ca43039e12dc12f824f060d11ae0f98367121a244c219891088b3132c33240e3899e038a225c209011d038e07189428607130444340e386ba0c0c07183931066112c15f846511cd112e1c9835d112e0c5a071c0e3099e0fec443871e87f7132c2608800845b08b438f43ab8982191a181c39306ba207415e82b1060620cc23c820f042e239c1db89a112160204046811f01a10c0e1c9835d106617642318303057f0afc005800904ca0c5a181c35d07260c041e883b712e6239a0d9c233036503be1d580c70642214c07742fd85fa1d5a038c07100b20c0c225438981120e221f6cad307c702243b443d38bb60cdc04e88ad09ee0c821d7c035068e23da1c4c3890ef10e6605e87d2872b12ec00b438387520c821bac89101190b26260867a858311f41f7421b82220972044c70715ba086c04486c70e0e07541c1858484371dcc1ca876f08560dd41cc8776828f187401840898e0e022409f8b0c811317a404481470eee086c0a184c30edd051e0a3814314d1051e54f87750e0e07542c685e901121a9c0a3843307321dcc1608a450e0e07542c680870d0213c41f1831706a20d7c003876b05921db2160c3930582001a1ccc46913c613c21cac4cb0e0d0e0e00384d109aa1dc4171872686eb131c383435b86a20c5a1a9c393062d0cee18e831b0142218a193c1b913990b8e42488b285930ccc1d485e3063a1d8c50f8771013a137c39342c18eda13cc0428681021617dc289837d019a134c3b540f3843e2332055c0f301550aae25384a9088e0aaa029c2dd00a61232062c2530dba031438f84cb0286200215ac4c70e390a260d0871c818b136c062422d93da12220feca2908d5031627980c503bb001c36e40c5899e03120c3c5510d49033e234890312e5031615a82890dfa1ae406281bd019e1fdc291894b0e3d033e0de81a30fba061c38f8489106627b432980cf14f1061e39e808f09b224143f540c58d721cf4062871f09b21fac06cc84d0d490316407810903461f7439e87f7045a20cc1c984d913d61fac1db837b018a0364047820509ae140c40484ad14560f441ae87aa81b30424482821f03ba16442b0859d03fa061c06c42b792721a8215ac6e70513136c14442ad89961bda144c25305121bf415687f70346035427682df0e3e132c4008973101e06f42918944855b068c3ee873d042220cc26c808f0e3e1fac10f88fd0b2216742658201100203144f683b712150a9e13486fe8513094c4a1427f886609ee26186f684d3131c371425b898e1c6a12ac09d1455094e2798006845b0274111c4d90fd507de29c82e2834709bc0038ab6832b1a94381417b89821c720b8c849105105b63c0879508c61ffa0adc1c3082e210412b414f912e11cc1f240f7829e04d2075c1b515d5036e04e853a813305ec0ff40958cf6130400b407b8e36) (q (ReplayFast.packedGroup 6 0x9400f836f0549016e00280030042185c0d583e700d211ac2e28513003e048c009802300aa1184185813300ba016c012860509a6179450f85a1054a26141b1808f10fa08340d441ab800a000c2f3800500060eac17d80170bd206ac09182090b420c9c3ae843105550c9e00280030356048c10485a1004a00c4155c4cb0b99082600280030246096c0028003064e00340d581230756005c2f482ab0c0a1d7421582088557001400183b10bca0aac2e14459898e179a193c00500060ec42f281230042185c17d8a1f039d0bf64c28a1485f7001400182fc84b7133c2e241a9898a181a010c123000a000c0d481230756001400182fb0042048c002800303e2243421985cd064e05cc26186068043048c00280030042038e26985e4804300140018069004a048c071800d0f2e1684010801f1116181412d85c284eb02f40e740e3800a000c0918021003e01a444586050b8604cc07185a108b2073c05e85e509b209d2104c5cd0996179a071c12300d2001400185c301c6171426885cd0412073a268c0050006048c010801f00d2222c02e805b00aa00940188acb10f9038e00280030756017402d805509e6179c07184cd10f90f9e2308668802713dc00940bb87ce02ea038c3e700e112ce1f3874e89370f9c48b430f87ce0c3a1bfc37f002512661f384fe89270f9c27a448f91c6004a0d2c3e7034911b62368012891b0f9c527445f8ff6004a221c3e7096511064a9801283970f9c0e544278926004a212c48f0025108621080128847135c009441f89ba004a1fbc42500250d6e1f3844085ab137c00942d38846004a167c4270025057e1f3815e82c30f9c0b042cb87ee004a150c3e709310a3e1f3828e851b0f9c146429f883e004a11ec3e70885073e268801280470b2c01141a986be08f2011c023059e0b4c1d5866d004a007c00280030352195414f82a106c610c428541a9800a000c30b81cf0cd20eac336805500ba016c0d4887d00460b54169835b0cba001400184f70026287c17ec46b0b89073e1d5866d039e02bc230864109360bf20d4c1a9004611cc22f42ab875619b412dc2ab0265073e31f8005000608f401182d305aa0eac3368367062d008e1d5866d000a000c01182fa80d30eac336800500060bea011c00500060b2c30b80230c82073c33483ab0cda04cc02e805b00aa009400f83b10cba123432a843d11060d8c1b7861900d211ac3398513098a261412d448d85960ec432e83ab0cda00140018617039e133c33483ab0cda19cc50f82fc87630eac269866c85970eac33684d303560eac336835f07220ac402d8253077a0c5c16583d0864f00140018619075619b41938651121a10cc0d44327800a000c0d1861880470eac33680050006008c17dc0c10bd1008e1d5866d099e008a155c0bd05f9008e0e7866905660ac41d5866d00ba125c28a802305fa04cc33983ab0cda017402d8055004a007c0028021000612040aa82fb0c7e222c155861707761954289843106de1994191859f0cba17ec1d4863710e227f412d42fb8ce60eac33682090cca10c432a8275826619cc0aa8ab90ae6264212dc25b0761008e0e7866900ba0acc24b82b1075619b40998025004600141fb801304ea195424682ab8ce60eac336805b004a007c00280210006222c30b83bb143e29b432e427580ba073c1598497004a008c1fb80130ce619a413a8665041304cc0aa859f0c0215ec2cc805d00b601540028003064e29242dc8209076109d6099805d039e0acc24b802500460fdc00981550ce619a42408515075619b400f8005000609d415082a305f60c941ac836f07e2185c32e80690bfe160c1554515804a008c1fc840707ee199a285c1a90c3111861d580050006118423585e9002e19ca22cc3ab0cda103417ec4d10ccd073e1d5866d00ba016c02a846b039e21f427b82fd0caa191c1d58673002e1944336850b0eba10ac22c450b875619cc00b865108c2190424d801289ef0eac268866c85fb0acc21b82fc89370eac3368133000a123603484d3017a1972235c3ab099e19b2230c3ab0cda10e4011801f03e2182a22fc4c50cdd10fe23084ae870b073421784b8855704cc13ec09d15b5096e106866e826704cc325423d8c32073e26686468357191c0028003158906a62648664831f09bc30c413389aa048e1d5866c8173131c2b740458d2a1b6c3f4845f0e75004e56781230e36004c0c780b88027011400987f3035204cc3b8812302520e4c1ed871b047a06ac51a81ce847b048c00987f303520d4a0d5c2cb038a09f20d4c04500261fcc1b08ace831f004c3f98393008a0d8440e40458e3601140e740bb8356126a022c71b0176138c0c786930e36135439c820d0eaa1964003809d147a22ba009caed031e004c106812280272bb4404843f0e361d545668aed101208f4349871b02661dc432c804506fa004c40384cf0eba20340d483a910e218ec2f984cb13ca1ff421887a6849f0cc456d423d849e1c6c260804504b6202c1c287d907360e3c2f0823d0d6a042c38d837d0026201c40484cb0ffa11943cc87a7104e236a11ec25b101601141ce87d9034608f2022cacf008a0c9457688090e36134c3f3832f0f4e207405c424f95da20240d4c0130352201a022caed1012004c40380450353144c003404595da202432c8aed008a063e0d48770808b) (ReplayFast.packedGroup 6 0x13c227bc48110d2247a274c43d038a13aa090c121025600921cccaa5002d0a9615284f703da1cc40e781f30d1607c436884d30fa6133c04e833302aa077c2cb8559136e1ab42c986370fc20e643d988a6873308cc105874c854b073c27b81f10da207b439881f30d16133c1cc861d09d2134c3e980bd0f3e01c61808043854a01c40214399838a0c9c1cc44f7839e13dc24e850b007913de27b850b8e26133c3f0890104661d3410688a489ef1a2c26787e109ee1b4421c84eb0a1607141ac87d300722402285c79f09ee1b4421c84eb064a1a2c48084d30fa60a0c47e809d0d9113de34584cf0fc213dc21b84d309aa13ac3e98731064a07141d488cd09ff02744cd44f78f3e1a2c55480bd120113d60aa899110ea076a1ccc3990f3d137e26a873115521a2c19986a5013a15442ed831d0752094c3f044dd87160d5401044d184ee134226bc0730119134623688d311722964259c389103910fe212843e88d716cc1ea44618a46246a0b9c2830d0502660b9809880d705cc035445b82e6272a04dc173013511660b9854a844305cc110444182e621b21f3c1730a6d0f6e0b985ce87b305cc29543d782e615121eac1730b950f4e0b9853287a305cc44a43cf882a1b2a1e6c23302aa1d821e5c64311f50f2652481df0a4a19fa010c78b0012002c01043bf85921a5a1ddc4830362129a1dcc121004902961ab80a480b70c1402d436b85a61722158c32d07260c04234874a82e705cc38741038a0e0daa077c10301dd07f615881fc80830d9402043b7865a1f3a05cc4ed017104be1df812e87430efc1d0439f877e0e7a183c3bf060d0c2e1df830a876b0efc1dd43b1877e0ee2046c3d901190eae1eb808c872f0f54046439387a202321c8c3db0119049e093808c825704ac046411b8236023208fc11f01190486090808c871b0ed4046438b871a02321c4c38b01190db61e6808c825304a4046434d869a02321abc35701190da61e5808c86c30f3c0464305860a0232180c30101190d7e1db808c85ff0bfc046435d872202321aac39701190496092808c86a70f24046435186c20232196c39301190ca61b6808c864f0d54046431586be023216dc35d01190b6623285c885af11cc220417382e613043e442bb93ea171a0e2c369011905ce0e784c709821f240b982d70f360714343833705b1071626087c9062a07140038a3505b5071618a82d702e60c943e682bb07260d4c0e2874a862b0b5c3cd817309821f24046832f05b3134c3da42d789821f2416c82d70f92001c44682db802e1d9216cc173064a13043e487cd0d0e0b64275800709a6005c3da84d50eca0cb439681f10f621b340a382db0f790b6626087c905af10c4193417382e60aee26687b082e713043e480070f9a0b5c0b9808d09821f2416c84f30a260aec3e2831506ce0d8c1a886870f361ed426a872d042a02741e986ab0aa226da18ac4c10f92135439682dd0d9a055416d87bd08d20834269874901ce1ed452484850f350b7621c890c85b70b64120897482e713043e482db05ba0d7c00380170eca083426a87490e5a08cc280863d0b3223340b942d789821f243e682d7011a0c54003432789961ef218ac7c906be0b6c00b8765041a13543a4872d110205540b9c6cd121a07c4219817285af13043e482d7062a17b216bc2d70f990c5631082db05ba13e400342d785b60b5c1e0837d12c213043e484cb0f7a0c54355811102161d941258686862b258410a8765022a022c34342fb866a29c215dc4c10712005c104c007102d023610487168083010409f80870119082626382088573101c22d81b90902141c4a8420984121c5a157c27708bd0aae212844e84cb1194512409981320c5212dc365103908261048ac084b306e40b440a38146079a009c8490902100c14189c70025082654687f9000e138c00b876d04121e44588824b0d1e084c37a820d011e197c3c187b909aa073c2698a45042a1cd43f187a306521ac4119809d050623f447a898b0dd6164408381570056167418a424b86ce09643ae4249813a22ba104c249041213c42328b1084932c44123c4650f3109061198a148413138c00b876d0f4613540e784d30e6a1f8c14182410d1e1d741fc82090daa05541f986010b320834524808e8413138c00b82090ed9090627180170eda12cc36a82099622119421983e5062224320e8c1710ae506ce0b184e303e207d43b98695002e031440941ab8bfe160c53841a989aa1cea0c7c80f007a1a520afc39b071e25ba001c003036502de00180b6826f000c4d74133800618b2091c00304c9038e00182b8811b000c444408580060aea034c0030c5d0186001824080bb000c125405b8006092202ac00303a100960018060804704dc0af40218006007c3028251055e0ae415d84f3010a00840c7401f80060abc15c82bb003e2a44385401f8346186422c8607015e138c00b85c5003e0e740464021877e0d843c882be803f000c15782b90576179c54885fd003e17a40d180c50c320afc1b1832506be168430b8035022a23da00fc0af0f39004e51680930a1a1f0c4e94005892a091c281400382460014001825b000a000c0d58123003e10f42d0801307ce00840118616803f004c0d583e7000a000c0108617024611ac2e2801f0b42008e50f80e2803f016c011802100aa06ac230830b0246))))) (q (q (q (ReplayFast.packedGroup 6 0x10c38c849d067500f626a803c81f7015c08e80fb13e100f6381800709c6005c3838a030e42090401e4371814e08cc225433b89a6073c19d8452807b1c6402184e3002e1c1c26981cf007a0cee38c8291158e07d417cc4c90e2500f624e84c90079010e02184e301821c1a107c20f014d05962fc886680871c3417c82e503da1c0c16e86c102ca19ec21b84d3039e133c003861d0e2a010c180833b013a198219dc3a9066613fa189cad90b290be617c81f10d821c744c484d50e0607cc33d84d3000e0c4c38a42f989aa1c0c38e870d09d610a4275843d0d8210c438c800709861c843e586010b32083447d870485df144c4c942ed88ae09c610980a684c309842358270855b14a405083d2824b0e9c27c411b82360492153ca6f060d09f619985850bb609f2140c281042a1da2144c70300ca1c52140c215011109fe1a383450d2d09b613687e484f7018439e426985ea12a2122c41702aa2ae20f3c2db0965020e243844080d3020c0344121813a077a002c00502420eaa0f1c34d062d029e37184c1014d02ae2038924814f0a9c12286e3055a1bf405580a7042a1a7c08581e30866001c486894909a60c94379809d048221ba0f1c6e3014e078c37e82150d3e02ac05781e7028e133426f41e78d7e1b9405386fd01561bb42ad85570a6a26440e741e389aa1bf2055c6fd039e1bf414482690dfa079c37f80ab04fe1b8c26686f10966078c376827b09d502ae0f386ff0a2e02aa13fc4650e8d078e23981e283cf1bf40f3828109d609fc376843104d109fe0f386fd050213ac176827f0d7d0bb637e80a709aa134c37282750de50a2618a80aa85030a0437e41e78dfa079c0e7827b8dfa09140f686e503e21afc05380bd0511079e37e82450dc607c405380af0dda09ec0a381e68513134c3794281862a1314378409183e6073c1448090814f029c055cb1b0de1029e33c86fd0156029c37d842b04d31bdc26586e2814f19e413486ff014e091637480c10df9078e23283df0dde05be1c78316814f1bf426a86e5014e1afc2678701039e1b8c0ae832d04960ab20aec51313062852081c4810a0e0a0c1fa89c1043a08e412f81ad020502ae37e875d02ba001a053c6fd014e133c38040a782de1bf405384330dee10f421c81e301560ca437b84c30dfe07d6196874a83c7134c57840a782de1bf40fa81e3054e133c38088a909d629dc1b38af1014e1bc20f3c4cd0de1078e37e832909d505be0e786fc82bb005c37440ab89921bc2053c84b012311a42158443133901de026804b0131018626d86dd05020b5405382f900c202443ee871f02ba07a40558553085e05bc0f1807f00ee2ac44b9830f07360c1a03bc1e9085e2ac412f8077061d05be04887dd02a31c7c17680e681571b7416a80a705f2018440788170156054438f88c3164a255a055c15d03d2078c03f409195be0c3410a809080ff02ac1dc825e80c32b8c36e82f9014e0b5414080b900c207a40f384e100fe097a055c12b04bd018640a871f03d201840b780ab0996200421784690e2212e2055c71f048a203c0a88b25015505be1228061043a07a4095816f02ea132c40083e10a2d05be196881700e600fc1c883ab0f560c941a683a30fd602ec4078973091102ee141848108f102de25b84b9089a02ea055c21d048a247c40b407f80fe02aa053c2810d2e0bbc36e816f0dba02dc0f480a703350be6140869705df1dd400b80c5102d0bb62348ab085030a0436e42c786be0e2c1d5415b8a3e056a05fc0bf0606135438f40bf858e04fc2f38087017d0b1e26d87228553133c39140c78196031c220429384de1f4a121c4c70f59028e12180a2850f0a1c5528280850f0a040438a91050204fc181428189aa066c0438ae284db201450f87fe833717f438f813f0911065e24c86bc83130de41d841678a1a141440c415182a21474289881682a3203c2878812829b049c08f802481af0d4412d830907250036043800c80d70eac1cb830106e1019654b8015802a08cc024c2290091018e57587048093130401cc08f041a1c1a00dc20d0e0900661068720802b0ea4198850f003617b430f84bb09ca12f426088ab0c7a18ec2cc85830032076c18d801507d61c8401c8063021e286c1e2828705ee16bc02440398a1e006c30f833109761304455863d0b32076c27283a90c76160c18d83eb0e42006401c80650702018e03188c080cb00e4154850f0036187c19884bb098222ac31e859903b613941d4863b0b060c6c1f58721003215a431a85ed0afa27541e0854705260cec143819b032e16d42e982f90942018c0ff88c1011e035c0c48aea8073143c198801b0c3e22ac31e859903b6052c27283f9075218ec2c1831b07d60a04165847b002a0c645568639097a17b401c83c105260cec143819b0b6e16bc301841d09420bb42a483e68073143c01c801b0c3e0cc425d84c109ca1c841be84c1097a12fc38c87130cf6096c386841512e61c72031c4c1042a0844047806b0e0d0126301841c8037143c5504015829a05440aa801b0a1e0ea41988319083610440b388ab0c7618e431085830be62ab418e84bf013e0cec18d82870b6e16c4000804904da0054031806507890126177804907820b1c2964525897e1f8228bc32d09e108660c28218824b049401240a78486029c0f3451587160d54315450b86aa) (ReplayFast.packedGroup 6 0x1c74386896d01cd04860aa840b02420fc2058c4bb0592059c0aa840b0162180441440b18b3215ec058416786ba127420582450fda05c427284d902cd091616483bf06062a941968991048a0b6c40e424588161e8426c87af0a1a1394122861e86bb0c0c16483bf154a26441ae43bf881607421aec35d065a25cc1df435d8f5a1fb4408842d04ee079c34488b906ba25ea1dfc7e90d121ea21bac84912b905c620581710c3d04863008599024102c60ef80b102d50d660dc80a6825f016402f812e812b0254340433f81da0efa134c1bf04d103b60768681012a001a076c0ed062a1e12076c4d50cfa03b434a820d0cf619fc19f84cf09d61a6c0e784d307f208cc240868d09961a4409e84310cee2464342433f8426029c26a820d0cfe19f4076869503e219dc0e78155080e09642b9884311f6001a076c2530d36025434080ed042625cc10a837484a7094c196868b099e0cfa129c9730d22094c25e869681db0cb43c240db8c52189c41a85f304ba06b41be80ec819f0f0421984cd05020f8c486800709a608cc06787d3147a23f2067c32506c60c541f380db019e126206dc31504660c9408580db07d60e3c1cd831106b20f921f5c4f112e611443f4851305e2101427b43e78d521e841f0c10b01b50f0626080c0875b200c21986de86b3042c06d8a6308ca2bea06dc3a901b50b860e782e08687006438f84bd06062a5c571896d124e25643c64015803200541a18ae2802b0d6400c871f0e4612ec390830315c60eb438e841508061c341b5829512820b540f380150e050eb600c871f06062b8c234851700321c7c1818ae30e460eb4386840905aa1c0c00a8294875b11a4073435980321c7c25d87210846100c205840907fa25b4360870d0e322894571434380321c7c272851b0a42147c390832d0e3a0ce64b98302817f02fc381429b873613c214bc4810a26212431084f9080e120417882f707520eb422c41c98536278414b414586720c0c19c84bb02aa0f0418c833908360fe40a5814510aa1eb414582cb084a0dfa0a2c339082e051440881550672105c1fc83c1039212fc3ed41c98b921e040f380150846204a0a2c15507f2108c1e0833902c60d0c22f82770a4a117c13b897305ae11a4032830106b20e2c25c84dd001607240a24343903201941a1897c8783055419c841f15d10dfe4b9845f16460dfa152c2a50fb50ee640983a7802e0fb21b7c805002e1dba1a0c1430d310ce60aa81cf0e3e122405c8341057a205419c897306971d9c571433986820ce40aa82e11142203c20c87ab102a0af440b816303ce1d9c12d843b04fb09f43ac434187f205540a58ae306960d04407434b94f617241a54359856610fc180899c86970f945148425083e0a2c165434385b613421a0c4190f560c9c1b5433982aa108a193c9ed1285085e10b80a686471f6c20c879e8283050405342f9914a0062133c00b0012099a0b2c40f02c90b8e08583af00310aa63d680af028e09d2055c1b9015605544324275960e00620b0c4cd003104c60988a3e82bb132c00c4143898e006208ec42b0f521084003815d0f5904160a180a682070c1c388805900e604064398160812328e43614043827e1df201ac0190e3e0d2419c834306961c54389870d006a0cb43448302807b138420f87030452274a01ac56f0033073c5688019008600d438e867b012210e40814019803200f2048c0190e32133c39184e3002e1c1c048867b0eba0be2048c0350e3a138c2678723002e1c1c26a87030086006438c809109a61c5405e86c102020b72048cad1006a1c7427184cf0e46005c38384d50e06006438c804307fe0a441d480bd013a24ac36089b908f607c40e6814b096e290c38883068033010c27184cf0e46005c38384d50e0600640828325039e134c38a8283012219ec04e83830bc614e42cc88af011e082c35286a08123133c39180350e3a138c00b870708561d7438980911565043611984f4820b138c2678723002e1c1c01a871d09aa1c0c21581050085006627184cf0e46005c38380350e3a1354381842b00860064082c2dd09d6134c36081f30e2a09d433d4019899e1c8c26a870300860ca419383150cf61c54389809d039e23642f180190b3222bc3824035839e0d6401a811d0e31040618a82f8806b040433d804309c6133c39180170e0e0d6401a8713062a1354381813d0d8202f45684035806a2aca081c6c1017a041201ac04306b200d419387150506040433d84cf0e46135438188d90bbe153c4dd403589c6133c39180170e0e04f427184cf0e46005c38384d50e061204360803507460834382823311f621642804035899e1c8c02181010cf6135438186c1017a1c5401a834105220a34191809305c62772080c043080a133c391848109c6005c383835905221c2432281f305520ca409484d309d6135438a84330e060a0c36081550156040c2ff87210b06092c3898101021a024c1d180c309ae27c2125c32d04950d66267872300860a442698a33039d006627184cf0e46005c38384c50031010e27184cf0e46005c383870d00860dbc1b18359038a19ec38987150752135438184c5013a24a439085e30b3222bc50a436f8e1a0dbc0214173813a05ca1c9c9410a2d0de62318aa6807b00f41b3889c86770e6c48a42a9865200f208ec11d062a208208ec3dd0552)) (q (ReplayFast.packedGroup 6 0x642678a4102ba082c01381f106b203e40a384d300e21e8405881cf021a023a038c35909a6009c0f880f9028e057410a80b103da01c40db81ce80e305740388509016905761ac80b1004e07c40f680f902ea051c269815d03a6073a0aec35902ea009c0f880f9028e02c400c81ed00e205741ac817509a6009c0f880f9028e02c400c80710352073c0d38a470f4106a61ac84d3004e07c407c8147016200640f68071099e1a6c0e7868d0d0a055424283c9041a089a0bac01901f204bc24580b1039e05d400c84d300e22bec0d3c09d0d4a163c3304175804e07b419e415d8cfa291c395412f92720062058c071004e07c426786e101f219dc05886cb068e07b4361801909a61b4c04e8ae107060a0c0e740b1825e009c0f880f9003212740a380b0825f0a44013801903e207b436180f90cee094403886d706b20c3426986d309860aa414080d90d3902c626682a480e3138c13a812f039e02c421b8071016f134c14740b1803202c441c815d004e07b405b84d30e6502de0ba815d039e02c405b80f9099e05544c885731086134c43f87ef041a0f220bac12f01622c0400c415d825e02c400c8b01039e02c400c88390632009c00c81ed01f2132c118412f804e138c0f882748163009c07c842b09a603041f681ed03e2073c14780710162050c07640b1885603041f6802703e2073c269828f00e211a44b980b106aa2672076c1b70dbd01c607c84cf00e102de07c80ed068101c60e28070816b261450340278286057405b849d01820fb4013842b09d60c541ab4027839e02dc0d480f90f4a009c26a84d30461009e24e80c107da073c07c86910dae08fc16e81cd09aa13a42698325062a1cdc3d287e5054a027446c82830bc602d429c8027016605d408080fd034e097a05bc49d01820fb41ab80c107da05740e7800701f2133c269812f0d32200c3f6842b09aa0ccc275873f06c6110c04e87ad036e0a0c36f8383039a040c2f181f7016d04be269815d039e03e4097830f05c613ac17284d508560ad2171c15d025e0c3c24e80c107da085407c8363068613c4234896b05c61a421a1c36302ba04bc187849d09a6073c07c838f062205b41a142e385c61e921a1c4d509ce0f9415a430f8dae08fc483412f81820fb40e780f9099e10e416e81cd09aa0d8c10a833b020602dc097830e8183138c06040f989c603e413ac0c107d903e607c842b0eba0d6207cc01901f210e427188ef002e0fb43ae889c81f309d41a188df06ba03e4120800686bb0d0c1acc49d06af05841524343899e138c0ae836e867b057439b4313898e1a6217dc9590536007a15ac2310f490a160b885168367132c0d94263881a23c211fc42b08721b5a118c7e507d21a42113c4c7036d04060808174816f02dc12f422581921b6a00fc00b003d084e239850a83bf0e2c3c541b383661f5a00fc009003d06de39f81b70d31074e354849b0ce9007e00f8604836f1fb405e87ac8367068c3b741a9838a0b920c2c18514b1029e23680a68343119c0534191830a074a0c1c1850305062e23b80a6829306140a4417188e2029a0b5c475014d059e0c880a6826f0d5c1cb40c98192033e0bd880e8193032427184cf0771032638e84cd0192023c38e820d0341032606781a880fb032403e85e3063d033e00381370d6e0a942718233031e0ad426987e9036620440e7871d11fa163c352832d062a13a4067874a826f094438e84c705022042079c329011a0e5c1668308808310d4020406789020072007ca97097e1304389800f065a019c26081630e0e0c0c07989731086294c2d18a74801f003c03384c10e0e03cc10f808b108629fc460400f8816003c272813589820212033c40b001e13042728067010b00d433d4067864a007403383030252007425e84c109c62a5c571832d09e20e4c1cb896d06be1822033c4c108f6138c1a28331152e2b8c181870d0e2a1a241cd838f09de1e34043844f02720212007c4c1152a003c109861f108603cc383400f8982029c0b3840b02aa187c4248171026e210c4668231043a075c32481df1492235431385f30c5215ec2c0801d08f6140c26c83a30e2a0cc404f816902d604d40338121044211242238529001e062a0b8c26307e5059e30f884302aa292447441378982187c4218155149204dc39141218372048209bc61f108612ec466821d003a11ec281835f097e1c4c3908393110d04860db8052803b00741df8155081605a200ec01d03862a7c00e81b901d7029c1098a96803b2a5c0bd84c1003a12fc25e8713065a25cc38c40b188d2145a00ec37501d608740b8801d02ce0cc41a2833d0162055420584e30ae6130441485ff0b06048454b83030e2a2b8c38e870d0d120e3c1cd80870f1a04dc1ac816882431274112808f11f60482112c49d097a2a5c106876f0ed21d8c11f80e681d705c4466401d82e223340aa840b043e00741fa8601106a023c54b84c101d61484108821b1181007620588290c0215ec00e417188160c4a00ec167068a0cc414285bb044e007411283d908160554561416782e2059a122c45108ea0d64252416788161394414851d0a1e18042ff85990b06233410e8121860612f425f84c1152e1c4c391871d068625b430680e709b20e8c38682fb0e2902c620582c9060604840588349077e05c455284e50a3a264454b84c107ba) (q (ReplayFast.packedGroup 6 0x5b40038696833b0cbc3e3416d802e06a42ea821f017b133c05e4151901e1ffc12387a8814f029c0a8880f080e108a0a8c151014e124c211414d897e05162a68399000d04060f382db04ee0c042168ae5117207f413340f5854e12ba053c0f5014e040445040a7839e040407a80a7080e0fb40a281d3054905160808ae282370e3c4b9410181ea046c08083f9028a154c1b5814d03ce0c9a0a6c19d0e7a0b840d480b9102a0b643b3825b04fa1a5a0a2c0f5023604041fc8401080e200440785c908d2250a08dc10102c6009c023861d039e00c4246410181ea046c080812d898e052208dca4d004e1eac20988008203040408d8163081a14fc3d4411b820203d408d8419039e1eaa08dc1cf101d040607a83f9004e124c40a810100b503d61fc841b0816104420b8303154a12ec07a88550f5a04b4080c45f08d20dfc13c8425054e10fa07ac5c9020203d40f381a91022123c03282d50e7504060b6875f102101ee381806500f5029e0d4811b014d03d61b584691579029e0d480f5014e0e5400b84170e76106c395840b0e7e117c13b8100814f029c0d48017082e019409bc17b026b016c54b412d8836215402d87ac81eb029c0d48017082e10443ff873700ca016c4f38016814f06a400b840b025a03d420f8145002e105c208840b08361e843f282930fd2123c05388470fd904b60d4811b802e102c16a410184de25da07ac1a9002e102c20f873281e3145c2398465004901a61c6806906f503861c6808081bf02bc09a40c7871a04da05ec4db0e79024621384b080eb1f4c04e873080b7016c1c5802712e6154c02d838b06710016013805b071625cc00281a9060604c202dc02700b6118c28b8ae280df1304381405b804e016c385802706aa25cc2a9406b8996052202ec1ff040205e4063405b80b60d5419c405b89821e32012c32d06a20afa002c027038200141af89eb09820de2002c05d004a001402d806a80bb13bc0e04025804a142c0e2802700ba1c2c0128517097e18aa02ec025071613c2012c05d004a009c4f5835f07160ac40f687dc80bb12f42378469004a0714539835f07160ac40f687d6804b0714013849d004a0d7c02e89eb097a1e5202ec02506a613c2012c027004a0da402e835103da1532035c503095a13c202ec02506d225cc013805d02361dd202ec4d9004a0bfc0e2801f06d20c141b0802700d6145c142890b095a140c02e80e1043100960e280df0a061254096806f004a01d41b6814d01e224541bd801e80eb071403a406f838a01bc03ac3ab058e0d5419680f50c5501be19280df09b2140c24a84db0846009c07e836d029a01d4037897309e2094c2558ae305b607e408081e1012202f458c40918e06024447b40bd860602f43d540df81be04b6013877503be046e25e876e81bf068c06f40f5899a1e3206fc0df038a03d41a881270a2a0eaa07ac1c5004e03d417d854c81eb037c02c81c508d211bc0b8801f058e046c10c80f503661c4a07ac2051215037e0e2802703e61534196851706a20eac23780f5025a037c140890b003d07ce0e2802703da0e2c1aa84bf0e1507b60138973099212fc40041df838a25cc10981de83a713340a441c588c6070628b81b7804e2b8a0b0c1390305052600c871e8263005c3ba411d837e1102079c531063502b60b1814881571884177403b807604c2023c161008e0062046c7ad143e1fb2023c11d052202ac1b380ad02c6050c01380af035202340f98047038213ac26a84d307f2073c13981b701e5070608e829101560d9c0568163028602340238027035220440e78a1f09a61fb208ec0ab06ce02b40a181a9099602340f9811d0f5a200c21884ea823b07cc1b3802709d613540e783f90382092c218811d0e5507063ff8737036f12040c7c27101f705540e8825881e7138c00b80270ee6063c1208810815706a427180170ed21c4c055888d08620702055c14303521f7c05681cf004e0c8c3cf84e3002e1da426987d30fb60a0c26a8731015609c2056c1a909c6005c0138225015a1da436884d3039e22a43e9879f143e0ca40db40ad8352138c00b808903e600641b380ad09d6134c0e780f30da62c0c1b38027044a06a43658a1f008d03ce1b381cf09a6009c454813d03ea132c13687a4815b050c00c875d09960eb2046c1a909c6005c044404783e6134c26a8129004e021c02380c3015a015c07d80f2808f011c02b8073072202341c483bc836f1c4c09e81c0835323a410441978b3609c2045c08b00e105d6108807082cb0854038415d865e19c2097c11110b903e60dc8a7c816b085c03840b18c4208ac4154071914603e401386b7099e1af4097851309c6005c35381cf090202d435d80b100e21a7426986af032e0d8c27584d508621a8c359815513f60bb42fd81650c6e06e41b888b6825f02d435d80b102c21ab41db8315062e13ac28b83df025d02d600c84ed15ed02c627180b503e602c2086c575136503e60b086ac816b133c038869d039e138c35e80170d4e07b405a84d303a502d600c807109961acc0a38ac880e30adc271807101631a9c00b84cf0d7901c600c843303e2133c35e84eb00e20c545644071804e07c40e784d309d612641b18ac8804f138c13a801906b20574013830d04a20a045834027804e07b400c815d042a2c5c07c815d042a0064189815d042a) (ReplayFast.packedGroup 6 0x1ac4b641b788ca02a20d7c3df015104fe09f80a8834310b4054419d88e602a20c6c2790151062e1f280a8831310bc054418388d202a20bec277015105d621a80a882e310c40544043808602a2036c06d0151041608280a88107020c054416d86660f8205fc0bf0d81007e00f8720813f027c1564077846616142c4855d0c4215fc03b88710a02127c0c6415186521e1a0a7c17d0bf60b020a2c4b112b207cc3c6413b899a05b2096c4f107361d9c1838204825719f4002870282431eac0ce80b0823f05ec0b8895909e202d41cd802380461e3208bc0bd0cf501ae25e806a807704ac1a881ef0075040604e80b183c21faa012c517031606841078025034e02c448540fd898e036a058c32d06a2021c05840f3897604b2072c17b00b62af206dc33f0d3102a605484bd00d602a2068c1f109d102a638c8b05060602a2058c397023e0342054c0a902a21dba054c3031002036c1068753016202a434881650216200426987e5066623d41198006816302c440081f109d2227418a81f481630c0c40080b101b7135439b40b18dae09c440080270ffe06e41068753039e001c24683cc8153011c4004097871604a40634083820a1b02029c149152e052405886c100a6016c064850d090213ec31c854f0806025c55283ef0a2e0a0c4a081e70e19014e05881490662143c1d488ab0eb618ec31b870d0be602a402980150cf61c1c041837d0786033608581648163052454b80b10292102c066850f0a3222aa066c1490816016c38e84810a1a146427d40b1812e05240428331066a0cac38681490e26040438e850d0902102c05881b90572254439084510a2d02c6389806d82821df2029c14906061b0400c804115c5012e3a187148047012c28780230605012e15e82b303fe118c100804b01ce0c0a025c2bd056607fc058800903e6077c3818155003a118c106870502c6102c138849d088a138c38680f5068a0d6c05681770096087452b81da809719140d481e10746062438a847f01ca0a0c46a812100a600cc1798909021e012c0364023857a0acc10081ff08c6039c058820d0e0a0024007870303be002400787030e1a0df406680fd021619ec0f584e10e2a0ea4011875b11da13f2066c00f0e061c341a284e10e2a0a0c1d480f281630af415981ff08c608041be86450e121c1c29081110606039c38683451062189c2f98117078e0ba41be86270be60f0c30f8463088a051406d80b103e5008e205816300aa071c01180a303be0b242878331021603342724035800a00d400a8629106a217a086c76b000a1c52048c777000a1c8200bc229002e04342d185a71086188405488bb09c9002600481ec80f725cc18180270aa500260048973004e154c19c8009829a0b3c2778009038e0242004c05b036e0e3c20f839b04e20834013807b030607043b38a630012019416a85f480f705340db838f07360b3c005842503820b5409d82cb029a0abc02d802700f6154a066cabb019901ee260807a829b05340a48145060505360a2802707f5051602d837f08d20a7c0a7842501e9020e0a4850f012e25cc38e840309c900f600b870d060600f400b80830e3a016c16a8133883e0a22041c03d002e0b54381813301060052099c3350529020e0de8629106a231201ec3730e12191400b810d02661c342048083090206f401e84a7094a0bd4162845508b6074a01ec017021a184430a80a9002a0cd401e87148107005c099870d0e121914086871d00b605341a280150c3e18a431381750c4220d42f9811115461b0409f808282670f7400b813312da21e42e4814c8267005c1378403028a0e3c12d81e70cf623cc0ba4083802e10241b9810d0266242c0ba83a30422089402d8923068a21ac08882c3035e06ec04184f8842304344ab4109806a12ec08481750e4100fe151829d007e0c2a105c5db013a0ea4199831c841311ec0d4420583e612d206ac0d50431080606a839e83ff03541d040d381aa034a068c0d501a101c61ce807083fb13cc1da41f989e60a820fbc4f3092d06a628181a883e712440d441ed884606a20f0c4d90351077e26d81a881b7036c02d41998a1a274a04bc8870291004e19a801280fb025c03e412183320482084c109111d074e0868850808b032402241c5821a2382051c1eb0145070623182aa82db0a940624047899e011a086c511002d03160a28768815b1194227401f80b61c72002c251015e068c0a284c1002e06a4062810d02da07040028517015a249c232801f000e079c407859b0f5502b608684c1002e06a40b680ad0189070608a84c1002e06a4086816d018a21740d18145021a07141ce84c1002e148c0e08973000e203a0e0c4c10a4607020e2c4c1002e06a4062810d02da068c0a28163015e01c40978a470a4606cc0e281d3028e203c4b9842d11721d9a0e9c4c10381071613b81c195fa009c24441b38f56009c3d4410d898e2c1c26080170352031440a81a3028a009c4088163015e04340a387ac821b130400b81a9021a03120d3c35f035105b60d18145015e02f626080bd02da25620a8c01702a105b60b58017099605460038800817b02f400f818b053502f6107821700e20684260808f002e06a428b811102da148c0d980c5017a069c14884cb02a1069e1d787a8817b009c1118423034e02f20d9c697004e1a520b6c071002e)))) (q (q (ReplayFast.packedGroup 6 0x3e0a4850f001d000e0048119001a00c4001801b0cd61e3c34b87ab0fba1cf41a3810b007e120428982f1080a09c402e8563094e0eec22e8455037e20ac57a405d8012184430d88490c4214e41f884fb03b226da01fc009001a1eac1a3828d019206240c1807b039a046c19d820d018e12e40478311060e08cc02b886f11ea07f40498884803704642608003801200340a487130e061c3404282890a1e1024272861f0c42000c03b801a800700340648189041a01ec0638311000500c60b2811880530a0c035400d8012003405b827109aa0064018803f01a200a40038481099a002439880810da100c60068019099a00340038009001a05c405b888d09a60a3c018868b0fa6135439880290a260bf2014c13b001b026c05381df15c6002400680ab101e120428980a700c2101c3c7866b005202dc270808b041a1fac04783a905de18f431d86390ad216042b3822b037203e425284a708aa0bdc02e8237046a11041c080cb06ed02ae00680b30291029e00681490156033444f8009016e09c439e80290082077405381550aea0962066c00d0292203c059c0e3113d02ae006873d15c60024014804101c61b7440780a7090203ec115400d801a077c0558029001a138426080090902147420181eb0e2a0ea44ab80530c7618e410e85830a9e093c52f83f081572b8c071817a801b0034571406580121204032400d805202dc02080e3001a147400ec4c1001f0834007400d801205f41b2816f0e7608940e0801d09e211ec0af80ad02720032014c02901372b8c01fc0b7004a079c16d832d03e2145a017c3cb03a900a65718009016e00fc0b2827101c602ac3c786970292203c08581e10fd60ccc06c827b014e075447b85850b1616241068029005e156429a808f0166096407b8153013502ae164803f03be00240558349016e0594071817b0a3a100c27286290a7213040ca40ab807e07845744065852e06e4253403f807e23440b280b6807f002405b803f01c6019427080cf0a26033433587eb0d2e052403083a90666059408580ab078a0a5c54240ab8012120405585ec819b002406785130806207c272861f0c4e17cc26080090a26191433d87150d820a5c1d480cd0789019600480e3007e02dc09180650902091c3f586970e7a1b740aa840701f62ae40c380b480cb1fa439d8065101d048e00480e3007e02dc0678481024604c41fc873d031e1b72098c4c100cd048e0ed839b071e0d3c109826703e9019e033800881c705f405b81a1018d00fe0be80b702ea031c064803f01c6002440f84030a261204272861f0c4213044c9871481c7058c3f5869704f605b4113403f843205d40be81db069e0e3c1cd8267007d031e0c1818a816f02dc08c817101a2054406340678d82019c38140b78232011c08c8019114a002408c80b7006300c41b1817d02e2009c01f8921062d031e0a382f8810305540dc840703a205a203bca010011003e00487030d82003c3824009839e0022024c167089d00f61d18080804b0674285402183461c1a004c00915c5000e38180030e090026024804705aa07b40248119007a0cb41a88009004205240a6880f004a1cf43c7866b0262145c0948165041a11441cb808f074601dc0ea403d83da002408c802102920534407851302621cf420f87eb041a023c5928a0c80130b5400481ec8043012402080c680130464099824900b6002420f802102f6022426087150e061c3436083350452056a01cc1fb007a00e2010c049010e08140718021027e048c0c540e3827e038a010c19d036e008204cc0990151031e0128119009205f41b282010422084c0b78184801307b408c800904a20124099832d06a2092428b812901520e5c1c880c7036e05bc1d18a31051606bc02c81f70596052c26080390e061c742868880804b0b5408c80b502d6085c0248197041605340f18025045604140b5821702f6130438387030d821c34382821f068a056a105c2450231078e1078118832f09c408c4099834e0e241cb4049839e0b54024406f832e203a024c1ed00de1e3c07980490f2501be0f68119048a01bc39e866b02621a5c0f1832d0492145c0b287ab045a0834034808f0fd608cc04e833711fa23d43758591020e00ac2ce809883c701bc0a486970e7a107c3f580f184162a12037c119009304cc122824903c60cfc037824900b603c402480c884930cb410b81e705b608440f8c1b7057d03c602d80f101be05ec28684e50c3e18a4421883515d2092426086c1007206e446241e3865a078c03481f1036e145a024c50d01be20bc20a84e50c3e210c57488ad04920122034c34d00d1091e037806515d109160798245109e04c2122c16b0a2e04ce260813283130624064424181820fb211fc697000a1dd2118c0df04fe1a12115c141157d03c642a80f10449066e043819a844f04fc36740f190aa0f3a054c0f10151046e08d80a8815b02b405440a7814e02a2111c3850151086613280a883930914054416b82d602a2035c06b039104f609e80a8842f0dac054421580d609820f3c1e70151035e06b80a884270b640544041808202a2073c0e70151084616b80a8840b0fdc054420185a602a20a3c147015107fe4ce80a883eb20f40544031806202a2028c051015107c651480a883b71a240544141828202a20e3c941015107063c080a88377) (q (ReplayFast.packedGroup 6 0xcb428b820d027a06dc04786c3057e08cc03486d303260cdc01e80ba804f00242028001004e1ca42b9884909aa0024414873e804f000400c86df027a0c54452401d8286000200dc001003209c445280090002000c18a813d09aa09c400c800d098e134c076401180120004013800d09aa134c022400f8002000c00c800d001e20ec004800109c600340d9848109aa0c54395813d0a7e03ec365400f801a000400c82710485000e00084d50012000c0068001004e134c0228019001e287c346877f068e14bc00d400f80120034000802709a609cc00c868501e21e82001c009001a000401384d3008a00642638271011900060008011001e05240018ae30252004c5584001801a003c3d581490d2e00bc00080610b3600da000c00f1142002400781490d2e00c439e800d0f5600bc20280110f1e19ac00181e102021fac141833713b205640ab8037145603fc08383d907ae17ac05c8815041a145c047822d00fa053c1b9800107b60ecc015804d04d60c842ed852c8023003c0a4800300220074017849d163a2b8c01281eb025200341a8832d07220c24039805900f2030c0f2807e803b0024006800f0f56052439e802f0902101401b80fb0006003c008802f0172205424e86dd15c60094094800d06a20074196803b06120e4201bc271163900be001800f0292203c02d8b1c8023003400787ab0292000c34b801100c202e440a805b00dd0046004800f0d2e00343d580030e7a02e440a805b101e08342408405011e08cc571832d0a2e08b403487eb050623f44d183ee801f000c0088129001e02e4260802f0e4100ce00487d3145a1e7a017cae300270d4404c4011801e077c26080090e06000c05c8721001a1c34009840301b6003c0088ae303c2145c38a81c7050602740d3831f0bc6177c2cc854f11fa0fbc016c21d0411004e00180b901c900460f08632801f000c00780110172130400480e50a1a12042058163001a0a34386872100ce07ac00986110392145c54e401380121434310801312ae1c541d180a480230024007840b02c6000c00680b901b6037c008849d0902143411e84e50c5218942bd8567005a06e42528451005e145c02584f0805f1ca43d6402d84e22af2008c00301c9003e008800f0976260414384c100121c84381820d0e0a08cc029400f8022000c075800f01721304004850d0806120400683190c661c24322870d0e4200b4141820d0c221c1454e814f0a2e24d422884a5094609a40d882ea801f000c007402d8012003418c86330e1a1b0433d8a2d013a1c0c0f4801280231304008401d812e02a2008c0030e2a004400e8a95012e02a454e401d8e2a000c54b8ae3065a145c0e380e1032500460b28a96801f04d41124003801a000c007801d0cd61e3c3d582f1005e09c4106808f002200dc3f5832f005a077c39e402d80120a0c20281550e82015412c89ab005a00cc2b980f7013d00de00181e0802300740178149001e00fc03284cd001208340478271001a1eac2028283029e0594178806b00860024106808f04e200343d584050506053c197827b02ca02bc178878f0cd609342b58583137a05741d28011042a013c01b810f01b900de00480370a7a088402e83d307a206c40bc848302b2067c2ca406b80120a0c197878f07020e1c1ea85b3057601aa032c01d000602c202ec0a101dd0156004822f0906269201fc00f001a00743d5814900061a5c017827102ca042c2cd827b007e02c2021c58b03a900fe12a8008805f250c00ec00303be003c28e8a97003a1304001800f001a1c34017804315c500be00483450e06100c28e867b119e189c0b981e10e29003e00181df001200bc0018119101e0834047807b001a1eac39e803f0d2e003c36e811302aa2b8c3b381f3015a05dc02a821d14ae233202ac05503c20cbc3f54055801206a41d181e10fd60a0c3278a70807f0464017880f00f6000c0c1800d0f56052401f86dd0312073425881f3069500be260811902f6015425f86c1005e1c4a02ac11900f6000c0c18189039a088c166814515c5000e55b80028037002420285130b7e17bc30986350035012e0ff82d10315006e0048481024a0bc44e4860f094e0eec22e8455037e24fc220882b01d226b2007c1ef0035000e57180090232000c0eb800d001e138402587ab04f61fac3e88a1f0752203c03d820d04e21d9c02a847b0356098a02ac0090676060c143800d015a06940518055096a0c1c02c81608097138414384c1001200343608a33005d003e08c800303ae0034007869702921eac01f827a801f002408c8003001a143c118800f03961394314858d03aa0024287800d0462000c08c800f0396139431285670c3e1914360802f00ca09c2017c1bb0e3a059403d833b12b2008a007c4c1001200343868409001e1384519400f8012003438680c9031206ec0e684b108f61384025400380120464001800f00ba01dc39e86dd041a00bc04740778232000c260800e80bb13040cd87dc8037002400680c90312060c03d81cd09720b34081400f801a052438486450e261c0c386800f03de006c138800905e2120420483450a1e139430f86250c4206642b38125047608e44e484a708ba115408e401b801200340dd80c90312073419d81030445000e08c800d0006003c00d86970f561b7401fca4702c9006e08c80030982) (ReplayFast.packedGroup 5 0x1b7402087ab0436101417885a70b5216ac2e085670be6129c230812108fa11741c083d50b66005c1978006802f00041d3800f01610056001800f000a08aa008c001001e02e40028815074e0c34407807b0306046c16f8767073607cc073844f01ea062400880d5040605fc0d481e10762015c0c8812c802300040078005017220541d3880f00f61d9c0c181f3009100160048015002e147400c801b03720044002821b0662169c26085770e2a138414c8702803713040368002802f13040bd800f01720064390807b001e02e4390801507360e3c01140158012000c00c801b0806003400a81bd1246130438680410d8100562608003152e0064006801b0a3a1b0400b80410e1a0d1400a8629041e20d4530870480371304001800902f62a5c0c18019001a14843608017008206243868409068a248c27281ad0c5220d44b38229004100660458002802f02fc001400f80020902003c00905e200a2002c00f0011000e00880c115c6004406080b90012006c00c80170022000c06d8007000a021400a801f0a2e18a43128403037a147c22881c7106a159c12b84a5034e00b200dc019002e0044290801b000e007416480170022000c0028035035a06d40de86c102f606ec0c4802180f60e6c0a2401d8036001c0088017003201c403d817b059200141a480150c5220d43df401b8976005a00cc01901e6001c0b585168033006400b80110a4203cc00380bd022e021400a8629106a006c08289870d81006e00880bd002e047c0414019802e02d425d8007800e1a6200bc0010022030411f8148802300041f640038002000c04a8017003200041d3817b0a1a00440de80348033000400183a702f60004004809500220e9c0028085002a187c31088c70e0a083c54b4017800200241d38017000602540bd850d08060044002808509ca187c31088c702121c1200bc001016a2a5c1d3400f88162392001c001012a0e9c001800700b6143c1a48011000a045400a8629106a003c3608aa300020e9c02d8349000a00543148835016a0714031400f800202541d38003000e016c1a48011000a005431385f30c5220d430f8621022a143c00784e1021a0ea41e282e704ba06b427c847b00a100460008a9f074d003e000800f018a008426083a6801f000404a8003000e016c0048001074e0254006812b04520d2400b8540801b0004044400780020242001c00109760e9a000c001000e000402380010032000c07e800109aa0074008800f0002006400d859b12b600740008019001a04f4269832503aa16142668075006500760048011001e000400c801b0006120400e802702ca166c012800d062a))) (q (ReplayFast.packedGroup 2 0x540be818d0072002c0e38181089e081c0fc805f01a500560018005065a0d4418b4013800a04da008c4c10006021c360813f0bcd001e0018005065a016c0548013034e049c06b40058002003c002814900321dd40088523002a04bc00180090002003c0028775003204440088015037a148c3c783a7061a) (q (ReplayFast.packedGroup 1 0xe9c00280068013003c4a180038982001454b8003000f0094003400380060024045800d0022004c24e80870bce2a5c0a081c309022bcc0e98705043a) (ReplayFast.packedGroup 0 0x1e2b8c00480010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484000 : (runProg 6 (evenMask 217) (s2484000,get4 s2484000 0) p2484000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h74 h82 h94 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2484000 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4155,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2651,Z3792⟩,⟨(R u74 (R u65 Z418 65) 74),Z1765,Z2811,Z3945⟩,⟨Z761,Z2054,(R (R Z3237 u59 59) u61 61),Z4016⟩,⟨Z1067,Z2333,Z3534,Z4088⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1556,Z2675,Z3860⟩,⟨Z512,Z1867,Z2871,(R Z3962 u90 90)⟩,⟨Z794,(R Z2195 u59 59),Z3283,(R Z4032 u90 90)⟩,⟨(R u71 Z1158 71),Z2379,Z3613,Z4106⟩⟩,⟨⟨Z187,Z1584,Z2697,Z3900⟩,⟨Z590,(R u37 Z1906 37),(R u58 (R u57 Z2950 57) 58),(R Z3981 u90 90)⟩,⟨(R u82 Z897 82),Z2238,Z3373,Z4049⟩,⟨Z1199,Z2456,Z3654,Z4122⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1666 1) 37),Z2780,Z3926⟩,⟨(R u94 (R u74 Z684 74) 94),(R u101 (R u71 Z1997 71) 101),(R u123 (R u121 Z3041 121) 123),Z3998⟩,⟨Z969,Z2262,Z3452,Z4066⟩,⟨(R (R Z1366 u28 28) u59 59),(R u82 Z2580 82),Z3722,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 Z1528 94),Z2655,Z3816⟩,⟨(R u74 Z473 74),Z1799,Z2824,Z3950⟩,⟨Z770,Z2060,Z3267,(R Z4020 u90 90)⟩,⟨(R Z1100 u30 30),Z2345,Z3568,Z4093⟩⟩,⟨⟨Z155,Z1560,Z2681,Z3864⟩,⟨Z540,(R u37 Z1875 37),Z2885,Z3968⟩,⟨Z803,Z2225,Z3322,Z4037⟩,⟨(R u71 Z1174 71),Z2388,Z3617,Z4110⟩⟩,⟨⟨Z260,Z1589,(R u37 Z2716 37),Z3905⟩,⟨Z605,(R u37 Z1912 37),(R u58 (R u57 Z2954 57) 58),Z3986⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2242,Z3388,Z4054⟩,⟨Z1223,Z2462,Z3663,Z4126⟩⟩,⟨⟨(R u7 Z341 7),Z1712,Z2790,Z3932⟩,⟨(R u7 Z713 7),Z2022,(R u123 Z3087 123),Z4002⟩,⟨(R (R Z992 u18 18) u28 28),Z2266,Z3469,Z4070⟩,⟨Z1425,Z2601,Z3756,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4163,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 Z1536 94),Z2662,Z3826⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1818,Z2834,Z3954⟩,⟨Z774,Z2154,Z3271,(R Z4024 u90 90)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2366,Z3574,Z4098⟩⟩,⟨⟨Z159,Z1565,Z2687,Z3880⟩,⟨Z555,(R u101 Z1891 101),(R Z2907 u128 128),Z3973⟩,⟨Z811,Z2229,Z3333,Z4041⟩,⟨Z1186,Z2401,Z3633,Z4114⟩⟩,⟨⟨(R Z270 u5 5),Z1606,Z2753,Z3910⟩,⟨(R Z646 u69 69),(R u101 Z1936 101),(R u123 (R u121 Z3027 121) 123),Z3990⟩,⟨Z922,Z2252,Z3432,Z4058⟩,⟨Z1228,(R Z2482 u128 128),Z3689,Z4130⟩⟩,⟨⟨(R u71 Z366 71),Z1737,Z2794,Z3937⟩,⟨(R u71 Z733 71),Z2028,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4008⟩,⟨(R u82 Z1007 82),Z2273,Z3506,Z4074⟩,⟨Z1438,(R (R Z2616 u49 49) u59 59),Z3760,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4167,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u94 (R Z1547 u90 90) 94),Z2666,Z3830⟩,⟨Z499,Z1841,Z2857,Z3958⟩,⟨Z779,Z2170,Z3275,(R Z4028 u90 90)⟩,⟨(R u7 Z1139 7),Z2371,Z3579,Z4102⟩⟩,⟨⟨Z164,Z1571,Z2691,Z3884⟩,⟨(R (R Z572 u10 10) u28 28),(R u101 Z1898 101),(R Z2911 u128 128),Z3977⟩,⟨(R u82 (R u65 Z843 65) 82),Z2233,Z3339,Z4045⟩,⟨Z1195,Z2430,Z3645,Z4118⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1629 u28 28) u30 30),Z2767,Z3922⟩,⟨(R (R Z673 u10 10) u30 30),(R u37 (R u7 Z1971 7) 37),(R u123 (R u121 Z3037 121) 123),Z3994⟩,⟨Z935,Z2257,Z3437,Z4062⟩,⟨Z1358,(R Z2486 u128 128),Z3708,Z4135⟩⟩,⟨⟨(R u71 Z370 71),Z1755,Z2802,Z3941⟩,⟨(R u71 Z742 71),Z2034,(R (R Z3232 u59 59) u61 61),Z4012⟩,⟨Z1025,(R u101 Z2304 101),Z3512,Z4078⟩,⟨(R Z1443 u90 90),Z2647,Z3784,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1475 94),Z2652,Z3793⟩,⟨(R u65 Z424 65),Z1773,Z2813,Z3947⟩,⟨Z762,Z2056,(R (R Z3261 u125 125) u128 128),(R Z4017 u90 90)⟩,⟨(R Z1070 u69 69),Z2340,Z3540,Z4089⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1557,Z2676,Z3861⟩,⟨Z525,Z1868,Z2880,Z3963⟩,⟨Z795,(R Z2218 u105 105),Z3284,(R Z4033 u90 90)⟩,⟨(R u71 Z1165 71),Z2382,Z3614,Z4107⟩⟩,⟨⟨(R Z188 u66 66),Z1585,Z2698,Z3902⟩,⟨Z597,(R u37 Z1907 37),(R u58 (R u57 Z2951 57) 58),Z3982⟩,⟨(R u82 Z903 82),Z2239,Z3382,Z4050⟩,⟨Z1200,Z2458,Z3656,Z4123⟩⟩,⟨⟨(R u7 Z336 7),(R u37 (R u1 Z1672 1) 37),Z2781,Z3927⟩,⟨(R u94 (R u74 Z690 74) 94),(R u101 (R u71 Z1999 71) 101),Z3052,(R Z3999 u90 90)⟩,⟨Z970,Z2263,Z3456,Z4067⟩,⟨(R u123 Z1385 123),(R u82 Z2586 82),Z3724,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4160,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u94 Z1529 94),Z2656,Z3823⟩,⟨(R u74 Z479 74),Z1813,Z2829,Z3951⟩,⟨Z771,Z2061,Z3268,(R Z4021 u90 90)⟩,⟨(R (R Z1101 u18 18) u30 30),Z2356,Z3569,Z4094⟩⟩,⟨⟨Z156,Z1562,Z2684,Z3866⟩,⟨Z541,(R u37 (R Z1888 u5 5) 37),Z2886,Z3969⟩,⟨Z804,Z2226,Z3328,Z4038⟩,⟨(R u71 Z1175 71),Z2389,Z3618,Z4111⟩⟩,⟨⟨Z261,Z1594,(R (R Z2722 u49 49) u61 61),Z3906⟩,⟨Z609,(R u101 Z1932 101),(R u58 (R u57 Z2955 57) 58),Z3987⟩,⟨Z917,Z2243,Z3390,Z4055⟩,⟨Z1225,Z2472,Z3665,Z4127⟩⟩,⟨⟨(R u7 Z342 7),Z1725,Z2791,Z3933⟩,⟨(R u7 Z719 7),Z2023,(R (R Z3104 u122 122) u128 128),Z4004⟩,⟨(R (R Z994 u18 18) u28 28),Z2267,Z3477,Z4071⟩,⟨Z1426,Z2604,Z3757,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4164,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 Z1541 94),Z2663,Z3827⟩,⟨Z493,Z1824,Z2839,Z3955⟩,⟨Z775,(R u74 Z2158 74),Z3272,(R Z4025 u90 90)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2367,Z3575,Z4099⟩⟩,⟨⟨Z160,Z1566,Z2688,Z3881⟩,⟨(R (R Z569 u10 10) u28 28),(R u101 Z1892 101),Z2908,Z3974⟩,⟨(R u1 Z823 1),Z2230,Z3334,Z4042⟩,⟨Z1187,Z2406,Z3635,Z4115⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1626,Z2755,Z3914⟩,⟨(R Z647 u69 69),(R u101 Z1937 101),(R u123 (R u121 Z3028 121) 123),Z3991⟩,⟨Z924,Z2253,Z3433,Z4059⟩,⟨Z1229,Z2483,Z3691,Z4132⟩⟩,⟨⟨(R u71 Z367 71),Z1749,Z2796,Z3938⟩,⟨(R u71 Z736 71),Z2029,Z3211,Z4009⟩,⟨(R u82 Z1010 82),Z2276,Z3508,Z4075⟩,⟨Z1439,(R (R Z2618 u49 49) u59 59),Z3762,Z4148⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u94 (R Z1552 u90 90) 94),Z2667,Z3832⟩,⟨Z500,Z1843,Z2858,Z3959⟩,⟨Z788,(R (R Z2191 u41 41) u59 59),Z3277,(R Z4029 u90 90)⟩,⟨(R u7 Z1141 7),Z2372,Z3589,Z4103⟩⟩,⟨⟨Z184,Z1572,Z2692,Z3885⟩,⟨(R u74 Z584 74),(R u101 Z1899 101),(R u58 (R u57 Z2947 57) 58),Z3978⟩,⟨(R u65 Z849 65),Z2234,Z3341,Z4046⟩,⟨Z1196,Z2432,Z3651,Z4119⟩⟩,⟨⟨(R u71 Z327 71),(R Z1631 u28 28),Z2768,Z3923⟩,⟨(R (R Z675 u10 10) u30 30),(R u37 (R u7 Z1973 7) 37),(R u123 (R u121 Z3038 121) 123),Z3995⟩,⟨Z940,Z2259,Z3439,Z4063⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2487 u128 128),Z3716,Z4136⟩⟩,⟨⟨(R u1 Z398 1),(R Z1760 u66 66),Z2806,(R Z3942 u90 90)⟩,⟨(R u71 Z749 71),Z2048,(R (R Z3233 u59 59) u61 61),Z4013⟩,⟨Z1028,(R (R Z2325 u105 105) u125 125),Z3515,Z4080⟩,⟨Z1447,Z2648,Z3787,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 Z1476 94),Z2653,Z3805⟩,⟨(R u74 Z467 74),Z1787,Z2815,Z3948⟩,⟨Z768,Z2057,Z3265,(R Z4018 u90 90)⟩,⟨Z1076,Z2342,Z3563,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1558,Z2677,Z3862⟩,⟨Z529,Z1869,Z2881,Z3964⟩,⟨Z799,Z2223,Z3319,Z4034⟩,⟨(R u71 Z1167 71),Z2383,Z3615,Z4108⟩⟩,⟨⟨(R Z189 u66 66),Z1586,Z2700,(R Z3903 u90 90)⟩,⟨Z599,(R u37 Z1908 37),(R u58 (R u57 Z2952 57) 58),Z3983⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2240,Z3384,Z4052⟩,⟨Z1213,Z2460,Z3658,Z4124⟩⟩,⟨⟨(R u7 Z338 7),(R u101 (R u65 Z1692 65) 101),Z2784,Z3928⟩,⟨Z705,(R u101 (R u71 Z2000 71) 101),(R (R Z3077 u28 28) u59 59),Z4000⟩,⟨Z977,Z2264,Z3458,Z4068⟩,⟨(R u123 Z1386 123),(R (R Z2588 u113 113) u122 122),Z3735,Z4141⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4161,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u94 Z1530 94),Z2657,Z3824⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1814,Z2830,Z3952⟩,⟨Z772,Z2117,Z3269,(R Z4022 u90 90)⟩,⟨(R (R Z1102 u18 18) u30 30),Z2358,Z3570,Z4096⟩⟩,⟨⟨Z157,Z1563,Z2685,Z3868⟩,⟨Z545,(R u101 Z1889 101),Z2888,Z3971⟩,⟨Z805,Z2227,Z3329,Z4039⟩,⟨Z1182,Z2392,Z3619,Z4112⟩⟩,⟨⟨Z264,Z1595,(R u101 Z2729 101),Z3908⟩,⟨(R Z621 u5 5),(R u101 Z1933 101),(R u58 (R u57 Z2956 57) 58),Z3988⟩,⟨Z919,Z2250,Z3394,Z4056⟩,⟨Z1226,Z2474,Z3668,Z4128⟩⟩,⟨⟨Z360,Z1733,Z2792,Z3934⟩,⟨(R u7 Z722 7),Z2025,Z3158,Z4005⟩,⟨(R (R Z996 u18 18) u28 28),Z2268,Z3501,Z4072⟩,⟨Z1427,Z2613,Z3758,Z4145⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z4165,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R u94 Z1542 94),Z2664,Z3828⟩,⟨Z496,Z1831,Z2841,Z3956⟩,⟨Z777,(R u74 Z2161 74),Z3273,(R Z4026 u90 90)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2368,Z3577,Z4100⟩⟩,⟨⟨Z161,Z1568,Z2689,Z3882⟩,⟨(R (R Z570 u10 10) u28 28),(R u101 Z1895 101),(R Z2909 u128 128),Z3975⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),Z2231,Z3335,Z4043⟩,⟨Z1193,Z2409,Z3642,Z4116⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1627 u28 28) u30 30),Z2757,Z3916⟩,⟨Z652,(R u101 Z1939 101),(R u123 (R u121 Z3029 121) 123),Z3992⟩,⟨Z926,Z2255,Z3434,Z4060⟩,⟨(R (R (R (R (R Z1309 u10 10) u18 18) u25 25) u28 28) u30 30),(R Z2484 u128 128),Z3696,Z4133⟩⟩,⟨⟨(R u71 Z368 71),Z1750,Z2797,Z3939⟩,⟨(R u71 Z739 71),Z2030,Z3220,Z4010⟩,⟨Z1021,(R u37 Z2291 37),Z3509,Z4076⟩,⟨Z1440,(R Z2619 u59 59),Z3763,Z4149⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1553,Z2670,Z3854⟩,⟨Z503,Z1865,Z2859,Z3960⟩,⟨Z790,(R (R Z2193 u41 41) u59 59),Z3281,(R Z4030 u90 90)⟩,⟨(R u7 Z1148 7),Z2374,Z3591,Z4104⟩⟩,⟨⟨Z185,Z1581,Z2693,Z3886⟩,⟨(R u74 Z586 74),(R u101 Z1901 101),(R u58 (R u57 Z2948 57) 58),Z3979⟩,⟨(R u82 Z891 82),Z2235,Z3353,Z4047⟩,⟨Z1197,Z2434,Z3652,Z4120⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1632 u28 28) u30 30),Z2769,Z3924⟩,⟨(R (R Z678 u10 10) u30 30),(R u37 (R u7 Z1974 7) 37),(R u123 (R u121 Z3039 121) 123),Z3996⟩,⟨Z948,Z2260,Z3445,Z4064⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2541,Z3719,Z4137⟩⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),(R Z1761 u66 66),Z2807,Z3943⟩,⟨Z758,Z2049,(R (R Z3234 u59 59) u61 61),Z4014⟩,⟨Z1032,Z2329,Z3527,Z4086⟩,⟨(R (R Z1468 u25 25) u30 30),Z2649,Z3789,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1499 u89 89) u125 125),Z2654,Z3806⟩,⟨(R u74 Z470 74),Z1788,Z2817,Z3949⟩,⟨Z769,Z2059,Z3266,(R Z4019 u90 90)⟩,⟨Z1079,Z2344,Z3564,Z4092⟩⟩,⟨⟨Z141,Z1559,Z2679,Z3863⟩,⟨Z531,Z1870,Z2884,Z3965⟩,⟨Z802,Z2224,Z3321,Z4035⟩,⟨(R u71 Z1172 71),Z2385,Z3616,Z4109⟩⟩,⟨⟨(R Z190 u66 66),Z1588,(R u37 Z2703 37),(R Z3904 u90 90)⟩,⟨Z602,(R u37 Z1910 37),(R u58 (R u57 Z2953 57) 58),Z3984⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2241,Z3385,Z4053⟩,⟨Z1217,Z2461,Z3660,Z4125⟩⟩,⟨⟨(R u7 Z339 7),(R u101 (R u65 Z1698 65) 101),Z2788,Z3930⟩,⟨(R u7 Z707 7),Z2011,(R u123 Z3086 123),Z4001⟩,⟨Z980,Z2265,Z3463,Z4069⟩,⟨(R Z1388 u89 89),Z2594,Z3739,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4162,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u94 Z1535 94),Z2660,Z3825⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1817,Z2833,Z3953⟩,⟨Z773,(R (R Z2139 u10 10) u41 41),Z3270,(R Z4023 u90 90)⟩,⟨(R u82 Z1103 82),Z2361,Z3572,Z4097⟩⟩,⟨⟨Z158,Z1564,Z2686,Z3875⟩,⟨Z546,(R u101 Z1890 101),(R Z2906 u128 128),Z3972⟩,⟨Z806,Z2228,Z3331,Z4040⟩,⟨Z1184,Z2394,Z3620,Z4113⟩⟩,⟨⟨Z267,Z1605,(R (R Z2748 u113 113) u125 125),Z3909⟩,⟨Z644,(R u101 Z1934 101),(R u123 (R u121 Z3026 121) 123),Z3989⟩,⟨Z921,Z2251,Z3410,Z4057⟩,⟨Z1227,Z2479,Z3670,Z4129⟩⟩,⟨⟨(R u71 Z365 71),Z1735,Z2793,Z3936⟩,⟨Z728,Z2026,(R u94 Z3204 94),Z4007⟩,⟨(R u82 Z997 82),Z2269,Z3503,Z4073⟩,⟨Z1437,(R (R Z2615 u49 49) u59 59),Z3759,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4166,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u94 Z1546 94),Z2665,Z3829⟩,⟨Z497,Z1839,Z2856,Z3957⟩,⟨Z778,(R (R Z2164 u105 105) u122 122),Z3274,(R Z4027 u90 90)⟩,⟨(R u7 Z1135 7),Z2369,Z3578,Z4101⟩⟩,⟨⟨Z162,Z1569,Z2690,Z3883⟩,⟨(R Z571 u28 28),(R u101 Z1896 101),(R Z2910 u128 128),Z3976⟩,⟨(R u82 (R u65 Z840 65) 82),Z2232,Z3337,Z4044⟩,⟨Z1194,Z2411,Z3644,Z4117⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1628 u28 28) u30 30),Z2766,Z3920⟩,⟨Z654,(R u37 (R u7 Z1962 7) 37),(R u123 (R u121 Z3036 121) 123),Z3993⟩,⟨Z932,Z2256,Z3436,Z4061⟩,⟨Z1341,(R Z2485 u128 128),Z3707,Z4134⟩⟩,⟨⟨(R u71 Z369 71),Z1752,Z2799,Z3940⟩,⟨(R u71 Z740 71),Z2031,Z3221,Z4011⟩,⟨Z1023,(R (R Z2299 u41 41) u61 61),Z3510,Z4077⟩,⟨(R Z1441 u90 90),(R Z2643 u113 113),Z3764,Z4150⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1554,Z2674,Z3858⟩,⟨Z509,Z1866,Z2868,Z3961⟩,⟨Z791,(R (R Z2194 u41 41) u59 59),Z3282,(R Z4031 u90 90)⟩,⟨Z1151,Z2377,Z3596,Z4105⟩⟩,⟨⟨Z186,Z1582,Z2696,Z3896⟩,⟨Z589,(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2949 57) 58),Z3980⟩,⟨(R u82 Z894 82),Z2236,Z3359,Z4048⟩,⟨Z1198,Z2435,Z3653,Z4121⟩⟩,⟨⟨(R u71 Z330 71),(R Z1657 u128 128),Z2778,Z3925⟩,⟨(R u94 Z681 94),(R u101 (R u71 Z1988 71) 101),(R u123 (R u121 Z3040 121) 123),Z3997⟩,⟨Z966,Z2261,Z3446,Z4065⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2579,Z3721,Z4138⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z1763 u66 66),Z2808,Z3944⟩,⟨Z759,Z2051,(R Z3236 u59 59),Z4015⟩,⟨Z1064,Z2330,Z3531,Z4087⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z2650,Z3791,Z4154⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484000 ok2484000)
