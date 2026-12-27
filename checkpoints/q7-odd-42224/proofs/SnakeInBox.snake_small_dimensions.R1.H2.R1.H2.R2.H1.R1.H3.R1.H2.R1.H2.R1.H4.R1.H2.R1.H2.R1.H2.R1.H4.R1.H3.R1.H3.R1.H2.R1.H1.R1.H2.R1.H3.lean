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
private def s2484000 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 864792845495894168) (lf 12986944727638820388896) (lf 3424565)) (node (node (lf 10470228114) (lf 138553901154406) (lf 10470228114) (lf 10470228114)) (lf 97926090784102505085681668) (lf 136905372803241) (lf 3457383)) (node (lf 53328528777233) (lf 62128917192781) (lf 2056439) (lf 10200973336)) (node (lf 3288719399) (lf 136903762043081) (lf 9408965512754617893054) (lf 12214255668))) (node (node (node (lf 1368199) (lf 126457259802696) (lf 1368199) (lf 1368199)) (lf 105565599924380) (lf 57731273252903) (lf 3473729)) (node (lf 118209782145171) (lf 8486430125394151096454) (lf 68727060930667) (lf 3424633)) (node (lf 11476983971) (lf 14295916691) (lf 1024053) (lf 92369446043676)) (node (lf 35737416622121) (lf 1558297154291458074) (lf 16712081601) (lf 17046683700))) (node (node (node (lf 42332338626565) (lf 16912449615) (lf 42332338626565) (lf 42332338626565)) (lf 69823216672815) (lf 66528037642343) (lf 3539273)) (node (lf 12416393353) (lf 12175328519692063703106) (lf 139104396091597) (lf 3506559)) (node (lf 100616656707747) (lf 119311441649815) (lf 16712130777) (lf 139648446742556)) (node (lf 12282388643) (lf 105181121517887267174711324) (lf 3383707) (lf 105565599039546))) (node (node (node (lf 14027071633) (lf 136353804124246) (lf 14027071633) (lf 14027071633)) (lf 1441187619047604256) (lf 132506789404901) (lf 3539287)) (node (lf 4228128799) (lf 14027432133) (lf 140203907735783) (lf 14362402902)) (node (lf 12416524455) (lf 66526426882073) (lf 208915598770268) (lf 139649252048936)) (node (lf 7010591510958326464662) (lf 53332690001951) (lf 3277083) (lf 12885549120)))) (node (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (lf 172627486793754) (lf 15772459235) (lf 3359031)) (node (node (lf 30238247673875) (lf 139654083887216) (lf 30238247673875) (lf 30238247673875)) (lf 125908377215173) (lf 1925227) (lf 3457387)) (node (lf 53330676293649) (lf 62127843385361) (lf 2056419) (lf 13087473688)) (node (lf 7449600047) (lf 136904298930389) (lf 17114833089) (lf 1597492))) (node (node (node (lf 40133852209157) (lf 139651399532616) (lf 40133852209157) (lf 40133852209157)) (lf 1564735) (lf 13208364209916567142438) (lf 3178821)) (node (lf 7896026205551422750854) (lf 44535120437257) (lf 68727060930637) (lf 3539321)) (node (lf 15369347235) (lf 1744981) (lf 17114800375) (lf 105563585773596)) (node (lf 35737416605713) (lf 16846151899) (lf 3187075) (lf 13087719478))) (node (node (node (lf 1302673) (lf 117661971955796) (lf 1302673) (lf 1302673)) (lf 106115691372703) (lf 66527500754985) (lf 3260747)) (node (lf 50031738724379) (lf 1925325) (lf 8855504637150434525356) (lf 11543830572)) (node (lf 127005875298467) (lf 9076770979996205891734) (lf 16711884985) (lf 102265856147496)) (node (lf 837769598262853778) (lf 123709890928845) (lf 3244303) (lf 116560715481146))) (node (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 1581241) (lf 136905372803303) (lf 3244383)) (node (lf 10671579287) (lf 15906611405) (lf 9372026984762097385646) (lf 15436144742)) (node (lf 8560118009301034123400) (lf 48933972287513) (lf 2072797) (lf 105564659515436)) (node (lf 9076653869361651826838) (lf 105785658223678075989245982) (lf 3227943) (lf 123158187999296)))) (node (node (node (node (lf 4630618117) (lf 16913031292) (lf 4630618117) (lf 4630618117)) (lf 16980123835) (lf 8634112179769926238370) (lf 3506487)) (node (lf 47832447049751) (lf 1026937276964839618) (lf 16040960235) (lf 3375473)) (node (lf 106113677861009) (lf 132505178579145) (lf 1728691) (lf 117657945423896)) (node (lf 11745452199) (lf 136903762026649) (lf 17114603713) (lf 14227767348))) (node (node (node (lf 40134926016521) (lf 15033172047) (lf 40134926016521) (lf 40134926016521)) (lf 35738356211759) (lf 9076870068535266394278) (lf 3211591)) (node (lf 1261056276323049494) (lf 128106595147973) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 15302230184) (lf 14295916741) (lf 17114783975) (lf 116558702215196)) (node (lf 62126769446953) (lf 53332555817045) (lf 3285391) (lf 117659958689846))) (node (node (node (lf 1433759) (lf 131955623329876) (lf 1433759) (lf 1433759)) (lf 140200551866551) (lf 66527500738633) (lf 3244369)) (node (lf 1286173) (lf 1925315) (lf 69826572574823) (lf 12214919222)) (node (lf 8486322024707295297670) (lf 53332287348821) (lf 16980599003) (lf 116559507521576)) (node (lf 170428463505446) (lf 121510330736797) (lf 3277079) (lf 126456320278586))) (node (node (node (lf 1728659) (lf 139653010145376) (lf 1728659) (lf 1728659)) (lf 1630403) (lf 128108608430249) (lf 3440993)) (node (lf 14966841503) (lf 778319) (lf 13577312605488510992432) (lf 16644104312)) (node (lf 837765199746654370) (lf 66526963769369) (lf 210015244632158) (lf 117659287601196)) (node (lf 136902151184567) (lf 9371950412022486253726) (lf 3408169) (lf 136352327729216)))) (node (node (node (node (lf 319495) (lf 116561655005256) (lf 319495) (lf 319495)) (lf 12953428125) (lf 15369789637) (lf 3350935)) (node (lf 100615985504407) (lf 98531217785703672605851654) (lf 15772442795) (lf 3482023)) (node (lf 1368227) (lf 8265082710607389065360) (lf 991317) (lf 131951596797976)) (node (lf 16040583343) (lf 9150593986187843240136) (lf 16980517089) (lf 15435874356))) (node (node (node (lf 110512261177481) (lf 16107044943) (lf 110512261177481) (lf 110512261177481)) (lf 69823350956063) (lf 9076870067985174806694) (lf 3408201)) (node (lf 10268893321) (lf 8560262138234951729288) (lf 130307900350637) (lf 3383707)) (node (lf 56628003282983) (lf 1540282755513507910) (lf 16577781943) (lf 126454307012636)) (node (lf 97318390276241) (lf 53332555767837) (lf 3449251) (lf 131953610063926))) (node (node (node (lf 5435957261) (lf 123159664394326) (lf 5435957261) (lf 5435957261)) (lf 9371810785588751483038) (lf 66528037642281) (lf 3359063)) (node (lf 1286299) (lf 6241787981) (lf 69826438291503) (lf 1597575)) (node (lf 1333122667527872550) (lf 66526963769431) (lf 16846250171) (lf 126455112319016)) (node (lf 1396149973036613654) (lf 1826911) (lf 3473689) (lf 139650460008506))) (node (node (node (lf 10537345171) (lf 138553766936676) (lf 10537345171) (lf 10537345171)) (lf 55530505183301) (lf 136904835899593) (lf 3539297)) (node (lf 18143888220177) (lf 1827023) (lf 16175194349) (lf 17046757502)) (node (lf 1351139265060642828) (lf 136903762043093) (lf 17114816735) (lf 131952938975276)) (node (lf 106115288604825) (lf 12986944728738600517712) (lf 3375405) (lf 14227767363))))) (node (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 1116998273120665752) (lf 15101321437) (lf 3473717)) (node (node (lf 14228357266) (lf 139653412798566) (lf 14228357266) (lf 14228357266)) (lf 97926681115943859833552900) (lf 132506789159081) (lf 3506535)) (node (lf 53330676293661) (lf 53331750395921) (lf 2023651) (lf 100065759117336)) (node (lf 7449485359) (lf 119311441666201) (lf 17114833145) (lf 12482723892))) (node (node (node (lf 1630343) (lf 131954818023496) (lf 1630343) (lf 1630343)) (lf 138551351525548) (lf 1612349146718330950) (lf 3506497)) (node (lf 118209782210711) (lf 8486466157489704943750) (lf 62129722712109) (lf 3449251)) (node (lf 15235080355) (lf 14698602707) (lf 827477) (lf 94568469331996)) (node (lf 62125695688745) (lf 14967087323) (lf 16711950529) (lf 102266795671606))) (node (node (node (lf 42334217805837) (lf 16913129596) (lf 42334217805837) (lf 42334217805837)) (lf 69823216672799) (lf 62129454243913) (lf 3162443)) (node (lf 7969822190145161576584) (lf 1695949) (lf 139104127590605) (lf 3539327)) (node (lf 127004935774371) (lf 9076798002144061571270) (lf 16712130745) (lf 94569274638376)) (node (lf 12282388627) (lf 123709890978005) (lf 3326217) (lf 13087752250))) (node (node (node (lf 14027202705) (lf 138552827412566) (lf 14027202705) (lf 14027202705)) (lf 1441187619047604256) (lf 136904835916005) (lf 3391835)) (node (lf 2080595991) (lf 14832771277) (lf 140203773485287) (lf 15033491552)) (node (lf 11342766217) (lf 53332287332425) (lf 16980599021) (lf 11543150636)) (node (lf 9076653869361651925158) (lf 69825498701855) (lf 3391773) (lf 13893107776)))) (node (node (node (node (lf 1597603) (lf 16643981379) (lf 1597603) (lf 1597603)) (lf 9224227823600260169882) (lf 15369789603) (lf 3408183)) (node (node (lf 30238650343447) (lf 138555109113976) (lf 30238650343447) (lf 30238650343447)) (lf 125908377247941) (lf 7449976939) (lf 3309933)) (node (lf 87045020344130017658339344) (lf 62128917192721) (lf 2056403) (lf 109961363914776)) (node (lf 11879702695) (lf 123709622493337) (lf 17114800369) (lf 13422362676))) (node (node (node (lf 40134925950981) (lf 14227767375) (lf 40134925950981) (lf 40134925950981)) (lf 35738356244535) (lf 128108608413863) (lf 3195205)) (node (lf 1253401) (lf 99135754527527676485877828) (lf 68727060930605) (lf 3187075)) (node (lf 15369347241) (lf 1531274456747122756) (lf 16712130791) (lf 13087506460)) (node (lf 62126769446957) (lf 14967070875) (lf 3195139) (lf 109963377180726))) (node (node (node (lf 1433745) (lf 123159530176596) (lf 1433745) (lf 1433745)) (lf 140200686117047) (lf 57731273269289) (lf 3293515)) (node (lf 10404368998033204142098) (lf 1794255) (lf 1957999) (lf 425991)) (node (lf 127005875364007) (lf 9076798002144061472918) (lf 1121531562716496056) (lf 105564391079976)) (node (lf 2523189) (lf 139103322218709) (lf 3260687) (lf 117660227125306))) (node (node (node (lf 1237139) (lf 131956428636256) (lf 1237139) (lf 1237139)) (lf 565315) (lf 132506789404841) (lf 3318163)) (node (lf 14966579355) (lf 8707854109071898083468) (lf 1974385) (lf 16107044871)) (node (lf 32438747504683) (lf 66526426865689) (lf 16980484317) (lf 13087637548)) (node (lf 9076653868811560468630) (lf 123710025195735) (lf 3260711) (lf 125357211287616)))) (node (node (node (node (lf 1170973287317045253) (lf 17046683715) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 12550774941) (lf 1876069) (lf 3522871)) (node (lf 84023517546408279781031942) (lf 1630279) (lf 15906726115) (lf 3408241)) (node (lf 123705863905425) (lf 132506252353737) (lf 1126035161941164210) (lf 123155503644696)) (node (lf 16040452267) (lf 136904298930377) (lf 16980582641) (lf 14362001460))) (node (node (node (lf 40134926082057) (lf 15034081376) (lf 40134926082057) (lf 40134926082057)) (lf 35738356211743) (lf 8781695141208057757862) (lf 3227975)) (node (lf 1261056275853262856) (lf 119310502125705) (lf 132507057873125) (lf 3441021)) (node (lf 1368103) (lf 14564368581) (lf 17114783959) (lf 117658213859356)) (node (lf 62125695639569) (lf 68725987057755) (lf 3350935) (lf 123157516910646))) (node (node (node (lf 1695903) (lf 136353669906516) (lf 1695903) (lf 1695903)) (lf 140200551866527) (lf 66527500738601) (lf 3342673)) (node (lf 18143888236557) (lf 1925339) (lf 62129856897071) (lf 12483354682)) (node (lf 1384489) (lf 66526426882133) (lf 16980598971) (lf 117659019165736)) (node (lf 170428463505430) (lf 139103053717661) (lf 3375385) (lf 131953878499386))) (node (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 1728707) (lf 136905372803301) (lf 3473761)) (node (lf 1318945) (lf 909391) (lf 13577312605488510795824) (lf 16912449543)) (node (lf 1053937981860438178) (lf 66526426767385) (lf 210015244632126) (lf 123156845821996)) (node (lf 101717107875993) (lf 1843297) (lf 3424553) (lf 138551351017536)))) (node (node (node (node (lf 581639) (lf 117661166649416) (lf 581639) (lf 581639)) (lf 16980123821) (lf 1062977070778040516) (lf 3375425)) (node (lf 118208171548823) (lf 98531217821735768159698950) (lf 9224444023324234498218) (lf 3539313)) (node (lf 1400995) (lf 8855446076609906966672) (lf 991285) (lf 136349643374616)) (node (lf 1450033) (lf 1794139) (lf 16980517057) (lf 16107044916))) (node (node (node (lf 110512261243017) (lf 16107823216) (lf 110512261243017) (lf 110512261243017)) (lf 69823216705591) (lf 1908841) (lf 3424585)) (node (lf 12416393367) (lf 8560262142083443769480) (lf 139104396091621) (lf 3408255)) (node (lf 56628540153895) (lf 1540282755513507862) (lf 16577650871) (lf 131951865233436)) (node (lf 106114751733905) (lf 68725987057741) (lf 3457285) (lf 136351656640566))) (node (node (node (lf 5435957257) (lf 125358687682646) (lf 5435957257) (lf 5435957257)) (lf 1581121) (lf 62129453998121) (lf 3424599)) (node (lf 1286285) (lf 7315529805) (lf 110620845065368920025317422) (lf 13422878792)) (node (lf 1333122667058085896) (lf 53332287348761) (lf 16846119099) (lf 131952670539816)) (node (lf 105015777091751) (lf 53332690034775) (lf 3490073) (lf 12885450816))) (node (node (node (lf 14295441555) (lf 139653278580836) (lf 14295441555) (lf 14295441555)) (lf 55531042054213) (lf 136904835899561) (lf 3391845)) (node (lf 35736342732825) (lf 1958095) (lf 16175194289) (lf 85772107743256)) (node (lf 1417387) (lf 119311441764505) (lf 17114718431) (lf 136350985551916)) (node (lf 136902151184553) (lf 12986944728738600517664) (lf 3522861) (lf 14228676692))))) (node (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (lf 1531963) (lf 8302034753247350751392) (lf 3506485)) (node (node (lf 14228357272) (lf 136355548954736) (lf 14228357272) (lf 14228357272)) (lf 117111747322053) (lf 136904835670185) (lf 3539303)) (node (lf 53328528744465) (lf 62128917192777) (lf 2023635) (lf 102264782405656)) (node (lf 3154468903) (lf 136903762043033) (lf 17114833137) (lf 12885426228))) (node (node (node (lf 1122313) (lf 136352864600136) (lf 1122313) (lf 1122313)) (lf 138551351525532) (lf 1612349146718330918) (lf 3522881)) (node (lf 6715326495144419672198) (lf 1646665) (lf 68727060930661) (lf 3473785)) (node (lf 11611218083) (lf 14430134419) (lf 827445) (lf 10469408796)) (node (lf 35737416605737) (lf 14832853203) (lf 1144052859925168320) (lf 105565330604086))) (node (node (node (lf 94568470151309) (lf 17046683727) (lf 94568470151309) (lf 94568470151309)) (lf 106115691405495) (lf 62129454243881) (lf 3195211)) (node (lf 1269787) (lf 1679555) (lf 139104127590573) (lf 10201653272)) (node (lf 100617059377319) (lf 8191327264458147414166) (lf 16712016089) (lf 11274715176)) (node (lf 12550824099) (lf 139103053766869) (lf 3162383) (lf 109963645616186))) (node (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 175926222913568) (lf 128108608659657) (lf 3490139)) (node (lf 86441664369572614550798358) (lf 14832738501) (lf 140203773452463) (lf 15301640199)) (node (lf 15637749927) (lf 66526963769429) (lf 2072827) (lf 100067101294636)) (node (lf 9076653869361651925142) (lf 69825364451415) (lf 3522847) (lf 116561118134336)))) (node (node (node (node (lf 106663500726406) (lf 16644595832) (lf 106663500726406) (lf 106663500726406)) (lf 12953542829) (lf 15772475619) (lf 3424567)) (node (node (lf 47832447000599) (lf 139654620758136) (lf 47832447000599) (lf 47832447000599)) (lf 954875284611965122) (lf 7449960491) (lf 3285391)) (node (lf 106113677910169) (lf 101553310987325458780586000) (lf 1859795) (lf 13892780056)) (node (lf 12819243183) (lf 136903762026697) (lf 17114800353) (lf 647220))) (node (node (node (lf 22541666230281) (lf 14228774996) (lf 22541666230281) (lf 22541666230281)) (lf 35738356244511) (lf 131407143526599) (lf 3227973)) (node (lf 48929945346057) (lf 99135754527523827993837576) (lf 62129722466349) (lf 3219847)) (node (lf 11544101026) (lf 119311307530437) (lf 16712130775) (lf 109961632350236)) (node (lf 62125695672337) (lf 9224371956933029675162) (lf 3227907) (lf 13893025846))) (node (node (node (lf 1302663) (lf 125358553464916) (lf 1302663) (lf 1302663)) (lf 105015911309487) (lf 62129454227529) (lf 3342667)) (node (lf 120409073868947) (lf 1925327) (lf 62129856929895) (lf 1105972)) (node (lf 6715398561535624495238) (lf 9076798001593970114710) (lf 17114833147) (lf 109962437656616)) (node (lf 1499191) (lf 123709890928797) (lf 3326223) (lf 123157785346106))) (node (node (node (lf 1269907) (lf 136354475212896) (lf 1269907) (lf 1269907)) (lf 581699) (lf 136904835915977) (lf 3375457)) (node (lf 12819095703) (lf 663631) (lf 62129722695761) (lf 16107233392)) (node (lf 32438613270563) (lf 66526963769417) (lf 2089087) (lf 109962706092076)) (node (lf 106115288719529) (lf 9371954918371161129118) (lf 3326247) (lf 126456722931776)))) (node (node (node (node (lf 73735) (lf 17047249022) (lf 73735) (lf 73735)) (lf 16980074669) (lf 1603340847951945796) (lf 3359035)) (node (lf 100615582834835) (lf 56630687899719) (lf 16846282987) (lf 3441009)) (node (lf 8265006124671624773776) (lf 132505178546321) (lf 1024121) (lf 125354526933016)) (node (lf 12819226791) (lf 136904298930329) (lf 16980582625) (lf 15033172020))) (node (node (node (lf 79791760605864921497911300) (lf 15302516836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 69823350956087) (lf 9076843046387410583718) (lf 3342663)) (node (lf 10330573015638421454856) (lf 8560262142083443769540) (lf 139104396091627) (lf 3506557)) (node (lf 30239321546787) (lf 990910679573217476) (lf 17114783927) (lf 123155772080156)) (node (lf 106114751783081) (lf 53332555816989) (lf 3375365) (lf 125356540198966))) (node (node (node (lf 927837191354318982) (lf 138552693194836) (lf 927837191354318982) (lf 927837191354318982)) (lf 140200551833775) (lf 57731139051561) (lf 3375445)) (node (lf 1279072873855819802) (lf 1053962173398220994) (lf 69826572574767) (lf 12885426183)) (node (lf 57727649128487) (lf 48934106603545) (lf 17114816731) (lf 123156577386536)) (node (lf 170427993604118) (lf 8265136760400524181660) (lf 3408153) (lf 136351925076026))) (node (node (node (lf 14161207443) (lf 131956697071716) (lf 14161207443) (lf 14161207443)) (lf 1859779) (lf 132506789388489) (lf 3490145)) (node (lf 53328528793625) (lf 1712335) (lf 13577312605488242360368) (lf 16912539772)) (node (lf 1417261) (lf 123709622509781) (lf 210015244501054) (lf 125355869110316)) (node (lf 136901614297257) (lf 53332690051153) (lf 3457321) (lf 139650862661696)))) (node (node (node (node (lf 1122439) (lf 123158724870216) (lf 1122439) (lf 1122439)) (lf 16980123805) (lf 1892455) (lf 3408193)) (node (lf 118209782161559) (lf 127008023060679) (lf 1941613) (lf 3252619)) (node (lf 1466531) (lf 14430150867) (lf 1024101) (lf 138548666662936)) (node (lf 35737416622125) (lf 6376104027) (lf 16980385985) (lf 16643981364))) (node (node (node (lf 756688309946753158) (lf 16643981391) (lf 756688309946753158) (lf 756688309946753158)) (lf 69823216705583) (lf 62129454243941) (lf 3457353)) (node (lf 14563877015) (lf 8560262142083443753096) (lf 132507057823949) (lf 3441023)) (node (lf 56628540137507) (lf 1540279456911376406) (lf 2039929) (lf 136349911810076)) (node (lf 132503030800529) (lf 53332555702301) (lf 3482023) (lf 138550679928886))) (node (node (node (lf 3288604689) (lf 126458199326806) (lf 3288604689) (lf 3288604689)) (lf 175926223028272) (lf 66527500509225) (lf 3473751)) (node (lf 1810589) (lf 6241755205) (lf 110621361574202983892762670) (lf 1695879)) (node (lf 10920940892388331929608) (lf 66526426882121) (lf 9372081034554964132026) (lf 136350717116456)) (node (lf 105015777091735) (lf 69825498701915) (lf 3522841) (lf 13087801408))) (node (node (node (lf 14295474323) (lf 131956831289446) (lf 14295474323) (lf 14295474323)) (lf 55530236715013) (lf 128108474212521) (lf 3359079)) (node (lf 53328528777241) (lf 1712209) (lf 16174948529) (lf 92369177608216)) (node (lf 1417357) (lf 123709622509769) (lf 17114718399) (lf 138550008840236)) (node (lf 136902151184537) (lf 12986944728738600452128) (lf 3375413) (lf 14362001475))))) (node (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 172627486793770) (lf 15504023779) (lf 3522869)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 125907840344261) (lf 9150666052579048063176) (lf 3178857)) (node (lf 53330676293657) (lf 53331750363153) (lf 2023603) (lf 105563317338136)) (node (lf 7449468967) (lf 123709622493385) (lf 17114833121) (lf 548916))) (node (node (node (lf 22541666164741) (lf 138551887888456) (lf 22541666164741) (lf 22541666164741)) (lf 138551351410844) (lf 1612345848116068390) (lf 3547567)) (node (lf 7895918115861830975622) (lf 57729796874311) (lf 62129722662957) (lf 3506553)) (node (lf 15369314467) (lf 14698569875) (lf 696373) (lf 100066027552796)) (node (lf 62125695672361) (lf 16846135515) (lf 1144050660901912768) (lf 12214362166))) (node (node (node (lf 9961593105864873607174) (lf 17047347326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106115691372719) (lf 66527500755017) (lf 3244363)) (node (lf 32437673631771) (lf 1794253) (lf 130307497500845) (lf 10470088732)) (node (lf 127005875314855) (lf 9076798002144061571222) (lf 16712016057) (lf 100066832859176)) (node (lf 12550824083) (lf 121510733455517) (lf 3211535) (lf 13893058618))) (node (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 1581247) (lf 128108608659625) (lf 3277149)) (node (lf 12819112095) (lf 15906480325) (lf 9372026984762365821102) (lf 15301927012)) (node (lf 15637749897) (lf 53332287332377) (lf 2072813) (lf 102266124582956)) (node (lf 9076626847213796245654) (lf 69825364418591) (lf 3178785) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 16912449603) (lf 4630585349) (lf 4630585349)) (lf 12953542813) (lf 15504007331) (lf 3473719)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 1026932878649893058) (lf 1630363545496281130) (lf 3342703)) (node (lf 88521223381137) (lf 101553901283135817486237712) (lf 1859763) (lf 116558433779736)) (node (lf 16040468655) (lf 119311307448473) (lf 17114800321) (lf 1695796))) (node (node (node (lf 40133852274697) (lf 14362992726) (lf 40133852274697) (lf 40133852274697)) (lf 69823350956091) (lf 9076870068535266394310) (lf 3162439)) (node (lf 10330573015638421454856) (lf 99135754527527676485877768) (lf 68726792429613) (lf 3391869)) (node (lf 15302230178) (lf 14832804051) (lf 16712130743) (lf 13892812828)) (node (lf 35737416572945) (lf 1810525) (lf 3252619) (lf 116560447045686))) (node (node (node (lf 1433735) (lf 126458065109076) (lf 1433735) (lf 1433735)) (lf 105015911309471) (lf 62129454227497) (lf 3178833)) (node (lf 981871590655615122) (lf 1794243) (lf 69826572574827) (lf 12214255623)) (node (lf 8486285992611741450374) (lf 1777753) (lf 16980599019) (lf 13892911144)) (node (lf 34638307581975) (lf 139103053717709) (lf 3227927) (lf 125356808634426))) (node (node (node (lf 1466515) (lf 138553498501216) (lf 1466515) (lf 1466515)) (lf 1614019) (lf 136904835915945) (lf 3408225)) (node (lf 14966579351) (lf 647239) (lf 13577312605488510992464) (lf 16643981319)) (node (lf 129205167022243) (lf 53332287234073) (lf 69826438225983) (lf 116559775957036)) (node (lf 106115288719513) (lf 9371954918370892693662) (lf 3375401) (lf 131954281152576)))) (node (node (node (node (lf 188423) (lf 13893173320) (lf 188423) (lf 188423)) (lf 16980074653) (lf 128108474425541) (lf 3522875)) (node (lf 118207768879251) (lf 98530627489893313900199942) (lf 16040943787) (lf 3457393)) (node (lf 2886000675) (lf 8855446076609906966728) (lf 991333) (lf 126454038577176)) (node (lf 16040452263) (lf 136903761928345) (lf 16980582593) (lf 15301640244))) (node (node (node (lf 92919001391241) (lf 15436734566) (lf 92919001391241) (lf 92919001391241)) (lf 69823350956079) (lf 9076870068535266164902) (lf 3375433)) (node (lf 1261056276323049480) (lf 8560226109437932765320) (lf 139104127639781) (lf 3359103)) (node (lf 30239724216359) (lf 1761367) (lf 16577781975) (lf 125354795368476)) (node (lf 132503030849705) (lf 53332555767885) (lf 3416479) (lf 126456051843126))) (node (node (node (lf 2214731789) (lf 139652204838996) (lf 2214731789) (lf 2214731789)) (lf 140200551833759) (lf 66528037642313) (lf 3391829)) (node (lf 1279072873855819788) (lf 5436448837) (lf 69826438324327) (lf 12886007872)) (node (lf 57727112241161) (lf 53332287348809) (lf 17114816699) (lf 125355600674856)) (node (lf 1396149973036613654) (lf 9298167940976811278492) (lf 3424537) (lf 138550948364346))) (node (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 1613893) (lf 132506789388457) (lf 3514795)) (node (lf 53330676293663) (lf 1695943) (lf 13577312604388730732592) (lf 17046683655)) (node (lf 11068532859376786292748) (lf 119311441764553) (lf 1720444884026638398) (lf 126455380754476)) (node (lf 136901614297241) (lf 53332690051105) (lf 3522857) (lf 13423370312)))) (node (node (node (node (lf 1237127) (lf 125357748158536) (lf 1237127) (lf 1237127)) (lf 16979959965) (lf 61029942616103) (lf 3440961)) (node (lf 100615985488019) (lf 7896134315035445444742) (lf 62129722712165) (lf 3375481)) (node (lf 1859747) (lf 14698586323) (lf 1024085) (lf 139648178307096)) (node (lf 62125695688749) (lf 6376087579) (lf 16712081633) (lf 16912449588))) (node (node (node (lf 900812294115631238) (lf 16644694136) (lf 900812294115631238) (lf 900812294115631238)) (lf 69823216705567) (lf 57731273498665) (lf 3490121)) (node (lf 119307280507017) (lf 745549) (lf 132507057823917) (lf 3473791)) (node (lf 88859811084653856798556166) (lf 12617996333166656798742) (lf 206716307046488) (lf 138548935098396)) (node (lf 12550856883) (lf 68725987057693) (lf 3547567) (lf 139650191573046))) (node (node (node (lf 14026940553) (lf 131955757547606) (lf 14026940553) (lf 14026940553)) (lf 175926223028256) (lf 108807456308923179341512744) (lf 3490135)) (node (lf 2214846491) (lf 7315628109) (lf 132507192090855) (lf 14228185172)) (node (lf 1333122667527872520) (lf 48934106505241) (lf 2072701) (lf 138549740404776)) (node (lf 101717107859607) (lf 69825498701911) (lf 3244315) (lf 109964048269376))) (node (node (node (lf 14295474329) (lf 136354877866086) (lf 14295474329) (lf 14295474329)) (lf 97926681115943860034904130) (lf 136905372803273) (lf 3424615)) (node (lf 35736342732817) (lf 53331750395977) (lf 8892402629997261095088) (lf 94568200896536)) (node (lf 1941677) (lf 123709622509721) (lf 17114587327) (lf 139649520484396)) (node (lf 136901614182553) (lf 12986944728738332016672) (lf 3391797) (lf 14362894422))))))
set_option maxRecDepth 524288 in
private def p2484000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22344e7c51b0f41273643d89cb8a4a1e824a7c61f0c1a264a2fac94f0be927261b289c08b7b16f42fa49c7808e193c35585c4938b22cc13049c3828e078a4e0c1031297252c29f48b99172057a2f9c6a30be526fe2ca8870917322e42f949bd860a10024ddc0a103cd191e32382c0937303ec12f49b7820e06c4019815f016e17d434c85d8936b02741a449b3826605624d8c367020e02c24d7c36304f60caa4d6c22903c526a607e89a8935704ac3bf436986d226a601980b6934f15344d2c5270f4119260a081e28b630b042d88648934704cc21349a18cee176a4cfc8b90bad26761b6853e9337116c18282ae933302740f3499786e614fa4cac4070a6e0a74232843492ef14ac2368976932704ec0e84991802e00640ea498f88c610c24c6c51304160c7c07480ce8cb31ae432c49878a16261a4c5c28b0669262628d8724930f0cd42a7855105160b521f5c3eb06460d0a4c2c09900a9260e11a825c93030c7c19a497f892a144a0dbc1b700a9107e0e8841f0ae525f625986438812106a2d4c5a90c860b024bdc4d107be15da4bcc2a308e20a7a4bbc29d129a143421a497581d60eac1f6418f832e063c0b449738476074a4b8c289083513be26884ee8c8b1914160496f8a6a07924b6c7eb09761fba4b5c2130ec525a61ef85748d6f09440f245c18b821adc2ba4913823205a233ec9130cf9259e12281e492cb051402a49638a5e152a4b0c5270a4221524afc07f0e7925763ce895b8a4e214a4a8c95112b31e444abc5230f2d254e011895292ab101c20d45e38d62178a4a9c9450a95254629285271099253e2de86a4929b0a7429b8348929722ec13249498452082a4a3c55b04152516295852d0545250e0958796928305040e081e6927f003449ec26f04e20ae249dc5170f2d24ce0a28933048e24e628381e8926f05040e081e08d6b19dc35a493581ce0152499c24703c124c617a82f7057524be0da80548cf71ac433d429185760ae417082908b7316e4338491f8816247a496c533068d24ae45d826292530e3c061492788f2152a492c12b0ec51fee3fd800c924707fc3ce4921872e0e3c429491f80f600323e1c7c30da6003248ec79708ea1e6a48dc7850f3e165c3ce45eb8d1a17aa48cc8e504b9245e2b8891591ee19b2489c6b90d21182630486b90ba5244626984cd121f011c16085c70d5a1912470c1e303ce03b405348cd919a0992464c8e11191230e11a88c304b9243631186758cee19d2485c3910a951abe35786b10cdd242618e8348920b13c42b888ff91ee1a42470c8e10f15239646a857291c3238438588b511ca146c41285930b0616542cb8823105220743ef890d11fe152c4848235120923fe083851b104a118c23d88ff121620843a6813b120b08bc48287ab037e1f12486c52d0a5e206c3d588e387be238a485c46308f620843a684d1036215cc13188d591aa1ada484c8e10e16146c41285970fbe165440e81070b0620a4293881906f2206c483c25f11d30f7c312c62511d215d2482c1070a4e206428d8825045208d43d5852f03ca078c043813311fe152c1a7837910360f7c481c33b120319642e085d3016123fe28d88250876118c23d88210e9a13440d8842511fb19f42e085ef02b1238645a88e511fa207447f87df11c208a43c5851b0a4e209440c85930b060e444118829046a08bc3d587c50a5e06fc2a581e303ca10ec2318133013a208440d84d107be15c447a84248cff1a8c33f48e191fe1f7c47e881d11c220a42c188aa91ff165c45548fd8b2a22aa470c8fd0f1622d447286db102e1fdc28d8527104a20642c983850a5a0c74411854b08c60a84410834909a2021c04e857311c21eaa309c5bf0c2523f645a881b07be15d435b85c10c361e2c28d8527104a20642c9882300fe1cb40818261035606c43b6812b0e9923ee1dc810307f523e6081826091ef1ae435b48f58cfe1a8c35e48e591ca1e2a479c6a30d4123c62038467086123be07d826491cb146c41285930b0616542cb85470a92150c4118829103a1f7c47287ab03ee07d4385874d020e23b60d888eb84ca17fe30e85b78b6e17fc0e548e98b7e1b0a2b1c5090a9e15442b148e5846a149440f851b104a239438581ff0e9a06c447485c10c360972474c6090d6e07442b981330276132c41088e7880e10c2472c527103208d4083825f0c36170430486b703a615d4043808d07b2206c18e834691c708d4046857511c3074c46cc6bd0c1b1a8c30645638ac6236416a48df8676237635e88db8d46196a46cc28b0835235e18f851291ab1ae430d46078b7e181a469c31d068517562ff86b10ba9173631a85b3808e16cc2e648d1877e0fea464c8c9104d233e083825e919b1874465c6b10d5d2326290878a918f0c9c28948c58d7219f2461c1d11183186c45fc6b90c1122f612f88bb8d4222e6351861e8b5f000402385ab0d5a171a2d6c5af0b5922de292881e916b207c292878a916716fc31248b1878a0f3c16a48af810e074a32bc6b10cad22b600082c10b5a1a7432348ab904a22a628d878a8c0316e430048a78d6217fa452c46b028e05a2168c2d10019228e09d8424914302441f0833a913f0c041de8400913b0ed41ed83fa9137226c1ac836d1035226e42c835d103922661ac83710e21225e4248359109522561448334912708ac448c1ab04b9) (q (ReplayFast.packedGroup 6 0x8bc4dc4a558b6e17c2529c7310b5303ec47542818b520a02528c133010e07aa453c7e3114d293e294852f0f7d293622a815e943b28741a44a4b820e23aa524c237047216ea523c47312a126be32b89ae948b11e44a84a43898612dc48f4a41838607043404a3f845e25a248fc78f123d28f60f181e701da28ee03580a69473041c07d8734946f19642e94a1d81460fb41a143698c3e175c1b4499588c6101c50e8381053a2654217802103be052c0a4894d09ce0c941684a3592d21ec2519c42f086a065c2734a31853a101c4ca8a2f885e065c516c119029928ae46e8338945308bc513c25d144b235450d4a23860e0bfc4bc4a21899e18ba50fc4070b9218f427b84f5093a132c20d842f04ee0a4c1554a1d870211b42a54a1b89a215ca50cc5bb0c660a6250ac52710a927de31d869493bf1f242938782936f086c3bd497987ba0f8c48749778066116c0af46638012198a4b2c5230fd5254e29387e4928b165c2c187f4923f002c0048680914f002c0048688902b17dc320481183a223642b9480d91621e4a1b4c10706d120262868342900b22fc4c94803834a0972400c00b00121f0a3ffc00b001219923fdc03306de266a3fbc00b00121a623eec5970b2a1fa232ac6550cda0cac200827705fa0af23d4c6110c960cf23c4c4f70ed717cc34a472b82760752384c2ef0b9a0a6a376c1ab09ed1ba6295852d10b91b9e4cf80b68dc7021c09989768dc3229c30546df868a0d1c29b82a08db7102428946d1838e071416744338866140c21b40cd819a0b3a364c36f123d1b1617b8952801b1bb400646ab8dc61aaa351c6f50d451a76362869c8d331bc434c46978da21a5a344c6d70d111a0636686808d8f1b7c3fd46778dc219da335c6e90cd5199636386648cc71b9c331465f8df2197a322c6c90c89186636d86188dbb15444ef46d985ee25e216ac6dd05a909c601182708d6306644b246ad85ee2512151c2f705450a7e17b829e85430bdc150429b85de0a6a14cc2ef05310a5e1778296853709b414d429984da0a6214bc26d052d0b5636c82d48017002c16a400980120b52006c80900191aae400800c8d472044006469d8e12003234cc80d00191a5e3d4800c8d131f7400646818f12003233bc7ff001919ae402800c8ccb1cac00646639006003232fc815001919163b5800c8c331fdc00642cf859e0032138c271001909ce139800c858b0b14006426f84de003213ac275001917b630c85ec8b8718642e142c18cd60b022f4c69d0bd1173e34e85ce8c671a74319462f8d5a1912000c6ad000118ae356862a808f1aac02346278d5618ba072c62701c917de31385f68bf7189c2fd463b8d4618ea2e2c6b10b890e8633b83a08c9719dc32f463f8cee18fa247c699091d004e34c80128c7b1a6434b45e58d321a022e4c6990c79123e344848e874319941d045c58cc60e82160c64b058103962f280e4808f171402345bb8b92011a009c5bb002516d62da801292cb15f424884f909cd24f60f98964923f116c4db45cb84ea247a148c93d05210d561aa85ca92a709c44a949df863e277a4bbc38112ed25e61388978827f006409f430f85da0c3a13fc26b04fd136e17984da89bb0bcc26e43e985e20fa2141c26b05050a061358280806b005401a429b80360a6a14cc01b05310a5e00d8296861b0bb41864093802e024a4a2c27112890a36137828c807f007401f403d803a00f218cc2f506310c6e17a831a862f0bd418b40a7803e029a054c01f0151029600f80a4829f00840a7414d804205320a8c02102a1225e50a889687db0be41f6428f84de0a3a273c2fb09cd13a617d84e8882309d420843f185f20fc21f7c2f907dd0a8e13882a2853f09c414f42a184e20a820c9c19313ed25d617c89748d7314dc14e842e8b97023419d45ab8b96011a2c0c4cb0b0100062d580008c2f189c30b46158d72185250bc0a103c9177e1ec85c0837306e402a45ad819600042d685de8d1b23dc34f45e787b20d0a1f3c53b014607921f2c3e707ca243a085c0470216171435585e6869704ec2688428868b0d14282834a8c5314dc14e834a8b5316a431445cb8d1a172a50ac36506a62162509c7cd0fb20f7c3e54a11812e0d1a507c09d068d283617d82f7086d25960f281e301322592505c14503c50e961d283a306850b96043833a85c70b9417182b4848f09241238054941300840118436940f281c22e84470eb1281e3a68449104124be0dd892e84af095412b8054940b02740614065806e0192257c4af095621d2501c30509ed2806012815a93ff101c21749fd88ea106a4fdc087068d27e604383d9068d27de24b817293eb00e40b449f387b60ce2316c69d0c5927c604680b28d431a84351869493df14c4207851293db110c14a82ab0672196431b465b87f616e62dc865a926707b4499432386920d2c19183ec93d723142f749e99166097a326c64d0581279e45889e59182097a4f1c44f02bd2786282833493bf0f141d649a9860e0aba49ac1e703ca065449a49a7872e121401d82b8930f050447048b1811a074a35ac0fd080117761b789a88bb71ad42ed45d78d46175a2b1c54d108e153c40a89a710ae22c42b189870a8a27422dfc5bf0bb927760d5894a8b8f171c02349db8396175405b49d986e206ac4e049d7852a108a4eac52510f5274e28d888c93a3) (ReplayFast.packedGroup 6 0x233a59ac3790a952cce08382649663135c4874b2f91aa233a2d7c137026a16ba559cab301692abe046835f155d2cb62df86c2965715d448a83fa96530c741bc852d15dd2c9e1d183ec91ff23fc2b94811886a10bc09984cb10212c362968b0c964b23dc50d4b2388f6152a0a6c52b08c60532590c52b08c6152a580cb0107f12c7e1f083db121d07760ee892c963b0bf415a4b1b846e2c6611c890e962f111426984f4962b1214589c38d0a95135626a84cf121d2c4612f899f01692c3e182844309dd234607e88d0886f11bc21b4b0d870212142a54b0b863a2252584c25d0c3e17cc56a49f780620c2458289f709e92c1e26882370272286c47a8428960b110c14a82ae960702744da83450a2215fc0f24b018b720ce20cac34703ce0654078825895ff11a42a54afd89a2108a57dc4d113ad2be62ba88dd067d2bde0e08539029207aa57ac30507fd2bbe1a48aef06852bce09981ab11852bc618e834906222bbe07780a580d602923e1c7c30d852bb635e8968921b24341ff4323868a0d24191851101e20f9a575c1e303ce08a404388df0aed2ba6151838105412b9e146841a95cb0d0421a4ae18362056256dc23503a12b461ff8a598f8619e24f6c31d066923060848262902b0a54515480183ce1f660e187d5838209c23e9c35b119e186c3e7c6590675053620384350232053233ec67d09e91f2e46081d28f930c1422d84f48f8b129c27847c39166099233ec67d08451d2621186830c960ce2364c1b1046a253c4c145d995921f543c185250f9e176423c87c50a421f5c56d87d315c21c144f687490b2a165c36487cc8da7069c52c45d98f0614943e785270f9214843eb8ac90faa2b843828adb0fa61f642ec89ed0e92200456884c5063e15443b381a70da6144c03787c28da714943e785270f9214843eb89ed0e922b843828adb0fa62b243ea84070da61f441a7837907120e343e587cd0f8a0a540198977102a266a400c7830a4a1f3c29387c90a421f5c56d87d315c21c1456487d50bb227b43a4812d10021b4c1c4838d04361f343e286c98d921f02400c5d90a4e1f2429287cf0f8601bc03885210fae2b243ea8ae10e0a2b6c3e987d90f8e106c289828b0aa2153c4004ae18bb21e0c29387c900f61f0a56dcac915c21f524efc1c103c517662ec870515b6277c03f87830a4a1f3c571c12904412b7e08188ea95b72b243ea859715bd176656d8adf15c21f4c2cb87c10b2a1f3408389ed0e9206c447587828adf041c0d88033060a116c05b85d90bae18f430f867109ea098c2b783fe8fb327b43a485290a5e14ac29687d90f461f443e5808d088a04ec26881d5157a1092570c7830b2614843eb4adf8fae14843c149ed93da2b6e3ea8ac98a361e0a4f6cadb0f9e14943c146d388122b2428185930fa6101c3e8840b0a1a1b4c44a83350b2a1f1415082770f9a09d41b7806b069227b2564c7c7078a2b2256ec0fd01612b6e3c185210a4e1f5c3e485970b2a164c3e087cd0fa604ac09387670f8606ac03d8a4b0e092ad614a8ab495b323fc5584ad78b9219ca56ac1b112ed284e561826493db1f2c3e6830513da160c5094ad382520b42568c7c7096e130c4004aaf852a2aba567c40708692b3604383d90dbd22e645c826495970db44e04ac9879e2002563c0f704bd2b1627b8ac38c7a1882188c52d06f2234a175c31105d506f60c8812102e506de0de81b6958308d40e94967837e259a4d6c1331359173621284230272173255fc9a10cea02c44fc83fa8b9b173414b4abd8bca183a013c027016d26160f7824703c607940a58984957714ec04e8908957307040e1826e8c23184455bc64b06752ad6225813b084e1a1430989929567175c3384ab187be15c20a6c52b086a10bc0cb814c955f1ea40ea4aad8c96184248bc91707f129962968a64955706c4477491189ee13c4185830112212aa614e842f086a28740cb82d309cd2a9e11d88d992d223644584aa58f1611b43cc4aa3847608b64c988d91435037e11680df04bd060e0c3818302b1037e06f8208954314e4207814908612a7e1ec8404953b132c0a48438953703d404580b492df092c4b7499193221b3a54cc51b0e89294605a8a5102b9271e4e3830c952f210c00580090d452a561ec85749527146c3c84a91845e2a3e0d8825c8983198c26040f9805a03e405b46638976130c41d800b00120032260c875106a13040058662951b1e6c25d87969517153c2a8891e9513069c0d88768950f090c12085c6944313dc510830b0b8d2a16081825e950708bc4014a818066056a53fc3b107f529f600b80150169137634784dc94f70bb417984f485af0b6416b832a925711640d8892b0a7d29e613982750a2529de17682f107fd28c629b8465146129d622c81b1129529ce53987f50b0a1fba539c5890b362222538c21f0ec529be17982f10ae1297e1f18a5e944313dc2788301144117ae11e84d50ae517862658430819708ac12f861b117e185447b897303a2081c1048a690aea15cc044808b030e045c1cf80cb027e17ac2f04a6d8e8a29ae293875094d308bc50d4a6791aa097a1b4c1b1020e0da41324a6588f20e042a54a6382661092530c4d10ae1127e267849f09e1297e11f857493fb0a1c4fe4a5d850e119420d4905888a134448248ff91fe13c252dc025016d296652a897694af))) (q (ReplayFast.packedGroup 6 0x21f221ec7570eb610f43ac4bb39766113c22d881e976721d422a882297630e141cb829e975f1e845d6c58d0f2926a601889a897571d6c5b08760975308ec0e84ba78bba17562ea81ca974b0e3444a45f588b2265c2fa8976974728ac4b44a118c0e072a2e8c325142116ae2d585d101252e6631288ce967726544264b1f877e040c1ef8357165511fe23f8b12962f12f42598a9695f707bc0f246098c12074a578c0b50c12075a574c52510f12b9e09985e09553143420d4a7b8a562b9a26ac1b309a915be1b7856e868311bc1a040af8a7202ba511c2f705f610ca488ca7b122127de29d8aa8932b14e44ca44d588b627da13cc52d15e109ae135827885e30bc451140758a7201d2179c2f309a92b861788b1e8b5f00642d743e585e20f924bcc2f112f1027e001809e943b14ec50e493596b224d21a0c1f50681261e002898694bb068c58b4a4f887a2bea057c1f5015d26d629d89b4886f14ac21b49fd880e29724e6c4bd13f91c2600d8708837314bc0dc472f8a761cba141c4bb0505198e25b86628fef20fc3fb418d804206324d5c55916751b660118ae88d5b008c36c42a380461ab2150c0230545053e01182a0824304840a7477f888a2b8237cc52710ad1ace03580c2826314a40988601934a215a098c529139a04c4294860102521dfa098c5290d661d8437c86ad0a5a21942958883149e04c44d5871f155e2e644148b9388f22e4614482b50572017c01e49ab80fe1802098c6b302611dfe03e865e8d6714a44e686010a5201f4093865e8c0314a43a08b930f422e444388ba103961dfc3fa86010b2e223a300c6010d6614a41df851d0ac226ac43d477f8a52293c29688650e822e4c43887a1039618144d08b9d0e3e01ec32f8b911742040c47581ab024a1dfa5d0c889173f164c5cb4b9d811a0d6c56e4b918a521e8430585291722223c527852b11061e843b0813b0e822e4c43881d1128a040c11585d9042a1dfc5cdc1a511d527964f281d097330e341c888290e3e2abe09d8aae972f148444740a9809200dc05480c2972b0f0c1e4800a96bb12ac5ae460b8b6e182a5c9c5290b2a223c5c8c5290a421e824d5c4ab13552e3e3c58b610f252e3640f8b6110b52e2e429831d10c12aee1a7836f06ae0d8c38d88611576214a5c4c2950cb20cf25c3c1e5170b028434c4b8380fa1cf25c0c1470a722b3a5bfc1410d312dde43f8539028e078c3248b7696fb09140df81e296f7079c5bcc1c116ef070c34c49b7936e222a5bac1250d312dce23e841a8c870a2423e864296e301f43404b6f8c921a02567c467159d2d062338b4095cf101c2178a3305921244573429f80460a7a1f3c24707ce01525b6c1bf028a09340f14925835624925b5c40f04e92da6035827496cf0f7c57a4b6583861a02531c8c514c6078a5b1c21d0e4d2d8622184d10e912d7e207814308612cd62968b34930f001c4c34b5d919615825adc65906710d0629783410a9522b61838109080116e618383fe84fb16e419f427984f209f445640ed83ce03b40f14b5786de0c145ab46af877e040c3574b59803e00840f34b5781fa0efc357c4010d5e1582272c147086610d403a84e50039261e0e0898696ab070c5aa4649838219225aac06b03c9029e10b872480e701cc0534b5382561dca56cc43d09a22b625a8c23709b215ca5a7c2170bb12d3611d8968969721bc2c9886a9693221c2c18888968f21545a2c59310a12d0e3f381ab0ee12ade3be85830efd28363f281ab0edd28263f681ab0eed26ee4dd85a10b2e221a4ddc7ef0b261fca49cc52111c314743cb47d58fca165c42a47d38476286a27dc7dd10dd05464898150813f070c123809f00a910b61ef84d1081a2adc34141d984760762206c43d0849027e04f81e4856706ac37f41b98a6a14ec44683df10c103a60838b3c814f03a40534029805202da0c7c1c10292079a01fc03f0185063621582a0815f051c237818f015e06340f1850f038224e20c6c46f0a9606340a38199003a10d4011829f072e1f54470401d828e11bc216840d003a13ec0b4418d828e11bc21b843114120a7c287839711c102be0c7846f0a96051c5068003000e070c0f381e301da02bc21b84310566101c0b4812f031a06e2057c1470386078c11481e7012a03b40438003031e11bc2a5834f141a15f403a859f0b42164c0db88a5004a0acc21a84070fa602bc4bfc86f0fff14843ca40af815e1c5428e871c815f03f405785d70c3e03f412f87eb0a3a1fca3e9c7330df61cd4394874107be1f4a03ac1c303c606642be81e700ea10344bf84e6831f051c0c7872f838626ea0c7c46f0a960d040a387ff02d2063c27d8147081a1cbc21a440d8a1e10340f1857d09cd0d060a3846f086e10c41a0850f03cd2d062038127127309c421a47ff88de152c0a3801d0e5f0d043ea81e6803b00740a3846f086a1424287840f14f10ace159829e892f1cbc3ff4077837e14ac2038463086a28cc21781490ab2125c289820b00ee09ca0f0c93903c11d2614a835707be1d2259fc83f096e130c3fb4b3d80660dbc05b4b3b8aa6156c54b43ad80162cea193c32700da0eb259dc00905aa072453c41e9876a0f741fd41bb860a0fe20dac1f9037606d41238055013207a259cc09d0a760dec48449858a7226122f4c5e90b750a0e2308954801f003c1414b378c36) (q (ReplayFast.packedGroup 6 0x51c29c846b086a143c0f380ed017e06da618c95d003b07cc0a38539176211bc00e49578a720d3c6138c3103ee0e444ab8c430f2a1e143d087930f221c941ef810307720fec336865911ee0cec51f80870f0606fc0f2822912d1310e1c88bb1072e258461ac59314f625424abc39117620e5c6208c350f22147c3cf859314f6255a620c7e50a3e1fcc2c98a7b12c930d637c8c35187b149c4254c358a4230ec61e85d9186a30fe2c98960987b085c4b04c3b8ea21d7c2c98a7b0a461d5a61cc175025929ee2318a7a986b30d461bc527109130d651f86c311662a442938850986701e43634c31984e1e7443687f1111a1d744308c330e7a14844458c2b0ef608546184c3380fe2572618c5d9045e30be5428c2d91aa28fa615c103173530a62fe81ca984f0e141bd895c984b0854611cb9b0ef5308630d8a84878f0f1c1e8891e97ab103c5ea442b814210ac3974c1f893a131454484f69833306459c499d88ba2672400c1f3028e200456741b583e6051c0f04179828e06d2021c4ad008605e260ec147036a05a260dcb790d3205240f14c1980f609c260bc111021a015260ac1270d31304e2658c08836f06dc4524b7b83e62dea608c3c90fed160603f885289e716042794bd5829210d249ec38f17a9095e5ac8257127904560258114981f1b6c5f44c0d80fe1cea605cc0b06a20d8c40d4c0b90920d5c40c4c0983621f22603c07f0e4d06662378485029d007621a84330a1e079c0f1809503320072602c0790d31300e10b821f0bb22a0c3bd4c0197d22552215c42b06452ffe03f8732970f2de45c346ad88721ab42184a238786288a5b1cb630f792ff603e869897f7143c0a387d90869072603781c897f32de40f14bf3880e2fcc2894bf78fb2144a5fac3cf17dd2fce0a387d9159d288e1e483751446002413888d297e30dd45f489ec97df002400586aa97db12f425f8beb801604b25f4c28b17cf0b54004800b04dd2f86144840708ca0a0c4b8885f0cc60c741e2881697bf102c2894b0b878a2cfa35bc1bf0d6d0df61be83cb16152f76035808097b3117422c882297af06c42fa4bd588ca101c4b88b3f063e0f1444a4bcd8b7e03a2011c01f00460d225e5c01f004207825cac22904bd2e0e095887a937f2e0c4df888e9707160c2c6886e96db215c2c1885496d306ac5994b3b83b610d2596c4c3114d05860b08ace8ed71dac0ae490d820e243412f43e988020e741f44ae585122aa45d24a67879a24be18e881680a7014c4974a2380a62e520dac05303690eb602983ac813f014c04f43e780a60f9a191c053064526160298984836f014c0db400980a60022005c0530015091e029824684af014c12b493d80a624f249ac05312690156029805493ff101c25f897093df155c0e289ee93ef101c14585130ab2156c3fb4963842a1dea46ec21d0101211e05889f915e9210e1e283cf0fed1d9610a87648f8f051c0fa872f068211bc0df8b6d003a1f1a41dc05f00c605a241bc06f038a1a5a41ac46f08c61d5a419c759104207d458a482f88de24c2386c31d06f21c32416cb830d31205e1bb88948fc7008421a47c795ca079a3d6c52310b51e3e427884910322cec3d7470d859a27da2e7c8530e7a0f4c44542d987f60b641ff40938b9e024a308c22f04bd0bee0df81e6859b103c2868377129a0b2e00f8b68858721fc240887c80a72f545e5884300a6165441940538586014c41b89ff106a0b2c38682f717b10b2e02988370f1e1eb4166835b011a0b2a17bc46f0a5607fc48542cb94460b2c02988370f1e0b0c17b82fb086e04cc166884705eb0f7c3084053859a288c3f182cb058620ec17b82f516c2205c242882f0e1a041c029835b105a0e3415d8931004a1eb40468235016a2cb44bd405392c620ec1658a230fc60b345b08817105e1c3446e87ad0a5e0b0c0fa833700a608a411787c7037e2f824b1c83b0596288c3f182cd16c2205c417870d020e299c4bd48dd87be08d41aa88dd12f524c60fa8962905f0b0c242839712610b36166882e85f32f7c13142cd85ee0be418882cc94472f2c2cb8842908f1eb41658adb0fc520fe115825c8e9f04cc04381e085870b0c3a7478f85861d3c0a3846f14450b0e3c782c30a3620fa24bc1070362296457a42cd905a149c3c742c385860b2e423858317990b0e161878f1796210c2cb87e317ba08bc5a742c38f1e2f5c16182cb059a125c41d85951066165c3f1878f17cb040c4764be3864209ca5f0ca3b03c9289e0d88a2697bf2b0c27a49ff88c627fa5eec83b17b706c42ff825c97b3148c416483b8f1e20ec5ea859317af14844214bd5907e146c3c74bd3812a079a5e8c22b1509042608485b2979f28443544931807624c24ffc2f705f614ac4ff4bcd90862f2e290878e978f085c5e344c9824e04942644bc9979214943ca4bc98a4a2e3a5c6c873171a219a5e3c12710f214943cf4bc5966a2c4c14f4bc38a5611bc2a54bc1955e208a5dfc53902922bdc05d81e28d1722fc47b8ac1096327e42ba42c185821a2c25846b188da1ac42184bbd8f3606c43a24bbb8eaa06c44354bb98e021e6c3c589770e892ede3f487ef0fbe1fd45b087ec95f31d543a687530e8e1d6437e83df052a023457c4bab8eaa1d343a98bab0eb12ed63cd8a1b0f3128d651a87b2887b10f45da8873088a21d25dac43f089e) (ReplayFast.packedGroup 6 0x2a4c03f851b0bb22624619822f1909225e3e880c1037e225c28c899d152601fc03d89890206322428d85170d021e4c3c58797177e0d641448283045224ac3cd489781821aa44598607112e01fc03d8ac9142206fc392868102062e545df4ac983961e6244bc6a90fa2085c63e889715920f7c353867511f62f3c3924c8b899615da3e8c0c1003a14ec04e8c4b00fe01ec484831d124209c41a383d919161f444c486258c4a2a123e8c229045e2efc3e84c8b984e103c644c51b0f31321e5418a70990b23545424c338f0628fc3c94c2f825209c2060cc6301822c625acc2d9113a243a060c0c1003a31fc5ac8c330bb208bc03f873d032a30bc4304c3396b231fc060801d032a319c54c84490a3630ca633c51b0f25065629d809d063a24840ca81e496b331fc03f8b590eba319c3ce4b59988a2a6463f807f00f603040918b5906b2112429f86a911662624081851b188e320e10a876296b31d4c3c9873302062e6c10a87708247154c0df853b013a0c7417d8b5914f2048c6134c81851211d415a4c7f98962572619cc330f0531f630381cb0f2131ee28f888a8183030458c4c798a361fc263bc3df0675030662e801d0182214c63b85d9045e02ec03f873d150a186c47b8a3f0aea21845c583d903720d1a63bcc5d0182214c3ce875d00fe319e39e8103189a30943ce45df86ae319a060cc5d003a030405d851b0e8a1e443c1844900fe08bc61987250f262a1429d831d0c36177c1a34c3386b228fc346c68d0a7d030662e801d0a361d143c880c100fe01ec3928681188a040c224878d0f0e1b2c20e8c3305421e4c1ef83590a7e1a9c33a83ff05fa319c53a85170f16247415d4c338aa606fc29d831d0a26102c49d4c278aa6144a593c0f1164d2bf62ff825e94ff0f7453f4963988e258a490c5110fb226d200ec01d1242309c3d04921803a1e844e9801d924200741c8864d9096149c3ca40bd88862bf200ec921072214bc32681f3003a02f44a08c3318eb254c3c24c33872230cc61fc7990a4e213a619c391072e0e141a78c7518661d9c293881916c230fc4284c33986601e4293868098eb0e1429e89c918e7149c3c947678f261e2c3c8872507be1d9a638cb6110a131be5c7879a822b039c08a825898db2d840064b8d971a21d2635c85b1792217a490c92118c71e545a8c51b10d924864908b19989e1fc2490cc5d18c62482515c29507be0cfc46d86bd0cb219b408181e90b720b64558857516a2135c58c492190a60dec4e483df003a21fc4908825052a1bbc405883d069e01fc5158c0298c30f7c6304c6980f61a62633c3df052a28ae51583df052a0ce408183df0cc21964459866d04be2b1c0f485b905b208dc48784d71561319628d879e98c73174631838f1525318e62e8c6307be146c3c8837b0f25318e62e801d069e146c36587870f1a1e643c58791088e0dec3c982950e9201fc515833909ae136439285750cb2040c11c866d05b207a42dc890e98c30a545158a3e98bf049c3404c5d865214644ae4767852a040c1dc865b1431193600e864d0ece1fc43fa87e90fda0e141cb83910fce1f7c3f28b610a3e26ea3b3c64d0ece1e54436839118791d9e326801d0ece1e743d08799070a0e5c1c88b8f0f221e6c2c98c518a3e1e7a3b3c64d0ece31341c88960989b148444547678c9a1d9c4468c2787221be23b3c64d0ece1d741c88a6a8ecf19343b385271806040c626838507222724615876f042a309a626c10310a60dec4308c2b12c6309e2ec8a3f11aa1842601c73d07221cc23b3c55f0c9a1d9c29389c9042e17641178a3f0d8622cc5478c0307222d1a4e4c86107222122090c19102411d9e613864d8c9a3112136c26d14321ff2326cc4f189a273c54c876718a200741a789c9071e281c29f869f0d4e196433a8c5707be314c62d8239046e146c3c3878d0f321e2c3928749052a16e408184d713e616cc16c864c98b71a7c62cc8f712d1315e29f86a90c0e072c3c94c55834a2702629c01700360cfa4e4c34f1392315435488b3042a314a4e4cc550d5222cc4e487310ede040c62349c98a361e643b18725089206944e44ac98a3221223b3c07f18a2085c54c801d069e315434f88f71592087c3b34ac998aa1aa44598a831591315629f85190892213a618c2151861314e4c48a85045e2b22628c37b189714645494c47834a0992618c25d04be06940818722803b007461881470a72311c6298c511895314e0f98147013a1cbc0c7868098a30e3c14f8acf127530c600e8c31189f146c3c245b9820216e2618c01d1862313628d879498630074618838f188e312e28c879087630fec16c83b10c5d2b1e11c8ac694330f7c19c42ef85de2862624c8f712d21ff2618c01d188a30c400e834f188e1e843a2878b0e4a1174081853f15961aa40d288b30ec6097c10a822f0f05311e28d801c8b7716ec52481a18342098a618c01d1862311628d8c438a2a1e7a3ebc863147e1f5a618c01d069e087c10b851b0f421d143c587830ec6117454188bb917614fa3b3c771147e1d9a4abcb970f41237e1f6834c85cb146c340418f8a72063a146c0f707f503b61468282817f0f7c46f8968803b14e41a78957028e07cc00e86f110da1fc44468c3106f60e3c430829f104a0f7c05f888500fe1cf40818af50cda196447b8a3f0bb20b9417d40bf83e6)))) (q (q (ReplayFast.packedGroup 6 0xd5c4108bc910450bee0f9852f16462c54485848102450af60f9852f1646106415082bc85870bec06081f3003e14bc00e8b230a7a054c130890b162a01342408b8d09b2021c04a812307be160441982c30e7219ac18281030c920ffc09282290cf228244e2458197921cec41186eb100e20e451544d983e6250403d86770c3231b4335441983e614bc3b881990a950c8e28e8862857b0af460542fb80fe098215ec4850521098600e80c1003e07cc297816996462542091cc6b10b9007e00f8c62809b07cc29d809d1282306200fc01f009a013e626879c809b311400fc01f1631008603d8688803f013c00e80c1004207cc29c801f009a048c3ce88610e7a040c4ae816906ae209449e81b78a4a21da0b4c86107be14e40a38b7b012a021c0f982bd0c3619b460d8539028e2dec04c81f3045209840cd80b9028e06dc0b4888508e22bd441242bd87be1f3a0f3c1470a722d02091c0c10a3629040f98539028e079c04a8b411275013e00e80c1004207cc29c801f009a051c0918b7b10c2021c04a858107be051c29c81f306a20cec46d86bd147e17640df8aeb09962dac356404d828e14e40f9809d06461cbc02640218042013c03cc5250f39013e28b8021804214ec150850301820074027887f10ee21844ae8079104a045601d808280f31bc45b0888508ee12ec20d812700f609ba027c04f004214ec15080c1003a312c03c803b187e020e144847d057101e629d851b09b21e4a027c07f009e008429d82a101820074041803b00f20454091c07f18950456378887708fa0ae4093826e8107008403f853b1896302c43f8861042e1f32030c1410d01008601085250a2e1e72027c41312a1008606081f3003e0074010804f01060a84642803b03e611f409382bb057224fc55c80950186018449a408383e6007404e8941010621dc60c85191099020e0f9803b013a030c15e8115010601ec09142bd83e6027449081e4810711f40f9803b013a030c0df8553126a018415e8083083201c4289404f818207cc00e814f0646013c17d84d987be1e7436587870f1a1e643c587251136111c14a881502061d245ad84d709b219b42ba85b904722d6217dc14f05f6146c43f88250bb22aec63042fb87be053c0f981bf0a3620f440586ef10fe209439e8abb052a28ac04381e504522e8a027cc6710c1008606081f3003e00743bb8021190901364a08270804300ec03c847d024e24fa00fc01f004201340278bcb05f60962642c877187f146c3cb4777803a03040f9814f0646085c03f8c3f0eee302c62587cd904a31842ec4777989621823b6cc6f0f3110ae5b08618832b1db43bb40c1832a25fc0ca80c10a5e07dc00e854b0f2a10ac23c89ea885706543f48795018200740fb842b10b21f3459089eb8a4a219a3e6c81d0eaa157c29781f7169606c42a5843b10d2134414a8a450f9a06fc48c822903c604cc3bf89eb085110ae060852f03ee00742a587710856053a47dc35111f506560ca8785190a323629087f2990b06543c280c103ee00746428b21184932160ca801d018214bc0fb854b0b261e145078479184b14943f54a0f829e2edc3b887e6832b030429781f7141e242c0ca85a508e62f92606c92b0e892f9641a89ad92721e7a41ac5250bbf148443c4195941e177c3a28195018214bc0fb890b0a4a20d20cac0c1141e164c2ef801d032a1d1429781f712162eac23c88f98a4a1d5a2efc01d0182283c0ca85930a5e07dc48585df083a23e43c98aa5177a1e6c1ef8357135a30cc360867515ea040c568c07f0e4926b62c9879b083a14bc0fb890b154a0c140ca879306ae2c843cb843b042e1c940818af50ce618f44d684f691f3007406081f7141e06542ef8b210b2623e42ec822f17ca2e5247cc0c1141e00740ca85df0b26085c47c873b185608543bc48f9803a030410b819503ee2c84297890b08da23e41ef81b10a4a207c39b835715a123e62c9885f036201fc56f87328bbf164c2ef8bbd181a1764619822f0d8622cc03f88f90e49303629781f71216164c3cc8c6f08f21e5c3cd84d1177a1e4c21d81bf081a1a4427889ad894e320a206c4d1118a23dc20689ad12f52f964b486c311662a443e1c52510e9177e29781f71216177c23c8593172a0f7c03f852510e621d439b81b114c2040c3e14b958a4a216a2efc593184a177c2ec822f12d21b0c4598a91150a30322efc2170bbd2b46182810315a1177e2ef882317ca1cb22efc3df06ae177c43e8b950e71177e5b086eb100e20e42ef873a98fb1ce439d8b610e5930962c9885d10be206c0d88a4509a21764604869b116609940818aff842e1cca0cac1f700f6048c0ca4a4795fe1692507c01d018214bc0fb854b0182283c52385a4941f007406081f7141e2c844a84b958206225e508867915e910ae29781f7003a10ac44b4a0f941e30fc29781f70b26152c2af895108f223246378527168e2d844244a45836228a2507c52f03ee152c3b88a45029d1dc629781f706470274191476d8ee21db45b087788183030463147d1979e1e52060cb1901821f4443f85390eba00743ce8b95065201fc39e81030a42222c61285d9045e184430d88f7147e15d44308b8b07b2283a612c79d020630925cac7d112b92b262ff8802925714843af47d18fa22a6244bc539013a0c8c0c782708fa331143e888970a32) (q (ReplayFast.packedGroup 6 0x1cea345c2350d15109e11a852d063a04ec4c9860f0c1a179435e857507b20c441a38293084e10ec05d8b348e7301fc296831d0e72182c03d86648c17103c37245d1846a182c4c940c580fe14b418e87270a4a1ed441b85d9057a200c30d861511ee08242ba80c507b20c441a385d10dba1a5c205884d0f6e02ec590484d883a286c0a78663107311e44b848378aa614b418e807b106e2f7c34b47d182062bf2372c1c5184d03fe3e8882b0fa21d143e8879d107208d407f87d10212145c426885b0dca0f7c1ac89690d861b0435e88b30c26192c47981d11326228419c899d0a7e04dc17781551181213628b82350f260d644b486c30d7a184c4798993133a14fc3cc878b087611641448a8d12a920e63e8801d0f0120ae622879c8b7722fc47b81d304c32b342ba40ff8fa21d14084807f066e1f4400e879d0a2e1e0411a80ff15a220ac3cb40ff846a04ec2248261132626744c4860f117e183408185e50c361af421380ff14de15d400d829707c618cc2dd482b90562674419c79914621e2a415c1031179200e15e8a848fa31f444018108900f01fc0844803803a1f3411a87f98a3621844b486c31166097c081895e8fc31484622888a8fb714843de47d18fa2146c3ae47d1803a0424015807f0f9a08d418e851b0e7a040c12f89e50c3604ec45f88f710fe2b042ba853713f11f3628d87ba8183134406046eb8a4e1e12084c1090dd61e123b8c4450ee11bde2f288a28dd704244a942f585ea074a371c4cb0c53118c473462585e615ca084c1090e8a0424535427b95821b8c56d426393d219e2084cc7f005609ec2e481090dd508b62908790821318941ec83df021221243c88235150a188431e861b117e14b4560899315b61494043884f02662134314859308c6101c40c8851182610c2084c62507be0f6408183b90a4e164c11682350f321e4c37b8bbd04c6186c31181090cea1e2c1b189bc845b08d4116879a8c4b08d431247c98c36097a3bbc4d103620f7c1f1826305f2186c182830b118a17323acc7bd0a421e0213dc27b0e4a149c3984723842a1c8a13dc27b0eb219aa3b8c8f511451d6613d846887ef071c463427b8b9208d463f802b0abe09ec10b85d907ee1b0c2ba8a3f0ae60f644248b471546213c26582351522186c4a888bf02121dc21fbc8b30b262a44428427b98fe1724015801d0eb2149c10b86f707be1e4c2ec87770f9a2a8c11a8973010e0f641a282930f3218a42758bb303621e2c3cb8363060a09ec15586410c7222cc4d783f704c51dde2ec8aa307b21ddc3e487cd917e186c64347c98bb208d43b88a7109961e8e47288028eef28c43cc47718a5a25cc5d4808702660d141a3814f0a1a263a3acc5c9046a085c2ec85750d8622cc541852714e11bde2c9879a8b9300743d7801d0b911b5609d84490849193609d8ba88c030f7c47d44d98a0e1362084c8bf0211136628881d793f6074a084c8af0c5100ae1a7810907220e3c015875510da207422e87d10a7d06be1e28bf4805704241c7839100561d2c3ef87850fe20d3c22e8bcf0a7d00ae084839100562a643ae402b803a0d3c084839106f60e3c0158329035e075c45582350206241c430845d18ad075e3dd87ab133a1aa430381cb0f0106be3938c030e421ccc396823518b62672084c1090c9903fe0d780ff04c5042663a8a6d0056007463f8385069e04240eb82350c01075e0eb884908ff23a454241d782060ee42938b2b07be1e4a084cbb1072e0e1439387330e5a08d455a8739029a254207bc0f70211042e00b801903ad00ae03f864d18fe2ec41cb8385069e00ac3a5875102161d4428f8c3a8217147c23f875e805731fc1cb801d00560e143d28bb101561f7c3f387e50daa1f6c3f080d1069e31043f6810b09b100ae01586eb88d219ae4b0879088d3149c628402b8c022ec41cb8385046a0d3c33587f91056212440c8ab5109e164c53d8851176606c457685f30c1a236c0af88a1006200ac234466b846a085c10f85d918e628fc36188b31006149c3b1465d8b2629ea300c7af0b93149c3c045af9896214a2c0ca0710fe112c41243b1945e10d2085c24104860f7c09d82950896286432e86590b92179433689a90852042c54384d70761136614a8993155a286223fc74d0ea61d6414a8a1911b61af451f8b4e88d307440e9808f0b5d098611a8260857b08d411787a284c3201434f401f835e056200ec01d003e09840f987a1057a14bc161cb2313a90af600f89d084c3007c3b082610fea21c43d082c303ee14bc48582bd08d2222417dc1b100fe2b7c3a042bd803e1e84161852f04c207dc43887f50ec20af43a0810305f611fc476888885f7007c3fa874110e2220c297826103ee242c21d801d10261bdc414814f0ee2219417d888908e6164c43d84198a3a223a0c1c18315c10bee14a8357020606c418282650c3e1884311863b0c7a19d44d487c909ee297457a889f09162b82161c01f13a50af603f8261803e1802060c8c50849007e060801d003e098415e882f0a5e07cc4858b150902283a15ec7e503e614bc591896484c30074060801f105e098420c81f30a5e2c8c4338869057a242c58a8481179221aa15ec84b03e614bc591852310cd098606081f3003e14bc15e826102ce242a15ec0c103e6007c297801d16460b0c15e890b162a01342408b8d05f6) (ReplayFast.packedGroup 6 0xd42e1865284f7254c4b08c7f0abe149c5a3852710960074387810718fe0edc2ec822f0c22186c47b857309960d04110827b12a204ac3a84341909608bc38781070c22186c47b8a6901a2087c1a0876e876f085410b8a0d14a509ee42581070c22186c47b8a69109e25a4424861f0be622fc56a83b704f620621dbc84b020e184430d88f714d2187c2f984eb076d0bd604682f488a311143bb434186821ebc228815301950d064258b690c3623dc4b48849109e187c2f984eb039a0d043a883b795aa0eda228cac90ea10ede425852512d21e3a1a8c5a90e690bee242893085870edc180840082d3132c1a04109842e1c1200ec01d0f42018e00e8063172d03160ff8b2280c700743d0801d10e2018c09880c5072204240ff82c2821304242c9888882131fd417d8760818b007437c402b88de103c01540bf82761dfa031c9d3003b018c3ca8063018a018c3ca80bf00c61fa400e87b3046a008408482f70b2621a44358b25185104260318b50817f018c3ca8c3d00c705a43c28c8d02d202fc010801d08a21f9c1a8839103fe0bdc2c9810900c62eda228c0bf00420dec1a881ff051d0d4663c816982d202fc010801d06a20e440ff82f702a20a84228879f0f0208d423f803b090a018c15d84fd122615de03d868088ff1e4c3c58b1f15a1114605f8351004205a40ff815108a2148443182e100fe1cfa228c169003a1f6a0a8c15116690d460b4882b0fc205a605f8021003a05a41a8839103fe0bdc2c98109051e018c3b64351803a008405f81690aee1e043ce86cd046a11fc392810306a2097c3c9861b0c3e0c7445f88f711e611443c585170f2e0a2440b85cb16e60f145214451863a08d41b6853f08a2115c22387970f361e642ba8283080e0a2c29b83d915161364289457782d202fc00e837b0f021e4c17081690e4a11fe03f80be86a308d44834169817e008400e8169072207fc17b859302120a3c031834500fe0d4411a87d086a3164c17b8c7d17fd0d163db83318f721ec45b087aa80c707fc1c8803b090a269c15d828500c50a3e084852d161a0c444848b2301de0fb416383c5051e27b20b4c0bf02d208d43fc833102d208d405f8021063a01fc28d86f10e7a2a1430d88bf11ee2b0404385250aea075c43b83d90a061b7c144889516162dca198c169017e0ca41bd851b13920b8403f8c0285c308d423f4169803a1f3205fc0bf02d21e42146c975041502fe05f8c5102d302fc4b0415189021692087c7e1105502fe2e480bf0fca008463f81ff021e164c4288bc3109e042426887e5046a05443988a850c3622fc47b8ac10aee25ec04383d9068a21220a8c7e5042e087c2ec8a0d1451043e1c28849046a043c23f8730821f085c10f85d90ede28fc36188b311222d12084c1990d8902fe05f86ea80c70c6c025806302a220ea05fcc7f004207fc05f835106c6149c19840bf8b9208d40108c7f03fe02fc293810f0b262f0c08487930f360a343cc410f8a4e05a205fc5c9046a008463f81ff0cba2f0c37682a10a4e1c940ff85930c521e4c01d8485134e02fc15d808705c20c6c08780c28ddb008463f81090cbb0e141cb8bb10a4e18a639287930f1629c410b8c330d821afc325863d14320a543cc865d0b261e5c3cd8427889a129c18286ec86631e4c586878a851b25ec48a860082d303441c2839717621d9c61a8798821307fc296816881ff0f8c146402b828610d2010c0210f2a008401580c58a4221ba015c02b00421fa43aa801d0f6617444348593177614ac11a88c31232149409984cb0c52219a015cb51004303143c280c5191a03143c28331084e03fc062801d0f4a04243b2823b0f8200ac295860b0041201e0e385128057031400e87a50056042407f84270fce1d2c3f682a1027614942af87eb13761fb42758445176e030414484790bde280415c47658fce25a439cca110d851b966128784866303143c28109063e031421380ff0e9600743d2802b065e0cc439c86e518491ce63f3855f0fda0a8409d85250fd626ec275844501822edc348847915ca2c7460f41bb87be0d5c0dd46e588c6255425b8b2c884f042407f80c5003a1e9418e852d0f0a1b9411d87c100f6109c34446e5818a0074015810901fe1e14296831d0f4a075c61444278dca102c61240ff818a1e1463c80c5803a1ce407f81090056007406288070f0208d441b84270c3623dc3b24427846a109a41bc01d0f0208d418e852d084e201630d81d7917e23dc2ba83d903ad1d964b487928dc714ac52340c5818a00743ed8235003a031440387db01fe042401587650c361b8c401c31d0a5a1a2a3b2ca850e77148439f40c5803a031439cc747021203fc01587390ea61d1c11a807f08fe1c8239cc235063a14b403f8721150a1ba6345861a818b0314084801d0dd21e4c3c0823500fe23a421346e9818a03fc0848739046a1ba42ec807f0dc6186c5428a910b261cea374c23500fe1b8c30d8c308dc7149411a88bf11ee2b6c4c989690ae604cc42e885b0dd21b8a39cc0c50212007439c82bd00fe1c9c08185ff188e1d9239ccc07150a12c630d88f714690316084802b00fe03fc296831d003a03143c08235084e186c45f88f7100a1e6403d86810c1617642588972884f2a1439240c5821200ac03f80ff0a5a0c7400e80c5046a109c345861b150a1ce42c985d91522))) (q (q (ReplayFast.packedGroup 6 0x18a41e5838b00f61bfc34c88250eba08a411785d906d22184376887f0b020a542cc88850362134405e867d0d0a19fc17e88b30d7a258c53080f3153d1bfe02d86fd836e1e72347c77f10fd18a602d804e8b87046408d898d03d5136e02d871b0212049c6344369837e0c7459c89ed0a7627dc0a742d7880e118420d865704dd042663f805b8ada096c02d810909b618a416b82f7003a167c2ca83690f320ee6290888086d311ec49883690ba211ec49885210f7a08d459285c286d31e043cd8235164a0cae30d892513050b5e31484db04b615b402d832b00c60da416b83b90b2a24aa1dcc25b065615b4031859f04b60cac2b680630b2a0cac1dc85d18a42221a1dcc32b0362148434787bc85af0cac2b6825b00c607dc29082d686d3016c26d8629065615b412d80630b2a016c26d8629065615b412d81090dfe1d7c1b485d10f790da637a841d0ada096c031852f03ee0da42cf890b029e209c443843b167213440d8886314520a542ec81bf07721df437e83c3079226ac3898a9687731e8c11483b903c51c4e36d832115a51bfe02d84db0c52148419546fd80f606fc2f68417025209ca20bc335082e144a2f6c50b0ab2156c1f2cbe906690cae12d856d003a0f943cc832b0b3e07dc5de8781046a101c231852b1306186c45f88f70ae6132c218813303a10f962b6825b003a17b42b6825b003a1d141f286fb8b3e1e6a1f2c41d0ada096c00e87870d9613440d886c9088a1e0429781f706d2053c3c58b390f260a543b383e508451286114822f03c606fc3c143e589a2231433f86910d7a13c427a8a61094212a418483e48c531bf402d86290ada096c03186fb0b2a21e237ec05b0a4a18a237dc05b0a4218a2347c5ff130518a612d856d0f2e007428e85ed8b2a1e7a26dc25b0ada016c26d8063002214842ca88548bb7200452744db8bb61e42084c3950039016e008870f02121bf426d868f0e3a17b438182350c522014388805b0e2e14ac2c9812b0e321bfc2ca81ab11221c4c461861b07be04cc47b8c8b11e1016e402871100221c3c2f68703046a165438986fb12f6016c361480580221c3c2f68703046a0c7429685930e3204ac37f8715900a2242314c6290e0117b62b682fb126220bc0fa85950e16120438b8713051e17b438c44db82121bf4380868f0e3a149438a84db0df7164c38c44db80221c3c37d870307121c4c1c68379053e136c38b852b02562b3c57986fe8df70e341bc829f07121c4c29781f50b26261c38c84db0e2e051c21b80750d390426380868f0e3a164c38c85950e26202408186fb0bfe2a4408448098b2623b438c480194221a123fcc0a1042602023f1c7e300ed1a3e29087008c53149438a45ed96c21c4226dc379071a1c445b0870a891b14bc3144187834a111426884ab09e223fc348822914c5057e45f861511ee2ea41038573030e12340af84db0bda1a3a3f4c0d1010918263ce8c230eb9180630486008fb722fc45847d1801629e23e6c9890e79057e0af8ba881c722fc07181d28e47085c39142ed8a4e176a016c2ed00591e3e29c878e892f0dbc24b47c586ba20523d7c5391001095e29a82568f1f07b460e428f86f20a3a3bfc53918351dde29c8bf28d6314ac3584767888a2c1a3b2c53b1605095e0f9825682f314e40bc47058a0e2fea177c01b05dd1be623c8ae48ddb07045df46b788c227fa06bc53b01ad00ae295802a8b03054c2c041af879606ba32ec5350d6d195e29c8bd48cab0a8c5e2465389762c5a02dc12b1166016a324c1cb0f3918a629c887e861b11640ae42b3808e193c26882b309e213d416d830c8c4b004462e460181f602c22f1c96b0e49176e008879c8b9314ec4cc45c38c362244095877c8b5708d43c044fd83fe1c0223fc39305f511de0d585a888d3286c47a8a4e802311a42ca801088a311443cd40a7814e1762228c6c90f310ee609988fd0851057e103813f822e04fa016c44503621dfc0af8139005a00cc4e343b78bb602c21b4c393124d0d9e29d8649170d07660ec8782868306ac3e2432b872a2c8216bc3950b2a2c8444042c38526268a159c29501790aa6036820a84c714e44e14169917e23dc5d48ae70ae503fe04485ac81f319d453b40118ada096c194827b0022314200bc0170b55035e19280a1068d0356019845d02bd024e25d847709fd00d60d28a4c80230aa413d879501261d1463f8011045208d411787810bb214bc0fa81bf042a164c0f287630f36021c0d589b1133e2cca008c745020e035439280110f36098c01a40118772041c1b384eb04be187430f86230bc6195c2eb867501ae004419540d58e8a041c068821714e217642c9879b03562da40658a290c361e043cc88f70ae605a461940358772041c1b38a7f0c0203fc20082c3137a1e4c185878b0702121401a85d314b6195201ac7870d9623dc3124011802200d2049c2a904f61e5408383670f1a1b2c0a98c7f0b262ef43cd826506d2186c30e861f0c461e2c47b85e30bae19d416b82170e4a0ee407c860113620acc06a80ff046a2924034809285af1e2c3cd85d9186608bc50d852d070215cc5da8575154a132c14e86b907b22022159c27b0f2a041c1b38951054a1e6c0a987950f1a1b2c59583df08a21e4c3cc899510650aa613d801d0e01016e159825c806b0d9c1958401016e016c16b82a9061e) (ReplayFast.packedGroup 6 0x11ec49887bd046a0acc18e852d04f2053c20388070bb2098430d8a5708a21cfa159c07317ca01dc0088855017a0a7c4318161056622020b0c3890a5605845e142b3802221541c4847b12621ef4046882706be08d414a87a903a501de039801110aa0e245f280bd0156096c3af80770f7a167c44386c911020804590407780e6004442a8389104e2f9405e852f0b3e221c11b85d9037e01dc159814f080e100a159c31d07d60acc1e48a9713561b6a159c5ed065501de413829f00ee218a11bc1b1045e2c2203bc52f002221541c4859f110e0fcc2b68077144e220423184070bfe2c8203bc35f110e116c0d886f3108215b41148239046e178c44084d109aa2b542f785f3118a1a54159407397ca02f441d807709f201cc2ec865b0b7616aa32dc22f00e615b412d81f502a21ffc467861b0a4221c2039c0730cb616ee1bc831d0a5a008c3ff85210f0208d446785bb0c35196e03985ab8cfa1ffc29087810f2603e611a82f480e711ec2b6825b0a5e07d449885a502a219541a78b8100e603e4290884e81f3041c07c81bf045208e411b81e5010e14843c986cb0f0e1e2c3cc83df052a196c19f86610cb2236c2df866d0d7a02d416c8ab1005e2cc2039c0ab08f614bc0fa8987037e1e542d58509081201cc1148809106501ce0df81e503c601cc105812b037916ae35583210a2615642ad8be917de12f625e841a89f301dc41d8be5017a02ac2b6825b0b5613e42ec86cf0dc60a7c38b46cf8a5e20dc18e80230d9e148437fc78b06de1e52367c31d0a4208bc3a2878b0f2a00cc37f43a38a5e0c7401189090622287405083a3075227b41378ab917bd13e6055856d04b613e436786e396521b8c0a746cf89f20a7c0a685210cfa02ac3678af9109e2282367c67d01f208d411c82370e8e1eac3d386cf0f621ecc3db8033020e226a27cc56d04b614bc0df84f9063a205423184070a2616942ac855b17d22fb44aa48158a5e0c7401181bf029e24241888a1d00d60e8c2ad89ed0a26102c13744f98ada096c14f84df102a14843a244df837e14bc2318407085e169427c84df12aa2fa42ad88d6902b148440a467d8cfa22ac40e48158f2a041c45588150f2625a43c586c30b7e2cf2455c67d06b6206a40ac23704721e5408380f90f260f7c40a87870f161e64019889a8b5701dc41d8be50b5602f238bc717029a08bc45088cf1732186c1ef88bf0f62264c42e487191ee30ca41bc22f0a4221c22d5c52106f20a7c41b814d069e02ac2d588ab15f122be2ad8512915720dc2d58379114219fc1bc87929143207442c87b3155e21a244fc55b17d1226e1ef82950896196c3d1874905fe0c1c59848378a4214bc1bc829f106e118c203842f09960de43ca878b0e8a1e4c5588bcd0d8520de1bc883710e31e54427c67f0f2520de1a7837901f21e5408386cb0f0e1e2c3a287930f3200cc22583df052a1d2432d87a309ae0bfc41b40778a4201da403c29f0806071c0e282708d2f14ac0158a330d2e156440347e384b6089a13cc38904f117fe21a81db0bc5100e18e85130ab217b42018a228bc7101c231852f0fc50cae18e83eb0db62fc20aec5ff155501de41d838917ca02f403b847b126205742ec82bd0f02178c29584070b3e1e6c0b4832a8bc70e240a785e30c1a1af42cf8bb48bc725cc45880870f2614b4484415d871211ec4988781046a1fe42f187990a56101c2cf879b02ba186c47b857309962d7c34088078642201a0aec23502b9178e1c4847b12621e040c386fa88a3049c3bf4187846a286c36188b302bb260c12f81ab01f6178a03bc0770bb208bc05e80ab0b3e2ef412e861f0be62ee203bc83b17ca02f403b83890156096c3a287810402167c590845080ef20ec5f280bd071214bc2cf81bf0ada1b343a2879b177a05743fc818708c6101c289831d053e2cec03b41878f32061c1148a268ff315642ad85ed0792247a0c3c78b08b600cc0df852f029e1e640c3876304261c9407d8aab0c36187c47b85d70be6298452883d906be12861888792830f134422d84ab120a13c41ec8691062223144eb879282bb1e2c1c4852f0b3e1e6c22d8033037e02ac5908799144e061c11484a10ec6079409980870ff205743c985ef06be2e22426c27b09b520ee4b085c2906309dc4f640f994de20c4360810701f120de1838b1a802b006c00a82ae90671cd440bc07d0d55205653e8a3718a5202607d8afc900b01f4006426191ee22fc13089729003069445c46ff820e1bfa32dc9f30766196a3d1c3ff15ae0aba3bfc3cd0ecf0cd403e826e8e2f1d543a988e30e8d1c4e3c9878111c61e52371c2010dc51bfe5cc8acd16211bb6467861f0bae03a233fc3df173119f61b7835f10b118a606880808b8718943c844db80221e421b4c3c3182102f602d879d036e136c05e825b00b61d743dd879d0ada1c6c031862906d216062cc888486d308d45ed4109824e21da05ec0bd00b61c6c084807b182a1bfa05ec05b0e3604243ce856d04b6018c31483cb071601ec3ae80bd16f21a6437f8895081601fc09485050a161dec56482290b86088205ec6290212016c12d871b0dfe02f41b4807b0b021a621b4c05b0e3604243ce856d04b6018c1e5838b00f61a64205875d06d2166414f88850362289c48c887f091a2a722c0c07f15c502f602d871b02121e742b6825b00c6)) (q (ReplayFast.packedGroup 6 0x3fe33e829f1702164c0958195019603e433f886a81f3224430d862311ee19d407c810707be25ec57a882081f32c9443440cb84b6206c42c885f10ba2d0c08383050886134417c4075806a054c03b8073017a0c1c07c85d900ea032c275867d0246054408b80d113d6041c467861b0c3e22fc30a88f71892175c4c88209146a297c2ba8029073e27940af8973027a03fa0a8c7930f2a2a9c3c040cb8cfa054c24b8151022e03444f58107119e032c2584075853e02ac29781f5130e164c24b8075119e186c47b8a69147e15cc42e84cb028e10da03ac1f5053e207442c886708d221a40a3843700ea1aaa0a8c67d0f161e540838c33122a054207cc59301f1045e2258451011a0bd4300873481f319f407c81170246077c42f823790d60bd43dc412382461eaa0efc11703be175408383df15ea19b447b87db1469077e3c9880915fd045e10b80ae81f319f45c68117068a048c07c885f05ea21aa091c67d10360bd440e40f98cfa03e404682f510d2074c55e8a4e822f07340fa81170246085c2394123837e14bc5c68123103620744108a85081a186a091cb8d0246077c404876c83bf1e542ed8868822f19f4411885f10d621f41ef829516b62cda044c44d060a0dbc4dc861b0c3e243445f861511ee18ec1ee8ba912e6081c2b982ab0112045c267826a806b01dc03980bd015615b412d80350a5a100c11b874d00221d441bc831d0b2a164c3aa875b020e0dbc182835106560e8c2ec814f0c22243423184071642186c1ec88f7068e15cc0ef85e0846f100c01a807700e602f4055856d04b611541bc831d0b2a0d4419585d9119214b42c98023006608dc435810706de1844588861b010e142e47b8a950dbd0d461bc835089bf2c840a7445589be01ca201c45500e6164c05e8307016e22d42b785d4806b01dc03980bd006a100c2ec850b0ea616542ff450b8b2a164c24b8237103620746168a90892f217c2f1886a87cb142c2a7855107c9100e201874d0ea60d7c2ca8755020e0bd43a3852f0b261d4c3aa83df0e9a0a7c2b6875b17562bd42318407085e16ac3364403892e1e2c10b84028b5723dc64544978b2a19f40198217147216aa1a2c3450f6500d603b8073017a00d42ec8497116917fe3aa85e3965e28fa2eac9eb0f2917062b6827b0f21125e2c984968b77149439b45ab8dce097a24bc5950cfa02dc24b87530eaa13e618283df1219125e228803303622a4430d861f11ee17cc51f89e310cd11563ab85250e89114642d80f98a4a1e4a01ac217006a100c3c540358b2a085c51c80f911f2085c019825f0c3e20242f98737006a1c8a201c8090e5905463c98b670f2903e60a88c82816f1f0c3cd407780e602f4055856d045208bc11a85d901f202dc03b852d09be0c741958b29029e101c13cc60b184e071c138407784b6115413c80770b2a1ecc2c9829f08f615b41a284070d2d01de22a847b0a5e07d40df8217126207942ca8a39069e021c03b42798ada114205bc0bd00e608bc2ec80f9015615b412d80b704f20de4195835184022c840a78b2886570c741bc852d0aa606fc6138407029e20541e5832a816f02f4039822f0bb208d405b87470f561ec418387b307be125c2c987b8860f165403940b7845208d407c8307042e16542c98a390cfa0a7c114856d0bc62eac1a8882310be21f4435803307be0a5405b8b5b0ba50d462b68bab0362100c2b781b106a10c1e3c085950f2a164c14f856d0bc61db213cc0110ea21e4410b82150e6209e43b740f9846a15b407c830709be165414781f50895137e2b6825b08a2170a183c0f9046a08a422a88b7042e0c1a26ac5250f690c1e114823501f211542af85950b26135442f8b4b0f7214bc0fa81bf015e0c1c43e44d58b2a164c2398a390cfa11dc26a87b10f660f7c44b44d58b2616540578215032b06543b944738e661c9c39a80af18f911563c081f5037e164c131876d0b2a1e52228c59504f503e607c8c830a4a08543ba444b8f6a14943c040f981f21d343c581a5042e100e2d4872c81f3085c07c85250eae1cdc13cc1a50b5105463a2879708aa00cc40040f98e8a1e5c22a80331002085c07d872480e701cc02740e994ae1cf203bc5d5016101ce05e8be500e61bd403b886f020e03a407c85d9045e09e40a887bd002221541bc831d04c21f220a8c56d04b607d40a882b38022215207cc86f020e03e429682b30f7a004411a885506f20fae18e86e904bd0ace296847b12621f1c15940f9904e21bc1b7886307d603e43de43eb90de218c1ef829f104e14bc0fa8b81037e22045cc8307852a0f7c1b78107045207940438901067d03a6039807717ca02f43af80e9060e176411788270dda21ba183c0ab0ada096c183801110aa0de437143078a5a15b412d81bf0566118c203801110aa0c7428985a50ab2156c3298c00856715b4008885506f22052074c0bd00e601dc4378be501d2176413cc7d7045e2cba074c56d002221544378863053e209c019836f020e03a4440852b08c6101c21a813304f21ef411a808d15e109e612d84de81d3218c1ef882700660dbc08386f3101e210414a844b16c22abc3d18749110e1ef417e82ff060e132c26b84730a5e06fc13c85c10ba603a213cc10704522c6c1cd89f30ca6198427f85bf0bee066c528407780e61bd45f280bd0156004442a838900ee) (ReplayFast.packedGroup 6 0xc74594829d0baa041c034806d0bb2184430d85250d161ed2036c2170102001c0e3806d00d6144c1a3841105a612641f680f1041501a63c087990f3608d45928b36806b00a40138381007a00b405e80ab04b600442e080d7006a08045948b350ad20ac44f64035805200f4013852d04b600b41c080110b82164c03b80bd0ada00d42ec822f016e233c30d88f714d202242ba83d911a60a740344089854a1e64552870c806b0c7405e81070052085410b81bf184e0b3421e8089006a1d0c39084770eb502263cb8c830f321e6c5b48ac309a20d0203bc029007a004401680cb01ae212a013c03d005a00a405e802700ee1c4c06b89eb172a238c26a40278052009c01682fb071a01da013c03d0052022401380d78ace15a437c4027807a02f406580270b26035c3a9875b022e176410a82170e8611dc39040d7817a041c01a85d9022e114201ac215042e00d45cd8778804f00a404480cb017a041c194803d054a1d143c987970f1a1e1c08b835b07be176410b8c830e4a0694132861d0c3e1884311867b0bae18f433a8027113a0b642c9879b089e129c24f82810829032e01685d480eb06ac3ad403d805a00a405e803d090a01d443782b3071a24c43de823511c6233c43188030c3501d6014803d04b6022403a8939125e0374095822680eb00a401e848501120e3449880bd005a1484389403d80ea00b401480bd0156096c5f280cb10de221c159803d14ca24bc06e879f04020894113873f037e12fc41c817b0a120204404806d129100f60148289071a11e405e80ab10c6045c47185d90f7a14bc0df803d0542101c4aa89cd0ca626ac46b40cb80522f9401680bd015615b412d8089071a032c532892f0b4a03741008225044e06fc25f883902f61424040806d01ae2c9c10540cb8a4200a40448be500ea02f4055825b05120e3423c879b007a0a8435b840712aa089c4e684b3078e247c18f8ba4807b0a2464082b9062a00f2044c02d00ef15b412d884c80eb00b42b6825b09d61692039c25b044900b62ca802c80d314944394035836216a42dd402d84b600b403a807700d200d42cf888680d304ac111403580ee096c0148073005a01d437a8035110211fc3de8235017a01a439f80fb144a097a034c3cd178e2e9403e8272805b00b42cf85d1005201d4039802d04b601dc3af80cb079a1be403483cd174a141428886f504261df456482290111032e0d880bd0b521cfa044c393079a17b406c807d0416046c53c40778a4200b203ac835005901ce4b0802d8b2a1bec26d89ad0d9a00a405e825b09d600b423f8781046a00d43cc8bb5030e1b0c112861314ce203201ac39302560584093822704e20c843bf402d8052136c4d6847907e6096c3a2802d079a00d437c806982fe088a016c4eb177a1d14014879f0d9602f412d8725044e2aac30d88f700d21e645da8239005901a6144817f12a900b6310863d0c3e17cc268844509e213d4254802c806b0e4c3fc83cd174a1be406c807d0a1a1444340811b0232082c11486b1144e1e62014c0bd006a1e7441286ef101601cc12d80770bb208bc03a886d020e0dbc467861b0c3e185447b85d70412081c52f857500520f7403480890ef6087c404873c811305d40b6822101a216b2034c069016101d603b85d9045e022407c831d00e602f401a86f101560dd403a877b043e1cf40408a5700d6142c30d4075806a01cc03a80f9079602241ba83e50b32221403b85d9045e0c743ce86f1035622445648a290c361d7443f82610eee1eea03bc073017a00d43ce82170e7a202401a807700ea032c03982150aa6022407c831d0ada08a411a87bb0a7606fc3bb8c270db6053c2058b85037e14ec0f5834d037a0a32065c035017a01cc10b873d01f608543044089806a02f443080890bb2045c065886c822f08bc2f140cb806a1e7404485d900e602f4065877b043e1cf407fc22f1011032e01a80730b02032c04485d9006a08bc03a829f10c202f444881ab1452186c43f87db17021eea07cc03518fd032e04485d9006a1e741178ac90eb9022601a807710da02f40838075104a218414f8073042a085c3ce873d05c21eec3048b8110fe0d7c14a81cb07be2d6c2fe4077806a1e7405e8073042e1cf410a877b08ee160203ac6fd006b01cc2af80bd015615b403b803508aa01d42968379063a008c2ca828f03ea2ca40a78199011204ac06588cf0c3623dc2b9857509960f645af86df00d609c2065c52d16961ecc38a8772811302f40558073006a115403a859506f215b414781f51652053c2c98199052614b418e802300ee032c2ec808913d6233c30d88f70d1615cc07c84cb07a62d7c3b34089863a1e5c3c686cb0f161e6c37f87950f0211341828261011218dc39282ab07a620c2065c2171472032c1f580f990121c9a065c21714720c7430585530f161e6c37f87950f020c1418e802304be243430d83d9117e1b7c26c82cb0a2501d622a803500ee01cc05e8075060e032c2ec85930cfa0a7c24b80f9024603fc27c87b3116222fc30d889116a503fe42c87b101fe041c4f2852b02662b3a07cc67d053e2e0407f80f90256065207fc85910ba233c46a8a688197164c07f867d019608dc23d829f0ada045c295840710221a5a08bc0cb0cfa0d1407c82f516a5032e14f825b10be1ec409580cb168614ac56781331185))))) (q (q (q (ReplayFast.packedGroup 6 0x98616a800b001209bc13983348273134c09c8428816b08ec130402f805e041405a427b804209ea15bc6eb00421f9213dc27b0fe90ace24089308563156444f42a98a2a00a2147c895024e2f8a146c3df067d03a629a80e884d7146c3804227899a108a062c10304c901f601480b710ad01c61c2852d018900863c28c7905621fac038807d00f601fc3448129044e16542c18021128901f603e82b10fd601c43a587850e0e072c3028603134216f413587df05521ca42ee87dd051a1fca135c78505621fac06b8c8c80fb1e1429089ba80e31e140388127184901c6344807d00e21fcc113812b0a3a1faa038c07102561b92038cc4f0fe21a2403e8071025e08842c987ef0ad22e943c281cb0c0a19d44d0860700fa1ca403d870700e201ac3ef89450fba160c135828f0fce0cac3d242b18a4a1e12154c07f00fa1c1c344897702522a22147c2a50dae03f41b78b9d15ea1f9c1ec83790dbd0a362908784850b0de44f6409186760ce404882ee84d70d6c1ef866106760f7c33c835b0fbe2bd407e872916c21fb41f986c3010e02343d2826b045215d2135c56d15ee1e1413d807d0d11094e014877b0b2e1da2112c22b132501d60d2807483eb04644ef41bd89ea13dc24582c08333044c60b801c804708942c1802282f702340a8415f865a2aa2011c023181904960e182ce80e70c7c05e402380e6008c0958834814319d40de4073844a057c2b68131004602ac03981f50b1a2c542c580a1130e1e7c3ca878b0f362dc43928b57094a250a050c1f50ada04c41bc8b3503320c44484857f01422dba039c22502be008c0bd807304520894055878104a61e4c0928bac84a7094c2b6813106f20c742bf80a5814a0d1a0bdc22502be008c0bd80738bb201cc2c6826a85030efc4de426b8f021e543c9822b024b041c4f340738ada04c4039831d06f202ac577807d024a09c20bdc0230156084c040855702f609460e382a8846f070c50b415184560542112c75d00461e74292812b10ed088e2e8879a83bf2cfc0db419597d212f2011c1950b06008a0e9c5d31739008e0ca80230ef61cf40e981ab0b521e720e9c585110906f61b78846832b1f8c011c1bd0b06074c3be80ab016e008c0de8743032a07d43b7853508f62cd44c3807d0c89074e60681bd0046074c0ef858b095e221c253887883bf07d429a81270b1616340af8b1501a2205c40284ab16d2128c2568841101e209c311867503bd074e01181bd02be08940fa858b0a6a2c5411b82510ba2074c14f822308de13920e9cb690c4218f40d58379105e074a128c78b0f361e5c5b48ac3084d08de0de858d12fd08960fa858b0b1a14d458a80ab08f6195459a8b81130e205c111c2230ba206ac5b486210c7a074e290882703a62202111c78b0f361e6418281ab16d2110c56241bd8ef606f402741df820e02dc1b78af5137a0e742d886670781074e182844309ed008e011858300461dec0dec58710da1e742c288850356292a011c7590046061c3be4023837a013c011875f0f3e02dc42a8ae9024e01f435140238046077c49c810704be1874465861b117e15b4098852103a2074c45887450266021c3c98379063a162c1a4892d0af61e6c47884ab029e15841d7892e83bf02dc116402382be24e411585d90aae08a42b681310046077c046835b0a42088c2c5879b16d212ac0d5861b0c42158432c863d0449088e0468222844b0cec1ec83f509e5088e1ad8107076d077e2908792804715b409880ab06f20c74011858b03be0ebc290879b04072da45ae861c83bf24bc299831d0ece2bbc4f7814e837b05fc02741958a3a1dd20bfc56d02fe26fa0c3c5210ec505fe2c687fe82db14843cc416188f62ba20afc0b70cd505463e5825e827b147c41341238a361e6a08bc8c5114503fe33184c1096a21d207cc039056d03a612881e281bb06c422c88bb04b902de05b8625134902de29380b681b306ac47540bd85aa02f2065c5850f3502f600487d0816f0ca4044cc7f00f3147c03bc5830f3d01a60d28c82808f0234481403d8e02146c01440358f320a743c94029817a004401e855f006a0ca402387bb046a1e7401488090b9d00a600880470f7600f401a807910ee00a4034877b046a02f4497821510c2176445888bf0c36087c0744069806a00a4008807910ee011c3dd8235017a00f403483c510860f2c1e98b3f0812190c51c89710eba097c23a84650c3e221443f806d8be602fa034c0350052004403c88770512011c3dd8235007a24bc430807710da0e1c0348895063e1e7459f8ac900d901de00880470f7608d446c80bc808f004401e80470ef61e7405e821f042a1cf407f85d8808f05d4008825b017a02ac014803d006a01dc05b886d020e011c49788430ad6190c304404780221e7405e825b015600a401e803500ee02dc4368107107a1bbc1528861022e176410b873d08ee16a40e58809035206743028239008e19d404440b785120f2c1be838700d22254288850506420c7c59f8b7304061a6408c8a3c80f3004403c40898c9e0d6c1ef83ff05b20c3a03bc0110df901b65b9875c807b004401e879c80d30e1c286840906d2225201ec0110fc100d600882ed10a500b61c68b92804f0cd41428be6802300a405e80ab0ada096c016803d004e14b41c08035090a24c400885930aca159c2b485c10df2) (q (ReplayFast.packedGroup 6 0xfae20883eb0a950da61f2839312e106be14e81ae814302843c641f98b1e0da20cac2c7032905560fc815489070e3c2414139888a04e2017c36f005d13960ff8574800707bc001419980960662015c59b00550d362af834c87e70fcc2d2439987e60e621ebc3f307ad0f561f983d4895f0fcc2d3431987e60c6218dc3f306350c5e1f9831687db0fcc1f643ef87e60fba202c40509c9044e08984e487870f0c272437586ea1392189c31309c90f261e484e487170e2c27243cb879613921cac39509c9122e2cc84e48873161c27244318b4613921cec59109c90e261c484e4870f167427242df870e1392015c5850b3200aa13dc4b712e106f6261843882f7105414e83b880c7165403140a18a42028206cc5d315b9028628d883d1082028406bc59509c9028628d883d10820fcc031407d829e2ca2031c5970b0600ae290851b04f600a444780d900c601f4272871f00560c742b280a113aa00a403e8565072605b4037865e805700a438f81070a4a21ec2b1839300522194446813100fa1c7c01582fb0642035c2894151876e1194248846281af00a40e381c30bb205ec3df402b81ae109c14f802b09160532050c029111a164c4448131020e12bc20785d90f7e05ec115815110ca097c04383790862187c31188290bae028206cc51b04f600a44468ba10a3609ec014888d00fa036441484eb0b4a035c4ea40d989ca09ec031851b00521c7c083888d0a42223c2c9888901b200a4446888f0b26222422184e5060a1c7c1b781071026211455b857b0656099431086230c7a19d427b8af505be0e7429281bc8af700a40d887610a4a2e0a0b4c23b02d10b0e29d806b00de07ac161834887030a4c1dc415582aa0e022bac47b0a5e242a2b7c0950cb915660e18bd289cb13943ca418b831628b22a8c4030076121a26fc397124d0dfe0fb838509be0dfa241c03b024e01ec24144e58a4213922a7c3930a2514e622284ab034e134447f44e589ca1e5229bc153004514c622e89968a570ddc218450b863a0a7420a8aee89f711d41e9897085070a24141446d87ea051c24b832108d913e625b8642881f103c1fa81c10a250a3e1c7828e82ab055401b824689cb13945a844f3834e0562274c1f304c5139629e89bf005213ea271c08d12e5138608b85ee89b7054c29e81fb03fe1fbc38c802900462222176c47b05d905b618e84150a25000e001816c8333000c0cc428f80060a3a05ac00301690496001812489b3000c3b342d780060b5a0bcc00302f113560018c16890f000c24340538006014a1f3c00307cd133e0018ab88983000c569444b8006112a066c003019912f600186d084df000c1374275800609d2167c003059d120e001893e85a3000c1684273800609ca162c0030589091e001824687a7000c2e54055800601521bfc1f7070a1d921b4c5a10a8a11920d7c3770685007600182fb0d3a096c16282cf05a215b400e81af06d10bee00182c5059e0b4417d82e50fed0bee05b86c705f61a8c055853d0052197c1bf83d3010106be1f9838b035e09821bfc003058a0b3c168868105ca1a641bf8689016e008c3638261071a0d3c1c486190d5600cc08389da86ff02ac46e43158a7626d404e837f11bd03e6241831501f10bee290868082ab0bec0aa427984f205520b4c16902a90b5e16b815484c7098c0aa44b397860552258cb8102a912be3058154805700ac0aa41e783ce05521d8c3b102a905360a6815481db03b40aa418f831e05520bcc17902a9127e5f0815489331c140aa41b5836a055224bc77702a9122e32b8154890f1e3c0aa447f8f5e055220ec6ad02a90bde17b815482431074090447793de0552239c6b702a910f620e843c88e310745da446f959e0552236cb4102a902be057815488d7107436c446990220552233c6b902a91196519815488c725540aa446195ee0552141c28302a911565908154889726140aa443993fa055221bcaa102a910d650f8154886710745034431929a05520a5c14b02a9050e0a18154829305240aa429d853a0552217c4e302a9103e2078154828f051c0aa442788c60552211c53102a9105629b8154882314ac0aa440d88ce0552203c46f02a9100e238815487eb14e40aa43eb88da05521f2c46502a90f3621c8154878f10cc0aa43c1886205521dcc43502a90ede2178154874713840aa439f883a13a21c9c40702a90a8620e82a087071074243414f883a053a1c0c8a502a90d462308154868b08ac4a7834485830f7c35e8570800b023463b400386a20e0c2cb800500061a241c082c1000a000c32f83830b061bc21c1c6f50a421b321c0c2c100510df603f866486d31894363435185821bc21a6c52110550d1e38c875b10be2f043dc416d807602740b68933182d0d161158a8e86830d6463b432d8e121fea195ca5913790a060818280822b0e3c08a4325836203120b6c38314090556644887f02aa1fb4014888302da160c44041559912055443f417d83622cca0aac7990b2e0ee209fc17d025d037e23a897080bb08ac45986130c2e20fc12f81d1040e037c0c0805d02aa17a409f43078d3e14fa17dc46b0e0a098a04bc325012e0d2217cc5a104450bd628e879e85df24e443c42238b2e088a176c51d10e90b864a78a8e85ab146c49d42cd92761e720efc1df0f390b2e0d5853f0d4213da160c51b0d99) (ReplayFast.packedGroup 6 0x2e404a80c7069a222c442888d070e030c3ce852510ee021442981ed0ace059406c85030a7625c44308b61104903665aa8c14810b31ec194821d0109031e3ae80950172001c1a6888b018e039c5bc81ed03c2021c38d81e307ce21841c3821d03720d6c39e87cf01b1039e06381ed009207845fc853b1475031e445879d0056030e3ce88850e7208a41258a1b1119027e04f8698812b001c04a871a8173001c38d80b9012b02543f840b98eba030c05c8824818707b40a3840316ee014e0f68249048e014c4fa40b98eba0a9437e81ed0b1a305204ec3f5130e0a7c258812e812b00a4011888c800f1d7404e80950eba000c05c8007180a088205cc75d00061fc460a81b7001902765bc80030fe200a444681f30ade2dfc07440958eba025405c8698812b001c5ba4061853e0f32006c061001a0b540148baf0f39022616a802880c30184093868100f6170a030c00d03e61e8423f806102821a040e1809504ae059c089406183e61e8429a855918bd0036006809518be0b34030804d03e614f4297839109ca2c5401482b30f2e1e2c3d0879b06ae0c142c1879f094a1abc5684061801a0254340812712b10036030800d0a5e31fa006c00d03e624dc5b281e480c300340f989370aed01565b88724806f0324063859c801b00dc00680890f2100de04e800d80f60184026833703e602ac0a9800d049a09543c1809d0f4228fc19483df005201ec340818f05421f1428b8018801b07cc00686810ab214d403d809c801b08a402681f31282063c29785350f3a02743d083df001a093c02a80370332030c1c7878b0f8a25a2006c04d0f420f7c00681f30f06096451f80e70f8a22a401d8928809b0424026837b070a31fa04ec7910c4a1e82026c1f3021214ec04e8941009a26d404b8272809b04240f981150b92051c0a7804d18fe1214362411592420422089c0370226030a084c4510f26146c43084e5186d012e1f88404801b00346258002801b000c03d82e50006049c16a4003801a0424001804b103213942cb881f0a3a209a025c109000600342cb813c800714bc02581f30076000c2428b1509be0e5c1508290821305dc05cc07b18fd00360f9800d009a0274499815509aa030c1c2895c801b04d404a8177026a02e404a82a500960e542c785a10212049c00681150ced042605c85a10096163c1ca83910212058c291813e821302e43d689c8817302e4084416390f62d8443a40b9817204d2084c1f3026a02640298095054a012c0bc81090d32058c48941098212163c29781f31646012c2cb82ef05f210645b0832282f3168409a809502ef1a643ce8127036d0426084813482c71a640938382821302541c3843111161a6428e8108826b07cc49984d502aa030c09a816302cf0e2c63f4163826a07cc5bc896f111a2184152804b07322d846348885024e21dc28e81578b36222a09ac391026a0e520aac1f302c600dc12381e0826b16842c7804b026a212409fcc7110ad04d612d8527023f147c48d41158856197a032cc6910a5012e025803702ce1264225404b8096099c274404b822a012428881c30382012c04e81b504961f64167831480970fd42878147083a070c0e081150222012c0f3817902aa154409f806505a20b14273831707390456243840703ce07cc225824703860b54347410b823e09d2080c32104e5034e0008c448123083c392408f841e1e12000c0010476015e11a805680bb0e3c44a405999061e0a02bc51b00831764108878480331e4438087450f1604543cb401384221e0a000c3df06b23164336869f0a2a14fc28b851b12d21b0c36086130c96042c0e88339000210843cf8041003204042dc83ff05320c2c31380128083316434f83590a2a146c4b486c30c26074429f83df0d82192c19c84210f3e042c0208057076a006600c898880af010415f8c590d3e0d6428a851b12d21b0c30981d10a7e0f7c360864b067210843cf810b0c2e1aec33685f916560fe42e282a701220a640c281810c66194418784ed0032081c4c485d901a605dc641404186b2316434f89690d86184c0e881330a7e10ec1ef86c10c960ce42108293078e132c000833704da1afc28b866d00820fe415380910532061431886270d0e117c2768301091e1662020c8d918b21a7c1ac85150a3625a4361861303a214fc00083df0d82192c19c84210f3e186c1d786130216146c28b8519003226243cb87910e021d14147878b08ae2a143cd859b0f09006628d821d042e176402e878480271a1c22f4001826a04dc09d801907be0d6419b845d08a6055c4b486c10d7e23dc325867504da0cec28c808f01220ce414c86310c560004020827f0026015c02c83fe80830c0c02083f905ba16d22d8c1b1142516b62138393078116ae01584ae87cf14ec1238a0b07cd11fe09883951645079e23f809503cd16a60ba82208b4f105414e83a48787312c014431980960c621d5c3ab07d906be18f83c31129028620a831d035d004600887d480bb028402e45a581422c6a00bc0a1002d03de05080f68b4702842e6459f814228822cec0a1121d1666050862e8b2b02842d945938142171a2c8c0a10c8d04b6003812c8b1b12c40a3872f053d161e22b874c8b03069c2fa457b8dc219322bacafb012a1a3a2b1c8a70012002c00e44f78e722ac2269c26b0e35067e269819f09e9))) (q (ReplayFast.packedGroup 6 0x28c0c68121062203ac4a383ec80fb00641b7853d00aa1e84014891b060a01f431d8671027a1c9429e80550f4200a4047407d80aa1e8400c836f0156073429e80290f0a1e1c36581130ff61d140fd807d09660de43c988d907be0a34121809f0cb2236c082866d0d7a06ec55883bb07660bca03ec4eb00320a9402a87a100fa31ba089c4eb0156073400c82a500aa1e8414981130e8a05445948c6e82a314f402a87a100521e140fd82930966101c0a6c333082213ac02a851d0f2e04e61c98150823f12441db411380aa1e8400c80ab039a0a940a98b29171e053447040198f1600641c680798f2201de02a87a10a7a00a408f405582fe0154380817d054a163c3c2858b0f3614a403b834f06c60d5c08687910f2606bc1bf8745177a1e0422d80790726044c3c1822b151e187c31085f30c7a302426589b30b59044e18e855708ee05b40e3868080f301543808077069e04340be82a502fe0d5c3c9837f0f0214a40d7874506c61e442c787850b161e6c0a78345062217642bc813880ef163c3c280550e02162c29480790f220e440868193035e06d43c98077177a044a03bc0550e0201e43c8817f0b0601dc3cf411380aa1c040be82950f22162c3cd844302fe0c142c1879f033218f450184a902262c020dac52900aa1c0403c8791072204340d7874502fa0a940c9814f0b1e1e142c5879b16720c443c08579068a04e42ec41138a5201543808391021a06bc3a2817d054a053c0bf858f0f0a162c3cd87870d960f6408984a083330154380817d0b161e6c0bf85830f3e163c3c286730502066439241af8a7a248c591419980aa01fc380419380aa1c0403c8791021a162c3cd817d02fe0c142c1879f0b1e1e14294842705ee1d145de845b086a19cc1408ad082270f6c1f0829508860c140898c0914ba133457088ad15ae26a2089c4430d221a54462863b044e044a0bec78b072e006209cc097063a045434041138b3204e44d4859280ab163c02a409f84fa2bd202ac53d0f0a14dc3a280b70f2205f41c6878b0066162c3cd845b0712064c14f8793177a14a42a280550f2e027c1c981130772132c099876b181105f62c587850a7a14dc5de87450f3614a400c845b021a05fc1b783050332109c21a862102f90666083801906de14f429b874500660a942c580b70f221e6c294814f013e1e4c188890907b2021c5598af4813f0c141b78033160a027c320419386f202dc3c840c386be27c202ac055030e1e6c252844d0abe14f412d810707e614dc3a28bbd018504363cb893900a901261068084807f012408680ef007d061e29e85a10b161e1401487a080ab1e7c29e8583123600a44e540198a7a00643c280290f42160c3cf805500db147c3c8405580321e1429e80290f42160c3cf89390f1600643c2853d00521e840c3806d07d6015410085830f3e2ebc2c58bbd06d2127403b81930e4a040c466856083271e2c03680550a7a00643c280290f42061c1f5807f040101de1df8ad080ab14f400c878500521e8403685830f3e1e2c1f58baf030e162c5de81f70e0202dc3c88077135a0da4016849d052600d41ad8b330c36187432c88cb067a158404383bf08c2015203bc53d0f0a00a409887a10afa076c28e85ad0f2d01b63c580190f0a14f401487a1030e04c403680770f2e11e42a581f7016e1e4401682a1063a064c2bf81dc832714f400c878500521e840bf85830f3e01b4098878b00ee1e5c23c854b03ee1c042c5879b016e1e440c3802d054224bc1d78203010a0c743a28445177a2ccc30d88c5058630ba03bc53d00321e1401487a10b060bd2036c53d00321e1401487a10b161e6c0368076831f0854042406d8f1600643c2853d00521e840c384eb177a14f400c87850f021e2c01487a1030e1d141a285d9175e063c255808504261c94081826500da187a0c7c4450f0e1b2c1708233017e17c42f988cb0d2a15841d98910830f14f40148131090a14dc27e854a8033168400c40918dee183a00cc2690f160fac3cd858f0f42134412d853d123610c40c3878103260cdc558809105421b0c3c186130476063c28e801911621c020c9c78b0f26299449c40918f36163c3d084d104b614f448d8431030e1e0419b8ab105421b0433a818f0a3a10c42c787a107be096c29e891b00321c041ad88d101210066055851f0031063e26887711561061e3c585970f3e061c23c8938830f14bc0f8854a830b08640424171832605c40c883c082c70c740b14179843602120b3c37511a505961ee857082c70dd405a40738aca0fd41f2839308ca1f64039854e800b0d6c2fe86590009009e1c68026828f051c10e87e482ab1e040698792828f0874010414586de0db438d41418f1225da09fc53b01cd03d600387ba811703d4121808a827b0efc35a4135863a10540eb412f85be06ba072c4d70b39038e0158c828117022c07183e301c903ae07583aa822b102c0e285128227108c1db410988ba2a02074c5650a9d014e0a3840300a5039e0e08bde810b1d8c28d808481b311141a540c7884e118a061c5b11405027e459817c812b0f144c04085830e1dec3be8253156d001e3ae8007012a021406c809f009228ec0f680c2813f1d7404a80c7010a14d40a0814503da027a06cc1ed04960d9a061cb7912dd02163ce80850056313205cc79d00561f82042c75d000e) (q (ReplayFast.packedGroup 6 0x75610b81b483a308740da4043834e010a0ddc08f036906e62558b56836f0c7429541b58f9a06d439f853d0b2e160c0db41b5836a00620dbc74100521ca20dac55f0e7506be151846b0a95066618c84fe8147162c29e85a10145064e02383d308350636290871c830f02cc3ad4009801600220bec7df0b2e209a0bac2930c6e266a004c00905f61a720b9caa30bb105c617382e9066905860ba817082b705d45f5412d82ea04b2042c4730109054625c8084829b05d40b9413d898e0212095c4c5010902ce059812982462212059c12904461fbc29e80b30a6e1c6429484db02562144176890a8257147c094c2230fde14f40148b4882430dec4f6807b04dd046e23e848280d30a741d8401b89a2006a00fcc450a32146c3c8801f00d2146c0a98785044a122c45f8bbd0c3620fa00fc01f00d2146c3c28225045601fc45f8c211311007e224801f0a7e045e28d80f880d3112400f851b0a7e01a407cc0550e0101a600d806901230e1c62240698a36132c29e836d06b2311463f82d50f161e4c2b2892f07a60f3c1e2856b123e01ec24d811b05a1007e34f851b188622fc11287850b121a7c45f813b1752273a00dc01b025604ec22481588037006c0d88c4f0036069c042821b1889006e6228123091604a400f801b022e0d641b68365024204ec224853d0bde146c0348c4505aa1e4c63f879b0f1624bc1e283cf00f6247c26080f902b101a627580690bb219345398c4480d313ac28b8c4504221fac3f287df12da13ea00dc01f132604ec224822b003610a434288b30bb2311428d8069042e03144c4401b8892228c34285f70035007e22480908037045c1b68359052e18d4119801b04621654224813b003d04e61f483fe824309ac08b813b0892048434288a28243184c2fb8120822f112408b853e825711242704129918a1b5208bc449022e1a7a090c1d5015b02b40ad40f9834e0212078c26b0e36160c2cb871f01b700f438340d781ae134a065c99d0d423022023c4bf0109011607e83df008d00d628085070a0610440b68860800304e4065843b00321e743d085150f3e0b5463f80450f36115c220878b07260da40de803504f6290c039812f00021e02022c48b00321e7416a856518fe1e8421d825b008a1e2c223845d07261d1409386810202125c3c08001046a1e4c20a812902da071c3c181690f91011625d8565087600643ce83690512037c224897d08161d140958681008a247c1e2892f16e20c9c1f7822100a203c40b98250808b0a2425d8369079e0bac49780db054203e402240cb80321e7428a879f02421104065412180321e7428a879f18fe10ec00c879d05aa032c1c984eb08b2115c3a2878b06d206f413d8a4309920c7c340806f024104e600c853f0f39003600687808253006463f810702062b443804121884615342a7411389a2231447b8571088a1344182830b07be0f8c2d1400f855e003c155411186ee142a086c59b104d03ae2d0885081672224057c029056d02a603e871c81470adc0148b9f003100160028648813f0da404ecb3f009d02060378080811f087c042408782520212041c9610031014e005800904e100ee431875f04b6209c1c6803b0f7a14bc0f8854b07d610c44dd8479034e21e42538ad88077218c0468827071a02ac3af825b086226ec1ad803b07d60a8409d802d085a21e201dc86308620d6c04688270156150c2a3801915d20f7c016829305420cfc1c9866111b6184c35e81d502660f042658570804b149c00c4003866e0a8400187bd04b61684218858f1376223c5b083df104e021c01d871d011a014c1ad87cf10aa174c1c68083004a02ca029c3df09a20d5446d82c0807712141cb89a700760a1c15d831b02221acc0544003800602bc029847b0902121443c8887104e10c42c78b611395014e12d89bb00060064057852f0862163c02940038032058400c80030a5e096c218858f1376014e4478b61104e2c4c50a40038a7a000c19b84070432126413180530139021e43c8525003101f6290801880f313dc40d407782560212036c1270aed00d61448793006a105409c405580321e741b8836106d60dcc3c987910f1600bc1e5892f05a900fe29d84150f0208d4592402f9056006600c81870f35006629e80550f4200a43c2843109d6006415280550f4200bc380806d18de14b41c2810d035e00bc38080550f42006415284eb00da31bc1c2810d029e14b404b853d00521e140fe874500ee1e44188831d167224241ec803f0f02021c53083ed0d0204ec36183a90c2604540ec406d80f214f402a87a100521e14017870103fa023c1c8806c80f314f402a87a10052246a017c079005e027c3c0402f805e1e4c02a87a1011a2a9c03e85d8813f01543d0853d0052246c0178019054a2e3c14f878503e2023c2a2814c811f1154086402f80320dbc05580550f420c14152853d00521e142968379063a027c0478783021a00bc3c081f108aa053c268831112120f64077891707da0ebc1d48bdd01ce1362017c0550f420cdc2758019054a14f4014878512e608ec05a860d0ba618dc35e802f08e2297c2f584550e1207ec3fd8744813f0de42968019054a021c484814f00aa1e8429e80290f0a04341348454811f0de429680550f420064152853d00521e1403e810d0f0207c4122896716fa06fc59a84551646) (ReplayFast.packedGroup 6 0x1e6c0c88a270f0906463c880730f36064429c83870f3d06463c88155810e15da077c17105aa1d1400c811b18fd037e16982c9041e166c16982c9041e12d410983af09121b2c3c3878502060b5420480df0f160db44ce86a90d4e22cc33a88ad08020fec17f81f903d20bc42d281a080ab0474011819100aa000435488b302aa26e40778b650f0105560ed81bb02a9076e011819102aa015400086a9116605c40f381230916041c12f80ef03b5079e0c880230f06015400086a9116605c444981db8f0206de0e181c105c90646011814c82cf008c02a80010d5222cc4774155804600ba0a6c1c7038a1a0207fc7e700461e4a077c02304561e0a076c3b709220632072c7f300461e7a053c1d7007a233c11780a6819b2a1412e848b0356061a014c2350052186c30f88bf11ee23cc20f853e80d7169c03540098012229a050c06f0c5101ae0db80ef014101760b8859b0f36110429f403f80521e2c16a803f07260b1c2a98029054a01ac3cd848b01da0c7c25e805d02da0552035c03f0726154c014862501fe0c7c02e8781019a01ac00040cd87260d743c984bd02d901ae0d586a91166260a02ec3f5037d00fe1cd87870d9600a402e878b029e111c03584d1035600fc27a84f106120b6c25185a5123100fe31280ff00521a4434a88f711e600041b6835d14c21e4c1ec803f02cd01ae014805d0f161e1c365879b0916079c1b680010d3e1aa435381d511ee22cc33a8103188e1d1409380e480bb104c1698553005208643cd8a8d123a122c0f3831f078a01744b8892f0e02140c287840b0f26034c0ed82cf019a1e04114806b041607ac0c8814c843300a4312844101fe0c7c1e2805d025e1c044ec81d481cb00a4223839b019a1b740ea83d914c2061c2458acb06da2b1c08182d9033a06a40728570842f015428a80fb03aa1e7a10ac51900fd047e2088427023e031a01cc2b9056a00e418d408d8cb202341ef835b0675081e1a480ef81de081a068c0d10b51084e06883d4841f03441eb40cf81a2033a0dac3d1036908362b684ae841315b42ae42078ada0fb2101c56d073d08062b684e680c710bc03141ff8746018a0fcc58500c507de2c4806283e7163c03141e18846018a0ccc53300c5065649d8170827b104409e40fb81f627720c6c54103f10576059834682a3156c1fb4131881209ea075c4110b5902e629d8236813b03ac03f40038b1e000a03fc0ff0fc9013602684b1066e0a7a02dc0230a7a016c098815100fe11ec0ff890b013901fe290815d00fe06d4081818d017223b43af407f82a2149c03f80fe831b02e40bfc0a30ba10576011853d00b605fc0314151804602e40c6409d8a4e027205cc0230a7a016c055c58300c5008e28d802900c602ac0118438811f1b4c4124023820e146c01480630156023c5cd80228157148428d802900c6008c44580a3110e06c452589be811f02ac015c08f0a3600ac0da409f86ae26f2015c02b0052018c2c1871b110a057401140818872018a002c0050172221422283930846027c18f85550a26019608e832900ca020204fc0b903322214222809e828f0b240ca40ff8b5e02761e1822d16d901ce09782df05120c4c23a8c8112fa014c0ca850d03c1012e21c804a800b01cc04e800512b9027604e81f3056d027600280250b2e19aa002c07302a2001422280b9110900160a88073000a013a040c11d17fa0202002c00502a203fc194807303e610ec04e8885089e21dc1c983690aca09ec59f8843028e0c7c02e80810a25027607f828300e6054437e400580e6054407f843b03ee1bf41b48005025e0272002c48d0f7600d4282850300c60d34445827b10860174002871a83ef140c039815101fe10ec21f844510ee22144b884bb009d054607f81530146000c0a882a3082200b421e415181fe07cc21d8b1304d20ada09ec02d07260da4043813d02a204041388053174a01bc1d388d68333209422d88848317062c0cc8a2c82fb10dc61c40ff80e6043407f4157823a30e2086c52102e103fe07f807303e6043422d817d104904364dd888481ff01cc0f980a302ae0ada039c1f308761174224845308b20b5462580210a2a01cc0868bd880e70e4c4b880ff040204bc16982c700c6221c24f80d300e61ee207fc0ff0ca6221a0f9c06300520b54031802908b2048c03181f3078600a4224845d0a7a096c100882703ee16ac3c5420186d212ec63241bf837e22ba0fec123091631120fbc45d17b2122c41341f38552018a0f3c0b71525045e055811683cb02d434f41e18792262a0edc371020e097c30f851b11e600020b9c51b0f0105ae2928170806f081c104816b006d05c600c879c813700a43f84097835a167202fc8f71561000e0128003003100464138b6110c5000e292801103b6165c02f82a500220e44001807d03b610c40fe80a300c6221c43c845516c2053c431852d063a0c444848097136a026c1f683a90d461ef408a817280bf00441c8807d014614940ed81fd0b2e209c43c828909be11e41e988390a0a0a8c0b882b50572017c21841dd82f201c609d84e109e5004603e80630a7a0042001c07d00c614f401487d500c614f401480210b2e01f400c875f05ee07f400188630a4a01c443c41db80c614f4014802080bf017c18d41d98da605e20c2c1850369018e4ab87a100c627420ebc07f0369)))) (q (q (ReplayFast.packedGroup 6 0x7a43af81a7011a209c0a0803a811b116c0774057882208bc12381fb0caa03b42a5404980660024208822f0146091c12580c7009230e41d88119023a195414f80eb0a920c740b68227092a082410083a900a20292024c0c7045e104412d84310032091c0fd8127166a19542a5810104de0edc0c682d3092a08940e385210bb21ef455388628067002412d8077027a012429e85d904b601dc11784110862091c03e87bd03d2209c3af823b02e9002608780f10012008c01982b6808f04240e84033821e00cc0bc8565049a04b446e400982e200cc023810f01e20fd40fb8057031606fc00440578066011c08780f103ee1594126824b03f21e2c3a2878517ae1e6a02ac0870201011e023880b0a361e1a023c03307ea073408780f1008e03d404d80650b3620940b881d91109011e28d8033021e03c402380568013002418f80e900aa1e1202bc48b0aca0934097814b022e00d41c387450f0a1e6c07d80dd03aa083a023c033021e0fd40788035048e0dc402b808d093a1b2c10c821b034e11641cd80470a7e1e0c34f86a511ee18f42f58a5f0b3d02362b2824d0e89015e01980f106e200d42b2824d0496015c3a2878b0f0a117408381a480af03c42cd87450f1616043cd40358a36021c1fa81010d02070c0744033821a00cc0f0803511161c6c02b82590b3605e4032808f0066078401a810d1116015c12c806f01d202840e8406f824e0402032c24b03be0c7c03280e880af05c401ac033188a020428d87010a36078402b81db006a1e2c03785810e8901be0f0812702021a0403780e880af092c10d831f01d204740a681c8806b00d4011825c806b04ac1258077026e052c12b81230a7e1a9c33a863f0d5217dc2df87810f16030c3a24033821e015c04d838700ae043c04d859b0e361eec0198565048e05c406a80d7049205dc0e585fd011a218401a816d02d2071c2ec40d7811e1c6a06ac1710e361eec0888861011702346144057821e022c01980d501ae05cc097848b02ae015c059412f8796092c09782df037a06fc13041578916052c08b81230a7e1a7c35488bf1166319c271851b0e8a01040d3898281ab035c2b2824702da01541c3802080af045c45484570a7e1a7c45f8c670fb6138c02b408b821e03540458033021a055c3c081e50e061d1c3d582b7174e2d8a0abc0d30aca091c0ab816d18cd04264118187174e1e6a06ac257021e022c135817301a6146c0938247049215943c586810f2610540b681c700aa1e0c3c281690b361a7c05984570a7d022e088803d82e6034c6334033821a00cc4db809a806704ac12580770066035c2458387031e045c0a5853f0d3e1aa40bd88b3004607945de8982806700cc01e825c806704ac12580770a361e043a2878b01a614c43c9869f0d521a9c20a808b0bee18fc019810901aa1e6c0c081b3065909760bc802084b70adc02dc05b0031096638d80230fe1095e1a788990a16051608b81450e1501ae035821c84ab021c634414b97b2052c0c3425380f605da128c1271059093e2ad811482972f642c3411f87ea091c1dc83b7029612541004089823e022209fc13f011100160028088809b0134044405b80b6022209ec13d0111093623680888327064c044416b89f20222095c12b0111003e0b5800e818f031c04440e781ce022208ac115011103a6074808884970da4044412f825e0222075c0eb011104c609880888237046c04441bd837a0222124c40d0111091e1c98088848b118c044423788de0222119c3e5011108c61a88088845f109c044422d85ae0222113c2b101110896607808882bf057c044422397220222016c02d0111088620b80888127024c044421f97d2022210ec92f0111021e04380888437290c044421982d62a320dfc4b70111049e0938088834711d4044418b898602220aac28b0111051e20d808882731024044413385120222042c47d011101ce23c8088806700cc0394047863e06fa019c0890d4e18fc35485f706a203e4380817107260214023878b08c600cc22e827702120ab40998380826f02240f0839306a2011c0ff814703160f02036c06d011104160aa808880ef01dc04440c380661fec1828a9b026e030c14d87090c6604143348138826f04dc0d1830c80e701cc044404586b60112006c00d0e8905d6234816906de00cc0ba40278202009a109c4cf13d905ee3d2817b0f81083e3c1822f0f09081e1d28197840e0d0a0bdc8bf09c6058c3f3414188ce05040bd8197040107a644580a3110d079e3ae85970ebd0276293809c83cb1c0c0118780813f20940f2809f033221820f2c14f104a0c144de809f07fa0d3c5c585e710c106960d2894a83b707e409140df81be247a0d0c02b0e0102ae05581f911090186286831d00c105ae28b816a811f1d74442808f02e100be290802e821b145408640898112145c0b58088815b02b439540898f2e177c16a81a10fd6022405588768343165c6424195863a0dec0f241418926124423340ef860a0502039c0770e8901760b8807300ba3112039c07302e203e41ae80ef0f150176039874500ba122c05984d10ae61af44798001070e1e1202ec17106b225a435e88f3000201743c2419181fa0742039c171188a01cc0b8844903221a344b4419182e21124245879b09a21a342b94073832a05c407c835906ba0d4c3c5879100e6) (q (ReplayFast.packedGroup 6 0x5e43dd802d0abe046c0f3800502762954279404d808200bc4424041804e07dc026802d008231fc013801d0a360024268844103de1e4c1ef8a6100ba1b0435f82290c9617941a0874f0849013601781228083010463f403d8012134401e4041804e01040fb404b8a36007e108801e808300b4017811b0082048a016c02d00930e1c01340458af6072a016c027005a07da01ec113034e13d201cc0b90d0100b601687e903a2009a016c009004e00b40178039003a04a401e86ef10c21c6c0b8800707be0d6c0e880fd008a0ffc0898c28808b0024268805f0cd900f600481290882226429f869f0d4e19d428d80090d961c043c9874502260f7c0c883fe803b159418e821d0a760ddc1e283cf040e00745fb4039801200bc016802700720114268803d10c21c6c3dd875d0276111403880c103a606ea022c85f0f72034c4424039801200bc01680270252134401c804108761eec0ee875c8083146c00d4039843a0f3c1e283770262014c111401b80360022017c59b004d00b6013859b016600b4017800911321104268853f0d3e23dc28d8ab10f2500be0a988610e3603d40228250805b05ac0428133043a0ddc1e283cf00a600e2013c0270862043a00dc74500361e02013c10f0006043c00c89610012009c017871d01fa043c29e81e900e604cc1c6802d05260a8432a82a3063a0a140f881fb03e60ebc3de875f0276036422286850d06184c2fb80ad157d00b6016838d026601cc051803903f62c5417189e0807704cc0d18192804f043c001810f0862043c0f98009021e00640398185005e00ec0d7802712c100ee004853d03d213440f881fb0f7a1d7c09d81a7088a13840ac402780e6028c099838d005a00e409382c7059206d401340358fa6002200fc0090f021d1400f8782803b142428781390179002600e825b003a165c004403390aa20640dc870e801300740048082806302dc3c2401d98fe0026004801d0006096a00ec10f003a00c41c3809b010100c6087801d008201540ef8565006a1bbc405800700fa218400283f500ca209401d829f00662214024806b0fe201341828357034e0c94081861f0c42188c19588010be618f433a83bd0062280c60483ff0946060a024c01d00820fd404d800904ce015a020c10f008202040878041003a0e1c04d4041806a00740b880410092012c3ae800903ae01ac61587f08097007408781df03c200d42b28247049201bc12280e902ee087c0e38063012a126a024c04103c2043c01a8009063e03a425e81f70111010600e810f02e2026c3dd804110c208442ec873916990106087801d0f7600241bd80490bb208ec0e581350bf9007601a810f0aca002402083f50076015403e806d00d20f2c1c5807b09160e1c0408123004201d400e81c10292103c03084cb0a36122c0a587930f161d141ae80dd14ea000411480f30d4a07ac31e809909ea0bf4025406980d215a4087407d8012091c59c87d902d901a60208035011a01f4035812300da00ec0a5810f0aca01a428d87850f261b2c3c58745011e0d6418280dd14ea062416580f709461372047c7850f16032c3a2408d808206dc020810f07ea023419780e8811b01040db810f00820fd402a8035007601b42b28069053e02340748267001207bc1fa81e302920402046c08f00660832034c009048e0dec109816c80ab0fd42b2831f081e04940744041821e0104040806d0082043c0fc808d029601540348035004201d402689c115960d6440d408d80aa0104087806d03f2048c034829f03c200d42b28009048e092411b83b70286018c08080e90142087c122818b011a0eb2050c04103c201a4036829f046e050c004807b059d01b6004811b00d901a6004810f03ae091c02081e100d207e42b2816d00aa00d4091808d01a102561238249024e0582046c1c5038e18641be868908ae06ac56540698012046c0344041821e0234097848b00aa025405081230042146c3c987810f161d141ae823501b900fe102803f00810286004807b048e0924050808f024e09bc0a340a1824e0b3a04ac009021e0f2c01a8565048e05b40eb8121038a0342047c18b037e158a046c03d021e01240048055006a022606881d680ab043c02a81f680db00d4087800902660e3c11981bd026202540ad406b83ee043a034c247046601a202ac10f070e00f4004837b00d601b4087859b02960154004837b063a146c3c087830f1602d41b6830680db146c036800880ab08440874049848e105418e8049011100d6087808d07ea00d45bc805501d100d60468035021d02360878009011a02840fc808f0102095403b812b0496048c28d87850f021d143c5878304560db406e40a1821e01dc046812b0496026c04780a10916048c010851b057a1e043a2878b0f062ef406e898306ba186c0b1879281430234047809b021e01dc095824b0012146c3c087450f161e0c069899d032a1e4a047c18f021d02360bc810e81130024123837b082a09e40cb407d807607fc118817c80af07bc5bc8574809b075c0044049863e054412782ce8077002408d804c806704b411640098012096c0198597001100ce004825b007600cc054403b882208bc051824703e219542a581f3076e063408f82d3092202240af84cf044900ce004825b03e60024019804900fa096c02b849d045e10c4051853d048e) (ReplayFast.packedGroup 5 0x5e00180db015e0dc401180010d5222cc03b81530b7e041c2b281cd066e14ec18e80a701ce059c066819d035208e43408067002e02c200ac003189e02ba009c003002601fc018851b015d004e00180db000a003c2458009000602bc06d801103ca08d41b88029119d00460018020801f000c0724005800614540574003801e07cc0078003000a10c40074005802a004c008800f0032001400e85270b2e00ca00ec00f003214840e8802510a90056008800f003205e44b040138022003c04e8018802300240078019000a053c00a81f1003a004400f80130012007c2688005029e003c00a81f1003a01e400c401f801e028c0028719008e007a008c009001e0064002814f002a07c400e8179003e1484008401f801e05fc00c401d8a5e0c4418e8379166a065c10383a90426088200ac009002a001400780a3029e2ca40ae8019003a004e5b087110ffa0dbc2db8012803b0024002800f0146053c594833100321c2c045881a802b0024002800f0146053c594815d003214840bc8010801f0054007834d070e222a00ac091001f01ac62e800e8027002422186390cde1a4c35d800909a205941828b0f002a13d40cf84ad094606b450d859d12f2038457a400f98fe0024087800f000a053c0098b39003a20944308b610b36221200ec009000a053c59c851b001200145c7801c8027043c00781cd000a004c38d8171104a009c07a40138012043c0078005028a004c219853f0d52181c0e58009000a0514007810f002610cc29f86a50c7a1a7c3658745003a00f40bc401d8b361e6a009c51b001207b42b280050f16111c00e84eb171e0c7409f853f0d3e23dc23882290071003e004810f001e004c00f802d0f761d7410880450bb100b6087851b0025007e28d825310a5004e00281710f0e1b2c3c0878b002600740bc8009060a1344223836d0a7e1a7c35288f7164a18f40b2824304822c3c27a84ad0946025a007c10f000a003c009801f0e3620943ae8027974e074200fc10f001e012a009c01f02e1003e004810f000a003c00980270dde202c38d88250f760dbc07e801d09a20c142218179005a13bc27a819f095a128c0d68979112d00b600486910d36231447b85bf084a15cc0e78adc804f043c28d8013801200140b887810f1603e4223853f0d3e23dc00e8035002500762cd80b2801f07440874007852a003a002c0050b2e009a002c049004e07dc63f8009008200bc44284d1000a001c222880b0dde00b4013801d03ae084443085d907be2ac436186c10d7e185c2fd863d04aa069c02184f109ea128c1858037047e08f42ce83b501920e82002c04102e201344ad8009004e))) (q (q (ReplayFast.packedGroup 4 0x36009834d0f3e00041e783c501bd00060048005002e00642208011000206ac565851b0f16046c3a240018a360014622801700221d14006811b0f160db400086a9031e22cc5e887828033146c00280090246311400b80110e8a003408d878b088e0db429f86a911662a1411a81f8802f075c002400d801a0012009c00304b5001e0048305000d003e0098008800b005402d834d001e001400e400f803e003c00a8017003200140fc812304d6008c1b880010d5222cc5b4401f8a2a005a00ec081001d006600c8015021a003c01581a101f2000435488b3003a01dc5558744803b005c00281da8033005c0dd8515001f003c38e40178006005402d825902e1005600182b6800b000c00280db002e006400180af024600540d581668033000c00280af0246000c00480db002a02bc01180f900021a7c47b8a690f06063c6224017800600240578017000a036c0918441002a008c07c853f0d3e23dc53482170f05005e00181bb188a02ba009c44918a9001600180af042a000c06d80af000a003c2458371002a008c08380010d5222cc0098745188e000c057848b06e2008c00086a9116606ec52b80588027000c06d80af000a003c2458371002a008c00086a70cea1aa4459869f11ee041c009801701fe0f7c1ff82fd04ca066c2b884cb0125) (ReplayFast.packedGroup 3 0x140048003002600043f880170206003400781ab069a222c2b2880b015e0ca43ae811b104a031422183050c3e1884311863b0c7a19d427a8a03013e133425683af076a1644068862d002a0d5c0034015800600140578013065221845c5812103320452007c0050026000412a400d8006004c1a68001111602bc0554001800a0024000800d002e00640d38015188a003c062856506b2187c28d85f30f260c742bb813f017e1e0200cc51b020a0012006c0010246004400c8017001e0d641b6851b0f261e2c006821c8033146c00280030022048c01d8013069a005c08180010f3e1e2c0ed899d0d5222cc071820f04bd)) (q (ReplayFast.packedGroup 2 0x1400481d70022001c0a9800d09d601ec3408c45010e15940d8810b09a2006c522891903821e0c114800f0266055401f800b043605bc24d820b04060144067400f800a070400083cb0716278408c81f5017607aa006c00103f9001e28d800500f61d1409386808003000c009800102e2005c3f8800f1856) (ReplayFast.packedGroup 0 0x4c63f80070006001405780010101001e009804f000b146c0008c450102))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h58 h74 h82 h94 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2484000 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4090,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1441 u90 90),(R Z2461 u64 64),Z3566⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4160,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,Z1734,Z2691,Z3789⟩,⟨Z773,Z2025,(R u121 Z2935 121),(R Z3942 u90 90)⟩,⟨(R u7 Z1135 7),Z2257,Z3263,(R Z4017 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4109,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u94 (R Z1547 u90 90) 94),Z2604,Z3617⟩,⟨Z535,Z1814,Z2755,Z3860⟩,⟨(R u65 Z849 65),(R u121 Z2100 121),(R u58 (R u57 Z2953 57) 58),Z3960⟩,⟨Z1187,(R (R Z2299 u41 41) u61 61),(R u128 Z3308 128),(R Z4033 u90 90)⟩⟩,⟨⟨⟨Z260,Z4128,Z260,Z260⟩,Z1571,Z2652,Z3660⟩,⟨(R u74 Z586 74),(R u37 (R Z1888 u5 5) 37),Z2793,Z3885⟩,⟨Z945,Z2205,(R u128 Z3084 128),Z3979⟩,⟨(R u121 Z1276 121),Z2354,Z3341,Z4050⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4144,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1630 u30 30) u64 64),Z2674,Z3724⟩,⟨(R u7 Z713 7),(R u101 Z1932 101),Z2837,Z3924⟩,⟨(R u82 Z998 82),Z2233,(R (R (R Z3182 u30 30) u61 61) u64 64),Z3998⟩,⟨Z1388,Z2389,Z3446,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R u121 Z2519 121),Z3572⟩,⟨⟨Z496,Z4164,Z496,Z496⟩,Z1752,Z2700,Z3806⟩,⟨Z778,Z2030,(R u121 Z2939 121),Z3947⟩,⟨(R u7 Z1149 7),Z2261,(R u128 Z3294 128),(R Z4021 u90 90)⟩⟩,⟨⟨⟨Z156,Z4113,Z156,Z156⟩,Z1553,(R Z2619 u59 59),Z3632⟩,⟨Z545,Z1831,Z2767,Z3864⟩,⟨(R u82 Z897 82),Z2117,(R u121 Z3026 121),Z3965⟩,⟨Z1196,(R u101 Z2316 101),Z3318,Z4037⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4132,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1585,Z2656,Z3666⟩,⟨Z609,(R u101 Z1892 101),Z2802,Z3902⟩,⟨Z958,Z2220,(R u128 Z3097 128),Z3983⟩,⟨(R Z1282 u90 90),Z2366,Z3385,Z4056⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4148,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u128 (R u94 Z1645 94) 128),Z2678,Z3753⟩,⟨(R u71 Z742 71),(R u101 Z1939 101),Z2857,Z3930⟩,⟨Z1021,Z2238,(R u128 (R u94 Z3200 94) 128),Z4002⟩,⟨Z1392,Z2408,Z3501,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 Z1530 94),Z2537,Z3578⟩,⟨Z512,(R Z1763 u66 66),(R u101 Z2729 101),Z3826⟩,⟨Z801,Z2049,(R u121 Z2944 121),Z3952⟩,⟨(R u71 Z1167 71),Z2265,(R u128 Z3300 128),(R Z4025 u90 90)⟩⟩,⟨⟨⟨Z160,Z4118,Z160,Z160⟩,Z1558,Z2642,Z3644⟩,⟨(R (R Z569 u10 10) u28 28),Z1847,Z2778,Z3875⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u74 Z2152 74),(R u121 Z3036 121),Z3971⟩,⟨Z1200,Z2330,Z3324,Z4042⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4136,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1592,Z2661,Z3691⟩,⟨Z652,(R u101 Z1899 101),Z2811,Z3906⟩,⟨Z969,Z2224,(R u121 Z3137 121),Z3990⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2373,Z3427,Z4060⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z4152,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u101 (R u65 Z1698 65) 101),Z2683,Z3760⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),(R Z2881 u64 64),Z3934⟩,⟨(R Z1070 u69 69),Z2242,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4009⟩,⟨Z1427,Z2434,Z3509,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4105,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 Z1540 94),(R u82 Z2577 82),Z3613⟩,⟨Z525,Z1788,(R u101 Z2745 101),Z3830⟩,⟨(R u82 (R u65 Z840 65) 82),Z2059,(R u58 (R u57 Z2949 57) 58),Z3956⟩,⟨(R u71 Z1175 71),Z2270,(R u128 Z3304 128),(R Z4029 u90 90)⟩⟩,⟨⟨⟨Z186,Z4124,Z186,Z186⟩,Z1563,Z2646,Z3653⟩,⟨(R u74 Z574 74),Z1868,Z2786,Z3881⟩,⟨Z924,(R (R Z2191 u41 41) u59 59),(R u121 Z3040 121),Z3975⟩,⟨Z1220,Z2342,Z3333,Z4046⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4140,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1603,Z2665,Z3716⟩,⟨(R u94 (R u74 Z684 74) 94),(R u37 Z1907 37),Z2824,Z3914⟩,⟨(R (R Z992 u18 18) u28 28),Z2229,(R u121 Z3149 121),Z3994⟩,⟨(R (R Z1367 u25 25) u59 59),Z2382,Z3436,Z4064⟩⟩,⟨⟨⟨(R u74 Z467 74),Z4156,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1724,Z2687,Z3764⟩,⟨Z769,(R u101 (R u71 Z1999 71) 101),(R u128 Z2887 128),Z3938⟩,⟨(R (R Z1102 u18 18) u30 30),Z2252,(R u128 Z3240 128),Z4013⟩,⟨Z1437,(R Z2456 u64 64),Z3527,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1446 u90 90),(R u128 Z2464 128),Z3568⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4161,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,Z1737,Z2692,Z3791⟩,⟨Z774,Z2026,(R u121 Z2936 121),Z3943⟩,⟨(R u7 Z1139 7),Z2258,(R u128 Z3291 128),(R Z4018 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4110,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 (R Z1548 u90 90) 94),(R (R Z2615 u49 49) u59 59),Z3618⟩,⟨Z538,Z1817,Z2757,Z3861⟩,⟨(R u65 Z853 65),(R u121 Z2102 121),(R u58 (R u57 Z2954 57) 58),Z3961⟩,⟨Z1189,(R u101 Z2304 101),(R u128 Z3309 128),Z4034⟩⟩,⟨⟨⟨Z267,Z4129,Z267,Z267⟩,Z1572,Z2653,Z3661⟩,⟨Z597,(R u101 Z1889 101),Z2796,Z3886⟩,⟨Z947,Z2217,(R u128 Z3085 128),Z3980⟩,⟨(R u121 Z1277 121),Z2356,Z3359,Z4052⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4145,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1631 u28 28) u64 64),Z2675,Z3735⟩,⟨(R u7 Z716 7),(R u101 Z1933 101),Z2843,Z3926⟩,⟨(R u82 Z999 82),Z2234,(R u128 Z3186 128),(R Z3999 u90 90)⟩,⟨Z1389,Z2392,Z3452,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4097,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1499,(R u121 Z2523 121),Z3574⟩,⟨⟨Z499,Z4165,Z499,Z499⟩,Z1755,(R u37 Z2703 37),Z3816⟩,⟨Z779,Z2031,(R u121 Z2940 121),Z3948⟩,⟨(R u71 Z1161 71),Z2262,(R u128 Z3295 128),(R Z4022 u90 90)⟩⟩,⟨⟨⟨Z157,Z4114,Z157,Z157⟩,Z1554,Z2630,Z3633⟩,⟨Z546,Z1839,Z2768,Z3866⟩,⟨(R u82 Z903 82),(R (R Z2139 u10 10) u41 41),(R u121 Z3027 121),Z3967⟩,⟨Z1197,(R u101 Z2317 101),Z3319,Z4038⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4133,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1586,Z2657,Z3668⟩,⟨(R Z621 u5 5),(R u101 Z1895 101),Z2806,(R Z3903 u90 90)⟩,⟨Z961,Z2221,(R Z3102 u122 122),Z3984⟩,⟨(R (R (R (R (R Z1309 u10 10) u18 18) u25 25) u28 28) u30 30),Z2367,Z3386,Z4057⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z4149,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2680,Z3756⟩,⟨(R u71 Z746 71),Z1957,Z2859,Z3931⟩,⟨Z1025,Z2239,(R u94 Z3204 94),Z4004⟩,⟨Z1393,Z2409,Z3503,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z4101,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R u94 Z1534 94),Z2541,Z3579⟩,⟨Z519,Z1765,(R u101 Z2732 101),Z3827⟩,⟨Z802,Z2054,(R (R u121 Z2945 121) u122 122),Z3953⟩,⟨(R u71 Z1171 71),Z2266,(R u128 Z3301 128),(R Z4026 u90 90)⟩⟩,⟨⟨⟨Z161,Z4119,Z161,Z161⟩,Z1559,Z2643,Z3645⟩,⟨(R (R Z570 u10 10) u28 28),Z1853,Z2780,Z3876⟩,⟨Z917,(R u74 Z2158 74),(R u121 Z3037 121),Z3972⟩,⟨Z1201,Z2332,Z3328,Z4043⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4137,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1595,Z2662,Z3696⟩,⟨Z654,(R u101 Z1901 101),Z2813,Z3908⟩,⟨Z970,Z2226,(R u121 Z3138 121),Z3991⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2374,Z3432,Z4061⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4153,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2684,Z3761⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),(R Z2883 u64 64),Z3935⟩,⟨(R Z1072 u69 69),Z2243,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4010⟩,⟨Z1428,Z2435,Z3510,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4106,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u94 Z1541 94),(R Z2588 u122 122),Z3614⟩,⟨Z526,Z1791,Z2748,Z3832⟩,⟨(R u82 (R u65 Z843 65) 82),Z2061,(R u58 (R u57 Z2950 57) 58),Z3957⟩,⟨Z1182,Z2276,(R u128 Z3305 128),(R Z4030 u90 90)⟩⟩,⟨⟨⟨Z187,Z4125,Z187,Z187⟩,Z1566,Z2647,Z3654⟩,⟨(R u74 Z575 74),Z1869,Z2790,Z3882⟩,⟨Z926,(R (R Z2193 u41 41) u59 59),(R u121 Z3041 121),Z3976⟩,⟨Z1225,Z2343,Z3334,Z4047⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4141,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1606,Z2666,Z3719⟩,⟨(R u94 (R u74 Z695 74) 94),(R u37 Z1908 37),Z2829,Z3916⟩,⟨(R (R Z994 u18 18) u28 28),Z2230,(R u121 Z3150 121),Z3995⟩,⟨Z1372,Z2383,Z3437,Z4065⟩⟩,⟨⟨⟨(R u74 Z470 74),Z4157,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1726,Z2688,Z3776⟩,⟨Z770,(R u101 (R u71 Z2000 71) 101),(R u128 Z2894 128),Z3939⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2253,(R u128 Z3245 128),Z4014⟩,⟨Z1438,(R Z2458 u64 64),Z3534,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1447,Z2483,Z3569⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4162,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,Z1749,Z2693,Z3792⟩,⟨Z776,Z2028,(R u121 Z2937 121),Z3944⟩,⟨(R u7 Z1141 7),Z2259,(R u128 Z3292 128),(R Z4019 u90 90)⟩⟩,⟨⟨⟨Z141,Z4111,Z141,Z141⟩,(R u94 (R Z1549 u90 90) 94),(R (R Z2616 u49 49) u59 59),Z3619⟩,⟨Z540,Z1818,Z2764,Z3862⟩,⟨(R u82 Z891 82),(R u121 Z2106 121),(R u58 (R u57 Z2955 57) 58),(R Z3962 u90 90)⟩,⟨Z1193,(R u101 Z2307 101),(R u128 Z3314 128),Z4035⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4130,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1580,Z2654,Z3663⟩,⟨Z599,(R u101 Z1890 101),Z2797,Z3896⟩,⟨Z948,Z2218,(R u128 Z3095 128),(R Z3981 u90 90)⟩,⟨(R u121 Z1279 121),Z2361,Z3382,Z4053⟩⟩,⟨⟨⟨Z386,Z4146,Z386,Z386⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2676,Z3739⟩,⟨Z728,(R u101 Z1936 101),Z2850,Z3927⟩,⟨(R u82 Z1000 82),Z2235,(R u128 (R u94 Z3188 94) 128),Z4000⟩,⟨Z1390,Z2394,Z3467,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4098,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u94 Z1528 94),(R u121 Z2525 121),Z3575⟩,⟨⟨Z503,Z4166,Z503,Z503⟩,(R Z1760 u66 66),(R u37 Z2716 37),Z3823⟩,⟨Z790,Z2033,(R u121 Z2942 121),Z3950⟩,⟨(R u71 Z1163 71),Z2263,(R u128 Z3296 128),(R Z4023 u90 90)⟩⟩,⟨⟨⟨Z158,Z4115,Z158,Z158⟩,Z1556,Z2632,Z3635⟩,⟨Z555,Z1842,Z2769,Z3868⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2145,(R u121 Z3028 121),Z3968⟩,⟨Z1198,Z2325,Z3321,Z4040⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4134,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1590,Z2659,Z3670⟩,⟨Z644,(R u101 Z1896 101),Z2807,(R Z3904 u90 90)⟩,⟨Z964,Z2222,(R u121 Z3132 121),Z3987⟩,⟨Z1341,Z2368,Z3390,Z4058⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z4150,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2681,Z3758⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),Z2871,Z3932⟩,⟨Z1028,Z2240,Z3211,Z4005⟩,⟨Z1425,Z2432,Z3506,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4102,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u94 Z1535 94),(R (R Z2564 u18 18) u49 49),Z3589⟩,⟨Z522,Z1773,(R u101 Z2740 101),Z3828⟩,⟨Z808,Z2056,(R u58 (R u57 Z2947 57) 58),Z3954⟩,⟨(R u71 Z1172 71),Z2268,(R u128 Z3302 128),(R Z4027 u90 90)⟩⟩,⟨⟨⟨Z164,Z4121,Z164,Z164⟩,Z1560,Z2644,Z3651⟩,⟨(R Z571 u28 28),Z1865,Z2781,Z3878⟩,⟨Z919,(R Z2164 u122 122),(R u121 Z3038 121),Z3973⟩,⟨Z1213,Z2333,Z3329,Z4044⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4138,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1597,Z2663,Z3707⟩,⟨(R (R Z675 u10 10) u30 30),(R u101 (R Z1904 u69 69) 101),Z2815,Z3909⟩,⟨Z977,Z2227,(R u121 Z3143 121),Z3992⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2377,Z3433,Z4062⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4154,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u101 (R u65 Z1704 65) 101),Z2685,Z3762⟩,⟨Z765,(R u101 (R u71 Z1988 71) 101),(R Z2884 u64 64),Z3936⟩,⟨Z1076,Z2250,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4011⟩,⟨Z1429,Z2437,Z3512,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4107,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 Z1542 94),Z2594,Z3615⟩,⟨Z529,Z1799,Z2753,Z3854⟩,⟨(R u82 (R u65 Z845 65) 82),(R u121 Z2093 121),(R u58 (R u57 Z2951 57) 58),Z3958⟩,⟨Z1184,(R u37 Z2278 37),(R u128 Z3306 128),(R Z4031 u90 90)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4126,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1568,Z2648,Z3656⟩,⟨(R u74 Z576 74),Z1870,Z2791,Z3883⟩,⟨Z932,(R (R Z2194 u41 41) u59 59),Z3052,Z3977⟩,⟨Z1227,Z2344,Z3335,Z4048⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4142,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2667,Z3721⟩,⟨(R u94 (R u74 Z697 74) 94),(R u37 Z1910 37),Z2832,Z3920⟩,⟨(R Z995 u28 28),Z2231,Z3155,Z3996⟩,⟨Z1373,Z2385,Z3439,Z4066⟩⟩,⟨⟨⟨(R u74 Z473 74),Z4158,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1728,Z2689,Z3784⟩,⟨Z771,Z2011,(R u128 Z2905 128),Z3940⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2254,(R u128 Z3246 128),Z4015⟩,⟨Z1439,(R Z2459 u64 64),Z3563,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R u121 Z2516 121),Z3570⟩,⟨⟨Z493,Z4163,Z493,Z493⟩,Z1750,Z2694,Z3793⟩,⟨Z777,Z2029,(R u121 Z2938 121),Z3945⟩,⟨(R u7 Z1148 7),Z2260,(R u128 Z3293 128),(R Z4020 u90 90)⟩⟩,⟨⟨⟨Z155,Z4112,Z155,Z155⟩,(R u94 (R Z1552 u90 90) 94),(R (R Z2618 u49 49) u59 59),Z3620⟩,⟨Z541,Z1824,Z2766,Z3863⟩,⟨(R u82 Z894 82),(R u121 Z2109 121),(R u58 (R u57 Z2956 57) 58),Z3963⟩,⟨Z1195,(R u101 Z2310 101),(R u128 Z3315 128),Z4036⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4131,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1584,Z2655,Z3665⟩,⟨Z602,(R u101 Z1891 101),Z2798,Z3898⟩,⟨Z952,Z2219,(R u128 Z3096 128),Z3982⟩,⟨(R u121 Z1280 121),Z2362,Z3384,Z4055⟩⟩,⟨⟨⟨Z387,Z4147,Z387,Z387⟩,(R u128 (R u94 Z1636 94) 128),Z2677,Z3746⟩,⟨(R u71 Z739 71),(R u101 Z1937 101),Z2856,Z3928⟩,⟨(R u82 Z1012 82),Z2236,(R u128 (R u94 Z3199 94) 128),Z4001⟩,⟨Z1391,Z2401,Z3469,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 Z1529 94),(R u121 Z2529 121),Z3577⟩,⟨⟨Z509,Z4167,Z509,Z509⟩,(R Z1761 u66 66),(R (R Z2722 u49 49) u61 61),Z3825⟩,⟨Z795,Z2034,(R u121 Z2943 121),Z3951⟩,⟨(R u71 Z1165 71),Z2264,(R u128 Z3297 128),(R Z4024 u90 90)⟩⟩,⟨⟨⟨Z159,Z4117,Z159,Z159⟩,Z1557,Z2641,Z3642⟩,⟨(R Z568 u10 10),Z1843,Z2771,Z3874⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u74 Z2150 74),(R u121 Z3029 121),Z3970⟩,⟨Z1199,Z2329,Z3322,Z4041⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4135,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1591,Z2660,Z3689⟩,⟨(R Z647 u69 69),(R u101 Z1898 101),Z2808,Z3905⟩,⟨Z966,Z2223,(R u121 Z3136 121),Z3989⟩,⟨Z1358,Z2372,Z3425,Z4059⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z4151,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u101 (R u65 Z1692 65) 101),Z2682,Z3759⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),(R Z2880 u64 64),Z3933⟩,⟨Z1067,Z2241,Z3231,Z4008⟩,⟨Z1426,Z2433,Z3508,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4104,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u94 Z1536 94),Z2570,Z3596⟩,⟨Z523,Z1787,(R u101 Z2742 101),Z3829⟩,⟨(R u1 Z823 1),Z2058,(R u58 (R u57 Z2948 57) 58),Z3955⟩,⟨(R u71 Z1174 71),Z2269,(R u128 Z3303 128),(R Z4028 u90 90)⟩⟩,⟨⟨⟨Z184,Z4123,Z184,Z184⟩,Z1562,Z2645,Z3652⟩,⟨(R (R Z572 u10 10) u28 28),Z1867,Z2784,Z3880⟩,⟨Z922,Z2170,(R u121 Z3039 121),Z3974⟩,⟨Z1215,Z2340,Z3331,Z4045⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4139,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1598,Z2664,Z3708⟩,⟨(R (R Z678 u10 10) u30 30),(R u37 Z1906 37),Z2817,Z3910⟩,⟨Z980,Z2228,(R u121 Z3144 121),Z3993⟩,⟨(R (R Z1366 u28 28) u59 59),Z2379,Z3434,Z4063⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4155,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1712,Z2686,Z3763⟩,⟨Z768,(R u101 (R u71 Z1997 71) 101),(R Z2885 u64 64),Z3937⟩,⟨(R Z1100 u30 30),Z2251,(R (R Z3236 u59 59) u64 64),Z4012⟩,⟨Z1430,Z2439,Z3515,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4108,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u94 Z1546 94),Z2601,Z3616⟩,⟨Z531,Z1813,Z2754,Z3858⟩,⟨(R u82 (R u65 Z847 65) 82),(R u121 Z2096 121),(R u58 (R u57 Z2952 57) 58),Z3959⟩,⟨Z1186,(R u37 Z2291 37),(R u128 Z3307 128),(R Z4032 u90 90)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4127,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1569,Z2651,Z3658⟩,⟨Z581,(R u37 Z1875 37),Z2792,Z3884⟩,⟨Z940,(R Z2195 u59 59),(R (R (R Z3077 u28 28) u59 59) u64 64),Z3978⟩,⟨(R u121 Z1274 121),Z2345,Z3339,Z4049⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4143,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2670,Z3722⟩,⟨(R u7 Z707 7),(R u37 Z1913 37),Z2833,Z3922⟩,⟨(R (R Z996 u18 18) u28 28),Z2232,Z3158,Z3997⟩,⟨Z1375,Z2388,Z3445,Z4067⟩⟩,⟨⟨⟨(R u74 Z479 74),Z4159,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1733,Z2690,Z3787⟩,⟨Z772,Z2022,Z2908,Z3941⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2256,(R u128 Z3247 128),Z4016⟩,⟨Z1440,(R Z2460 u64 64),Z3564,Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484000 ok2484000)
