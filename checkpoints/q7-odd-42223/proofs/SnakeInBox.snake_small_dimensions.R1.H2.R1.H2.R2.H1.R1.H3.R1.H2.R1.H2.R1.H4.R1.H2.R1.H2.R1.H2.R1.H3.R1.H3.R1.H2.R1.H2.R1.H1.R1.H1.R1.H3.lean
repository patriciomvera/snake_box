import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2465584 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 127008023060679) (lf 100066027552796) (lf 141839281831940)) (node (lf 118207768879251) (lf 15101272217) (lf 118207768879251) (lf 118207768879251)) (node (lf 11342749829) (lf 16040960235) (lf 11342749829) (lf 11342749829)) (node (lf 1396149973036613654) (lf 17249067233) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 110512261243017) (lf 15906611405) (lf 102266124582956) (lf 110512261243017)) (node (lf 119307280507017) (lf 14832738461) (lf 119307280507017) (lf 119307280507017)) (node (lf 1035927981531652258) (lf 2023603) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 35738222026781) (lf 3522841) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14026940553) (lf 120960776290452) (lf 117660629778496) (lf 14026940553)) (node (lf 2214846487) (lf 8302034753247350751392) (lf 2214846487) (lf 2214846487)) (node (lf 130304812916909) (lf 16577781943) (lf 130304812916909) (lf 130304812916909)) (node (lf 69823350956091) (lf 3359063) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 10537345173) (lf 53332287348809) (lf 10537345173) (lf 10537345173)) (node (lf 53330676293657) (lf 1612345848116068390) (lf 53330676293657) (lf 53330676293657)) (node (lf 12550856883) (lf 1720445434923434046) (lf 12550856883) (lf 12550856883)) (node (lf 96718788228420168508112928) (lf 3252619) (lf 96718788228420168508112928) (lf 96718788228420168508112928)))) (node (node (node (lf 11074084997) (lf 99135754527523827993837576) (lf 123155772080156) (lf 11074084997)) (node (lf 819742003801809042) (lf 14832853203) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1417381) (lf 15906726061) (lf 1417381) (lf 1417381)) (node (lf 1107989974220161174) (lf 3195139) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 24740957921293) (lf 1761491) (lf 126455380754476) (lf 24740957921293)) (node (lf 972861642219094152) (lf 69825498701915) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 89464347826477860678582280) (lf 1859795) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4362575901) (lf 3522871) (lf 4362575901) (lf 4362575901))) (node (node (lf 10134659219) (lf 1761367) (lf 123158724870216) (lf 10134659219)) (node (lf 10805829783) (lf 15772475619) (lf 10805829783) (lf 10805829783)) (node (lf 16040452263) (lf 17181884648) (lf 16040452263) (lf 16040452263)) (node (lf 69823216705591) (lf 3490135) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 10537312389) (lf 14564384969) (lf 10537312389) (lf 10537312389)) (node (lf 123705863905425) (lf 9076870068535266164902) (lf 123705863905425) (lf 123705863905425)) (node (lf 12550824083) (lf 141304358756543) (lf 12550824083) (lf 12550824083)) (node (lf 869299194305052832) (lf 3391869) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 13221798021) (lf 8560262138234951729288) (lf 100066832859176) (lf 13221798021)) (node (lf 84626873552489231146975240) (lf 6510321755) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 56628003282983) (lf 69826438324327) (lf 56628003282983) (lf 56628003282983)) (node (lf 35737953558553) (lf 3211535) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 1302673) (lf 14564352197) (lf 109963377180726) (lf 1302673)) (node (lf 102814874558611) (lf 1008928926708973726) (lf 102814874558611) (lf 102814874558611)) (node (lf 792726454291169416) (lf 2089207) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12685107357) (lf 3440961) (lf 12685107357) (lf 12685107357))) (node (node (lf 1220629) (lf 12617996333166656798742) (lf 1753174) (lf 1220629)) (node (lf 12819095703) (lf 15637979301) (lf 12819095703) (lf 12819095703)) (node (lf 26941055115281) (lf 17114816747) (lf 26941055115281) (lf 26941055115281)) (node (lf 106115691372703) (lf 3440993) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1237015) (lf 14564384969) (lf 1237015) (lf 1237015)) (node (lf 12013838499) (lf 15638257865) (lf 12013838499) (lf 12013838499)) (node (lf 11946721428) (lf 9445881521099733975230) (lf 11946721428) (lf 11946721428)) (node (lf 1153027620096835744) (lf 3408255) (lf 1153027620096835744) (lf 1153027620096835744)))) (node (node (node (lf 40134926082057) (lf 15705260236) (lf 123156577386536) (lf 40134926082057)) (node (lf 84628054252200188107210760) (lf 123709890977949) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127005875314855) (lf 139654017663150) (lf 127005875314855) (lf 127005875314855)) (node (lf 9224227824150620029082) (lf 3211543) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 82209907429036952849055752) (lf 14832836805) (lf 1490998) (lf 82209907429036952849055752)) (node (lf 1286173) (lf 106390194929471084095537184) (lf 1286173) (lf 1286173)) (node (lf 1044931881915941000) (lf 17114783975) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12684992669) (lf 3375433) (lf 12684992669) (lf 12684992669))) (node (node (lf 10268876947) (lf 9076798002144061571222) (lf 2080894) (lf 10268876947)) (node (lf 35736342732825) (lf 129757540286628) (lf 35736342732825) (lf 35736342732825)) (node (lf 1499315) (lf 16846119099) (lf 1499315) (lf 1499315)) (node (lf 1581121) (lf 3457383) (lf 1581121) (lf 1581121))) (node (node (lf 47830836387863) (lf 1777865) (lf 47830836387863) (lf 47830836387863)) (node (lf 11342749859) (lf 1908937) (lf 11342749859) (lf 11342749859)) (node (lf 1396149973103861798) (lf 8658083937) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 13490495621) (lf 92369177608216) (lf 13490495621) (lf 13490495621))))) (node (node (node (node (lf 1335443) (lf 14362935495) (lf 102265050841116) (lf 1335443)) (node (lf 100615985504407) (lf 14564270233) (lf 100615985504407) (lf 100615985504407)) (node (lf 1384613) (lf 16846282987) (lf 1384613) (lf 1384613)) (node (lf 105015642742935) (lf 17249067201) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 756688309946753156) (lf 53331750395977) (lf 109962706092076) (lf 756688309946753156)) (node (lf 88520954912905) (lf 1008927827197264028) (lf 88520954912905) (lf 88520954912905)) (node (lf 1384489) (lf 2056419) (lf 1384489) (lf 1384489)) (node (lf 4362575931) (lf 3424553) (lf 4362575931) (lf 4362575931))) (node (node (lf 11879587985) (lf 118761350267028) (lf 126456722931776) (lf 11879587985)) (node (lf 4228128799) (lf 1892579) (lf 4228128799) (lf 4228128799)) (node (lf 11879702695) (lf 16577650871) (lf 11879702695) (lf 11879702695)) (node (lf 69823350956087) (lf 3408215) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 10268876933) (lf 53332287348761) (lf 10268876933) (lf 10268876933)) (node (lf 106113677910169) (lf 9076870068535266394310) (lf 106113677910169) (lf 106113677910169)) (node (lf 12282388643) (lf 1720445434923302974) (lf 12282388643) (lf 12282388643)) (node (lf 106115691421873) (lf 3449251) (lf 106115691421873) (lf 106115691421873)))) (node (node (node (lf 13221568645) (lf 99135754527527676485877768) (lf 126454307012636) (lf 13221568645)) (node (lf 963857191877664914) (lf 14832853147) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1351813) (lf 15906480301) (lf 1351813) (lf 1351813)) (node (lf 1107986125593821334) (lf 3260675) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 95118293082253) (lf 1794259) (lf 1409068) (lf 95118293082253)) (node (lf 972865490711134344) (lf 69825498701911) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 89464347826477860678565896) (lf 1859763) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12953559227) (lf 3277119) (lf 12953559227) (lf 12953559227))) (node (node (lf 10403111059) (lf 1540282755513507910) (lf 1638472) (lf 10403111059)) (node (lf 12819112095) (lf 15504007331) (lf 12819112095) (lf 12819112095)) (node (lf 16040583343) (lf 17181884632) (lf 16040583343) (lf 16040583343)) (node (lf 96111964126363120197550110) (lf 3539287) (lf 96111964126363120197550110) (lf 96111964126363120197550110))) (node (node (lf 10537312389) (lf 1777879) (lf 10537312389) (lf 10537312389)) (node (lf 123708011454617) (lf 1908841) (lf 123708011454617) (lf 123708011454617)) (node (lf 12684927125) (lf 140204578824415) (lf 12684927125) (lf 12684927125)) (node (lf 1153027620231151792) (lf 3416479) (lf 1153027620231151792) (lf 1153027620231151792)))) (node (node (node (lf 1122313) (lf 8560262142083443769480) (lf 105564391079976) (lf 1122313)) (node (lf 84628054144109948558278664) (lf 53332555816989) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 56628540153895) (lf 69826438291503) (lf 56628540153895) (lf 56628540153895)) (node (lf 31339772715033) (lf 3260687) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 1433745) (lf 14564352149) (lf 117659958689846) (lf 1433745)) (node (lf 120409073868947) (lf 1144037465621479582) (lf 120409073868947) (lf 120409073868947)) (node (lf 1044931881915957412) (lf 2023655) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 103916399599773) (lf 3506497) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 15944596496389) (lf 119311441649815) (lf 126458870415456) (lf 15944596496389)) (node (lf 14966579351) (lf 129757943185604) (lf 14966579351) (lf 14966579351)) (node (lf 106114751783081) (lf 17114816731) (lf 106114751783081) (lf 106114751783081)) (node (lf 140200686117047) (lf 3473761) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 30238247673875) (lf 119311441666201) (lf 30238247673875) (lf 30238247673875)) (node (lf 1351717) (lf 15638257833) (lf 1351717) (lf 1351717)) (node (lf 103366039732372) (lf 9445881521099197104318) (lf 103366039732372) (lf 103366039732372)) (node (lf 178125984538628) (lf 3441023) (lf 178125984538628) (lf 178125984538628)))) (node (node (node (lf 92919001391241) (lf 14832771277) (lf 126455112319016) (lf 92919001391241)) (node (lf 84628054252200188107194376) (lf 14832853149) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 127005875364007) (lf 2056439) (lf 127005875364007) (lf 127005875364007)) (node (lf 9224218816401005428890) (lf 3375385) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 9731940489) (lf 14564237461) (lf 105565599039546) (lf 9731940489)) (node (lf 8117288054694580748428) (lf 106390194929471083827036192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102815948431523) (lf 17114783959) (lf 102815948431523) (lf 102815948431523)) (node (lf 864795044787617948) (lf 3457353) (lf 864795044787617948) (lf 864795044787617948))) (node (node (lf 10537312403) (lf 9076770979996205891734) (lf 10537312403) (lf 10537312403)) (node (lf 53328528777241) (lf 129757942939812) (lf 53328528777241) (lf 53328528777241)) (node (lf 1532083) (lf 1711438234393477180) (lf 1532083) (lf 1532083)) (node (lf 96718788228421268288241712) (lf 3506535) (lf 96718788228421268288241712) (lf 96718788228421268288241712))) (node (node (lf 47832447000599) (lf 14564270233) (lf 47832447000599) (lf 47832447000599)) (node (lf 11611185315) (lf 1908905) (lf 11611185315) (lf 11611185315)) (node (lf 1396149973103861782) (lf 8658083905) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 1679557) (lf 1245208) (lf 1679557) (lf 1679557))))) (node (node (node (node (lf 10872832132) (lf 15436677319) (lf 109961632350236) (lf 10872832132)) (node (lf 118209782161559) (lf 1558297154291458074) (lf 118209782161559) (lf 118209782161559)) (node (lf 11342749829) (lf 1941613) (lf 11342749829) (lf 11342749829)) (node (lf 855784546461073558) (lf 17248821441) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 900803498022609028) (lf 53331750363153) (lf 117659287601196) (lf 900803498022609028)) (node (lf 720660063086346376) (lf 1826911) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 89462576903014139050622984) (lf 2056403) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738221912093) (lf 3359031) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 14027202705) (lf 120960373522580) (lf 1572928) (lf 14027202705)) (node (lf 6375612447) (lf 1925347) (lf 6375612447) (lf 6375612447)) (node (lf 12819226795) (lf 17248887001) (lf 12819226795) (lf 12819226795)) (node (lf 69823350956079) (lf 3424599) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 10268876933) (lf 48934106505241) (lf 10268876933) (lf 10268876933)) (node (lf 106113677893785) (lf 9076870068535266394278) (lf 106113677893785) (lf 106113677893785)) (node (lf 12282388627) (lf 141304358985967) (lf 12282388627) (lf 12282388627)) (node (lf 141300197744829) (lf 3219847) (lf 141300197744829) (lf 141300197744829)))) (node (node (node (lf 11074183301) (lf 128106595131529) (lf 1277980) (lf 11074183301)) (node (lf 963870386419851410) (lf 16846151899) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1368103) (lf 130307833036972) (lf 1368103) (lf 1368103)) (node (lf 1107989974220062870) (lf 3449251) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 112711552966797) (lf 1728659) (lf 102266795671606) (lf 112711552966797)) (node (lf 972865490711117960) (lf 69825498701855) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 92919941079177) (lf 1728691) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557187741) (lf 3375425) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 12013723795) (lf 1540282755513507862) (lf 123159664394326) (lf 12013723795)) (node (lf 10671579287) (lf 15638225093) (lf 10671579287) (lf 10671579287)) (node (lf 26941189365801) (lf 16510681304) (lf 26941189365801) (lf 26941189365801)) (node (lf 106115691405495) (lf 3391835) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1286293) (lf 14564384921) (lf 1286293) (lf 1286293)) (node (lf 2617548835) (lf 57731273269289) (lf 2617548835) (lf 2617548835)) (node (lf 12617924772) (lf 9445881521099734106334) (lf 12617924772) (lf 12617924772)) (node (lf 1153027620231151776) (lf 3359103) (lf 1153027620231151776) (lf 1153027620231151776)))) (node (node (node (lf 22541666164741) (lf 181426532859980) (lf 109962437656616) (lf 22541666164741)) (node (lf 84628054252200188107210772) (lf 6510321741) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 100616656707747) (lf 140203773485287) (lf 100616656707747) (lf 100616656707747)) (node (lf 35737953443865) (lf 3490065) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 1433759) (lf 14832787605) (lf 123157516910646) (lf 1433759)) (node (lf 981871590655615122) (lf 1843297) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1044928033423917192) (lf 2023639) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12953559213) (lf 3522881) (lf 12953559213) (lf 12953559213))) (node (node (lf 1243008891726479364) (lf 9076798002144061571270) (lf 1835104) (lf 1243008891726479364)) (node (lf 14966841503) (lf 129757943185572) (lf 14966841503) (lf 14966841503)) (node (lf 106114751733905) (lf 17114816699) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200551866551) (lf 3490145) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 47830433718291) (lf 1843417) (lf 47830433718291) (lf 47830433718291)) (node (lf 24741763391523) (lf 15638257865) (lf 24741763391523) (lf 24741763391523)) (node (lf 12617810068) (lf 9445881518900173848766) (lf 12617810068) (lf 12617810068)) (node (lf 13758963909) (lf 3506559) (lf 13758963909) (lf 13758963909)))) (node (node (node (lf 110511187435657) (lf 14832738501) (lf 1376296) (lf 110511187435657)) (node (lf 84122774184073) (lf 15101304989) (lf 84122774184073) (lf 84122774184073)) (node (lf 819750800968704162) (lf 2023651) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1548349) (lf 3424537) (lf 1548349) (lf 1548349))) (node (node (lf 10805715081) (lf 14832672917) (lf 1523770) (lf 10805715081)) (node (lf 8117414157133615939732) (lf 106390194929469984315408416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 17114783927) (lf 129205167038635) (lf 129205167038635)) (node (lf 1564735) (lf 3195211) (lf 1564735) (lf 1564735))) (node (node (lf 1220755) (lf 9076798002144061472918) (lf 1220755) (lf 1220755)) (node (lf 53328528777233) (lf 1892455) (lf 53328528777233) (lf 53328528777233)) (node (lf 1466531) (lf 2089087) (lf 1466531) (lf 1466531)) (node (lf 96718788228421268288241696) (lf 3285391) (lf 96718788228421268288241696) (lf 96718788228421268288241696))) (node (node (lf 10256777044239291965458) (lf 1777817) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1351843) (lf 15638012073) (lf 1351843) (lf 1351843)) (node (lf 1396146674501730326) (lf 70927023611969) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1613957) (lf 92369446043676) (lf 1613957) (lf 1613957))))) (node (node (node (node (lf 10000343173) (lf 15436792007) (lf 117658213859356) (lf 10000343173)) (node (lf 118209782145171) (lf 14967087323) (lf 118209782145171) (lf 118209782145171)) (node (lf 11611185285) (lf 7315742765) (lf 11611185285) (lf 11611185285)) (node (lf 1107989974220161190) (lf 141304291655872) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 900812294115631236) (lf 123159329734800) (lf 123156845821996) (lf 900812294115631236)) (node (lf 972865490711134356) (lf 53332690034775) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 89464347826474012186542088) (lf 2056371) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4362575917) (lf 3424567) (lf 4362575917) (lf 4362575917))) (node (node (lf 1543675923) (lf 120960776175764) (lf 117661166649416) (lf 1543675923)) (node (lf 6375596055) (lf 1859747) (lf 6375596055) (lf 6375596055)) (node (lf 12819226791) (lf 140753999036632) (lf 12819226791) (lf 12819226791)) (node (lf 69823350956063) (lf 3473751) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 1253525) (lf 53332287234073) (lf 1253525) (lf 1253525)) (node (lf 106113677861009) (lf 9076843046387410583718) (lf 106113677861009) (lf 106113677861009)) (node (lf 12550824099) (lf 141304358887615) (lf 12550824099) (lf 12550824099)) (node (lf 141300197744817) (lf 3375485) (lf 141300197744817) (lf 141300197744817)))) (node (node (node (lf 13221666949) (lf 8560262142083443769540) (lf 94569274638376) (lf 13221666949)) (node (lf 1253401) (lf 1810525) (lf 1253401) (lf 1253401)) (node (lf 30239321546787) (lf 1957999) (lf 30239321546787) (lf 30239321546787)) (node (lf 35737953558569) (lf 3547567) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 148437157003280) (lf 14430134419) (lf 105565330604086) (lf 148437157003280)) (node (lf 50031738724379) (lf 140202833862871) (lf 50031738724379) (lf 50031738724379)) (node (lf 97318121824393) (lf 1126035161941164210) (lf 97318121824393) (lf 97318121824393)) (node (lf 12685107373) (lf 3408193) (lf 12685107373) (lf 12685107373))) (node (node (lf 7748434236364146507923) (lf 1540279456911376406) (lf 126458199326806) (lf 7748434236364146507923)) (node (lf 12819095707) (lf 15235326117) (lf 12819095707) (lf 12819095707)) (node (lf 35737416605737) (lf 17181769944) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115691372719) (lf 3375457) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1220741) (lf 15101272279) (lf 1220741) (lf 1220741)) (node (lf 11208532131) (lf 1908967) (lf 11208532131) (lf 11208532131)) (node (lf 12617924756) (lf 9445881521099734106302) (lf 12617924756) (lf 12617924756)) (node (lf 1153027620231053472) (lf 3383707) (lf 1153027620231053472) (lf 1153027620231053472)))) (node (node (node (lf 40134926016521) (lf 1925339) (lf 117659019165736) (lf 40134926016521)) (node (lf 84628054252196339615170568) (lf 6510321693) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 100617059377319) (lf 131407344877742) (lf 100617059377319) (lf 100617059377319)) (node (lf 9224227824150620029098) (lf 3277077) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 11678236816) (lf 14161584277) (lf 126456051843126) (lf 11678236816)) (node (lf 981886983952621714) (lf 106390194929471084095537232) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1044931881915957384) (lf 2023607) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12953559197) (lf 3227973) (lf 12953559197) (lf 12953559197))) (node (node (lf 10268876947) (lf 8191327264458147414166) (lf 1884262) (lf 10268876947)) (node (lf 1318945) (lf 127558517031076) (lf 1318945) (lf 1318945)) (node (lf 864788446912544912) (lf 16846250171) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140200551833775) (lf 3514795) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 30238650343447) (lf 15101272217) (lf 30238650343447) (lf 30238650343447)) (node (lf 24741763391493) (lf 15638257833) (lf 24741763391493) (lf 24741763391493)) (node (lf 34638441930775) (lf 2105473) (lf 34638441930775) (lf 34638441930775)) (node (lf 1646789) (lf 3539327) (lf 1646789) (lf 1646789)))) (node (node (node (lf 110512261177481) (lf 15906480325) (lf 100067101294636) (lf 110512261177481)) (node (lf 88520954929289) (lf 123709890863261) (lf 88520954929289) (lf 88520954929289)) (node (lf 1035923583082487970) (lf 2023635) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 35738222026797) (lf 3490073) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 11879456905) (lf 120960776290500) (lf 109964048269376) (lf 11879456905)) (node (lf 8117414155484147122316) (lf 141302345490653) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1417261) (lf 16577781975) (lf 1417261) (lf 1417261)) (node (lf 35738356244535) (lf 3244363) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 10537345173) (lf 1777753) (lf 10537345173) (lf 10537345173)) (node (lf 53330676293661) (lf 1612349146718330950) (lf 53330676293661) (lf 53330676293661)) (node (lf 1466515) (lf 1720445434923434078) (lf 1466515) (lf 1466515)) (node (lf 96718788228421268019740704) (lf 3482023) (lf 96718788228421268019740704) (lf 96718788228421268019740704))) (node (node (lf 100615582834835) (lf 15101272265) (lf 100615582834835) (lf 100615582834835)) (node (lf 11611218085) (lf 7449976939) (lf 11611218085) (lf 11611218085)) (node (lf 11437260579666835849238) (lf 8657838145) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 56630687899719) (lf 94568469331996) (lf 56630687899719) (lf 56630687899719))))))
set_option maxRecDepth 65536 in
private def p2465584 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae222dc1f7047d 0x12149c293054e 0x404002445d80ae 0x86222fc0f90203) (w 0xed2230c35106a6 0xf941c843b5871e 0x118e000802f0712 0xe92232c3e30761)) (q (w 0x9f41a5446787de 0xfa61f583e888d3 0xda235c2970571 0x5ca236c0e301ce) (w 0x8b4120446f80da 0x8a412a405980b2 0x11ce1f783ac88e3 0xf1223ac22b065d))) (q (q (w 0x11e61f9847787c6 0xba4164814b0631 0x56408c818705ce 0xb261f183a68297) (w 0x59400243a787e6 0x3f4085800482cb 0x11f615582b888f7 0x57c23fc15d0009)) (q (w 0x120e0ac81888903 0xfb2242c00d0009 0xe3c1d4448787de 0xd8423983ec8753) (w 0x57c02e816e87db 0x1226114825a88e7 0x11860fd8461065d 0x90a245c27d0699)))) (q (q (q (w 0xf52246c34505a2 0xbbc1a443d587ae 0xa74120448f8666 0xca411882d6853b) (w 0x12461bf81dc8463 0x61c0c580d10115 0xe441f283bc8927 0xe6a1c8c02f042a)) (q (w 0xe9604a83a507de 0xef619a826b0695 0x1256033832102dd 0xd3a24bc487079d) (w 0xbbc1a3449985f6 0xcdc1a5449b8666 0x13e116804e893b 0xd3224fc15b02d9))) (q (q (w 0x15c0b744a185f2 0x117412144a382be 0xf42252c329058e 0x8ac120438d871a) (w 0x129e0ae816c87a3 0xda07cc0f902d9 0x73c0c244a982a6 0x12b606580368957)) (q (w 0x12ac0e783210319 0xdba255c117031b 0xb5a257c1d3067a 0xcd410344b183ee) (w 0x8b412144b38666 0x12de08c8134896b 0xd320a2c145006d 0x3bc09c44b9866e))))) (q (q (q (q (w 0x117c0b644bb826e 0x12fe02d816e897b 0x6640cd80cb0289 0x51615583628197) (w 0x6220b2c16302c9 0xb1c16a4199867a 0xb4e0fb82d28983 0xe22261c1c902f5)) (q (w 0x194121438987ca 0x1316041803687cb 0x41608281fd05ad 0xb0c0fb82f105ad) (w 0x10e021803685e3 0x7ba24fc1ab093d 0xf02263c0e702aa 0x44c0bc43c187de))) (q (q (w 0x1326042818a87df 0xe7a265c4650739 0x33405b439f87ae 0x3360cf81da816f) (w 0x61a0cfc0f70255 0x27c09844cd822a 0x133e17982d4813f 0x26a268c2810695)) (q (w 0xbe41a344d38032 0x134e06d84d289ab 0x2da26bc0850311 0x3640ee404b8096) (w 0x8561df8214816f 0xe8a05bc1a1016d 0x4ac0ef83bf88ca 0x1196084817283bf)))) (q (q (q (w 0x4aa1d1c3e30745 0x1240b744d9877e 0x137617a834689b7 0x137e1d882c907dd) (w 0xe82270c06d02dd 0xf8c1ce438f871e 0xe8613384d2873b 0x5ea1f1c1b502d9)) (q (w 0x454249417b80f6 0x1dc039846289a7 0xbf4010821080e7 0xcb412140778506) (w 0x5640c244e382e2 0x139e196817289cb 0x4b40b844e98486 0x51c256412d830a))) (q (q (w 0x82a0c2c18b0312 0xc7c11f44ad844a 0x26426581e089d7 0x13be1c3834a89db) (w 0x5ce0ad81af02e5 0x92241c3370905 0x28e01e80070146 0xae41c6c38d0789)) (q (w 0xede1f083b6878b 0x92a1f0c37906c5 0xa9412c42a7854e 0xc6c1b944f180e2) (w 0x214055431b86ea 0x5560aa84a886e7 0x73e0e881cf006d 0x86e10e821b041d)))))) (q (q (q (q (q (w 0xa26144828704a9 0xe4a009c0130151 0xc7c12e437587ba 0x44c093425784ae) (w 0x41c4839884bb 0xbe1ba802e8713 0xe2000c38b0001 0xf341424039872a)) (q (w 0xdd61ef83ba850b 0xf221c5c3df07b1 0xf5c01c439387ae 0xa161f582848073) (w 0x52a000c3dd0001 0x2cc002414b8682 0x2cc0b4819a8167 0x912059c359000a))) (q (q (w 0x59c0cd4395865a 0x2ce14583590166 0xcba027c169009d 0xcfc1024399858a) (w 0xe212bc25704b2 0x113a014c029044a 0x49a01cc333066a 0x332087c10f01ea)) (q (w 0x57c25f40cd829e 0x5b21e4c0050777 0x121e6c15d01f6 0xf6603483d780b6) (w 0xaa615482ad0721 0xaa21eec27109a9 0xc62154c2250446 0xf7e17182e70292)))) (q (q (q (w 0x5b21f5c1450865 0xbbc16a44a982b2 0x3bc08f44bf8586 0x1022279c18b028e) (w 0x22a27ac0e101b2 0x62c06884f78092 0x1c404b40d1830e 0x4340b8818b00a2)) (q (w 0x564095812901e6 0x13e619b8348812f 0xd3227dc1c1016d 0xd3227ec2f904e2) (w 0x79426d44ff85ea 0x5640c3818b0926 0x136e13f84fe83cb 0xd8a27fc30f05c9))) (q (q (w 0x1f2061c0c3018a 0x5640b7407d8712 0xe260e080cc818b 0x6860d080df03b9) (w 0x4a2280c0e103b9 0xb62076c12b01da 0x540cf412b858e 0x1402d83fe802b)) (q (w 0x5b4085810901fa 0x6620cfc159018a 0x129c002419983a6 0x140e0ba805b00d2) (w 0x141620481b9084d 0xf8a283c1b70819 0x31c15c43e38212 0xb0c22b40c18182))))) (q (q (q (q (w 0xf5e1eb840a818f 0xf5a284c15902e1 0x13f2034c40b00d2 0x9fc25c43d7866a) (w 0x9bc1a344fd85f2 0x52408e4347866a 0xccc17382e3023b 0x4240dc84a88a17)) (q (w 0x43407981248a1b 0x1c4028818b0a12 0x143e0ac80990136 0xf221afc2ab06bd) (w 0x100c281810701f6 0x6740d381a90842 0x108619482428807 0x118a288c1f705ae))) (q (q (w 0x120a03ac07900ea 0x13c415c407989e6 0x2561cf83d5012a 0x3fc0ad81af02d9) (w 0x118e1be8500873f 0x13c60a3814906dd 0x13ce19a826b08e1 0x100a280c2fd0699)) (q (w 0x7f400244038346 0x145619682408a27 0x144a26cc4d903c1 0x5c4271815f02ba) (w 0x144e1c3849a89c7 0xf4a28bc3bf0251 0xc841a443d386ea 0x146608182fb02e2)))) (q (q (q (w 0xb6c18e823b0699 0x57426942db85aa 0x146e13a834a89a7 0x17428ec06f0009) (w 0x1176031845c8a3f 0xb7c1ed83930495 0xccc13c84dc85bf 0xccc17b834887b7)) (q (w 0xeb41e0824c89bb 0xf92126c26308c6 0x2c05441f983f2 0x8fa032c0650486) (w 0x9c410245218452 0x1240444523840e 0x22612d825501a6 0x942292c1a703b5))) (q (q (w 0x138a23cc36308f2 0x92a293c0670212 0x14404a4529871a 0xbdc1744095851e) (w 0x11ae06d846a85d3 0x36003800d0269 0x14ae0ee84cb0131 0xd321f0c48707c1)) (q (w 0x14be17e852d84f2 0x11a2298c2fb0691 0xe0c2344533866e 0xbbc1a645358662) (w 0xc7c12145378666 0x39403080a68a73 0x14f617d834c8a77 0xd2a29fc1b90a05))))))) (q (q (q (q (q (q (w 0x2422a0c3310706 0x139c14e409180a2 0x150e0dc84e780da 0x95a14ec06d0539) (w 0xa1c159425780e2 0x2240698241050f 0x9ac19a84f30912 0x125c15c45458452)) (q (w 0xe3c1fb454786c6 0xe3e07081450132 0xafe04482bf0481 0x5f61e583a902f9) (w 0x1ec13281ff049e 0x3f408583c88797 0xd3a1e4c1b70a06 0xc441c84503870a))) (q (q (w 0xbdc17e82048a93 0x3841bf81e08a97 0x8a413582408a9b 0x1546135834c8a9f) (w 0x2141a1826d0911 0x11be0dc846e8aa7 0x26a253c0fd094d 0xb7a2aac01904ce)) (q (w 0xb7e0ff82610556 0x155e19982f70699 0xe1a008c0110009 0xbdc0a5820309b6) (w 0x4640c5808709ba 0x7540dd455982b2 0x5bc0f280ff0ab2 0x124043807f0a12)))) (q (q (q (w 0x5640c3818b09ba 0x117c25b40498232 0xbdc1a684930142 0x21e08c81590316) (w 0x94c17483670295 0x62c0c38049010e 0xd3426e811902b2 0xfc09a404985ee)) (q (w 0x1c05540878266 0x9c0554119814e 0x3840ca85548157 0x7561be81448297) (w 0xfec0f2c1910871 0xbf412f834d066e 0x6060e4818084a7 0x140c22a826308a1))) (q (q (w 0xcd41fd844504be 0xbf412f8253069a 0xba613c834e84a7 0xa5c06d81c90a8d) (w 0x6dc0d5840d087a 0x114422a82ab02da 0xba41bb83850872 0xc8412982fd088a)) (q (w 0xcdc0f28335066e 0xba6198845884a7 0xe9c0a2425384a6 0xd9e03d81c90302) (w 0x1162129c2530a5d 0x94c1fd44b78706 0x48625d812084a7 0x94a26ec3850889))))) (q (q (q (q (w 0x12dc22242538206 0x15560db80c48a07 0xd8207cc15d01f1 0x9122acc1c50626) (w 0x1ae082806b0652 0x12266c1630999 0x9ac02e806f09a6 0x10e40ac810302e2)) (q (w 0xd341ae85030322 0x75c0c3455b8662 0x21c0ab41d7822e 0x16c0b841338266) (w 0xbec2ad415782be 0xa8414d82188ab7 0x4140fe806b058a 0x14c42ad83fa80d7))) (q (q (w 0xe34128455b8662 0x6cc05880be871b 0x6ce00184d2817f 0x1112269c3350aa1) (w 0xb5a2a8c4390322 0x40c28c831d0476 0x146617d84990a62 0x21e04380250269)) (q (w 0xf2a09ac30506b5 0x7dc121455d8226 0x4f609e819a8abf 0x12c618e82f90961) (w 0x29a01ec03d004d 0xf7206bc07101ae 0x137422a43dd866a 0x136e19984da8ac3)))) (q (q (q (w 0x15720ebc33d03ad 0x374014455d8326 0x376155824c8053 0x122126c3370a1d) (w 0x6c05240498682 0x7dc13d84208a1f 0x43427f442185a6 0xaac130854689ff)) (q (w 0xeb22a3c29701be 0x10e21f0c46307c2 0xa041a745638386 0xe560fe83948acb) (w 0x5e22b3c15b02dd 0x5c25641798392 0xfae1f58434895b 0x11ba2b4c30b0431))) (q (q (w 0x1ec23c456b81f6 0xfe415581ff06f2 0x105420b84110836 0xc242b443f98832) (w 0x15a60b3856a88f3 0x80a2b5c55d0895 0x15522b6c4d30a5a 0x44c0bf455580da)) (q (w 0x15360a7854c8adf 0x6822b8c10902e5 0xd0c26b41a1837e 0x15ce0e183e089af) (w 0x42c2bac22d0009 0x138c246857781fa 0x1236033827d0916 0x1520f4c0e503d1)))))) (q (q (q (q (q (w 0x92a000c001072e 0xccc245405583fe 0x5840c542f785ee 0x116e134845a872f) (w 0x4de0208045026d 0x86222dc22908b5 0xb1c197457986a2 0x15f60fd82188af7)) (q (w 0xb5a2bfc22f065d 0xe622c0c3530afa 0x7401b458386a2 0x16161c08454803b) (w 0x105a1f2c1fd07c9 0x122c3c441032a 0x162e07d8589820e 0x1092031c0630009))) (q (q (w 0x163600281a7020e 0xffa2c7c30107bd 0x76c0ee814f01be 0x109a2c8c19d035e) (w 0xf041254593829e 0x165607780048497 0x122cbc3890849 0x12d608580fd096a)) (q (w 0x5c22ccc33709dd 0x1676033859b8206 0x9f42cc459f82b2 0x70c0e0842c8b43) (w 0x168e23383ee885b 0xb9c17180ef0239 0x16960a78524823b 0x17e02f81b10acd)))) (q (q (q (w 0x169e0ce85670805 0x76a2d4c10902d9 0x13ba2d5c14f034a 0x4f410c45ad866a) (w 0x33209ec1690162 0xe9c1b140cd87da 0x33c05a416982f2 0x8641ab813c816b)) (q (w 0x37c0d481dc819f 0x4f617c82d281bf 0x2d60cb80b50335 0x119c15583ad0b2d) (w 0xdf408983ef02d2 0x1694293841e832f 0x16b41f583f7076a 0x66e1be805f085a))) (q (q (w 0x10a2169c27d0b59 0x65e0e181970a26 0x6e4270832109dd 0x169402f843d032e) (w 0x16840cd81c305a6 0x13ba0cbc27d06fa 0x121c0a283ef0072 0x70c0cb83ad08ce)) (q (w 0xdf413e85a10336 0x65e2c885668073 0xea426180d703b9 0x65c1fb843d0806) (w 0x37c2038067028a 0x113a06bc1c306fa 0x121c0a283ef0a6e 0x16b406b83ad08ce))))) (q (q (q (q (w 0x168401c84390386 0x10e201cc37d04fa 0xe62d08039031e 0x107206bc31f09dd) (w 0x98402a40398072 0x96c069828681bf 0x90c0fb820509e6 0xfba0cbc3350a9e)) (q (w 0xde40a283f70752 0x1c40be82508337 0x17c151828b009e 0x44c0cd81c90876) (w 0x37a027c2ab00ce 0xb8202fc3f50726 0x5dc12883c70716 0x7fc027805f028a))) (q (q (w 0x14155826105da 0x138c07e8441087e 0x44c1f2819703ee 0x90410e85a1085e) (w 0xde422180d70486 0xe4209827d00ce 0xe622a827d0a26 0xcc0228121026d)) (q (w 0xe1c28c4045844e 0x84c0fa8044809f 0x8601082fd00ee 0x11623980f90201) (w 0x166a03bc38708d1 0x19c03b80d78642 0xcac0b840778072 0x7dc25a84e88203)))) (q (q (q (w 0x1de03b84588243 0x12e209bc2c505a9 0x15a41ec417785fa 0x16a20bec3fd081e) (w 0x6c42704197835e 0x6e607e84c08337 0x121c0bc84ff06c1 0x14dc22b417988ce)) (q (w 0x8762ab84568427 0x2b2143c2810a6d 0x63c20e428b8036 0x65420e418f8872) (w 0x3600680868547 0x65c1ff81b1033d 0x9fc25042c582c2 0x3141dd848485a7))) (q (q (w 0x6c4062c4a9094e 0x66e0ad819a85fb 0xa6614c829f019d 0xac0658359019d) (w 0xa6405f80bd005a 0x5cc08380050162 0xb62b480690057 0x4a2015c3d90055)) (q (w 0x5f40b940698032 0x15a401540b1881e 0x10f4206815b0362 0x69c0d181a90856) (w 0x102c01684288057 0x41c0b9402d82b6 0x2fe19b84d0817b 0x412065c4cb09f5)))))))) (q (q (q (q (q (q (q (w 0x40c043800d0202 0x11e416a400d85f6 0x33e1a184c8810f 0x1592058c1090161) (w 0x12cc2b64101870a 0x6c6073850e82fb 0x7e20a2c3790289 0x7240b441f984f6)) (q (w 0xa66131838e82d3 0x151a0cbc15b032d 0xdf414c429f86f2 0x123c14383868533) (w 0xcae26f8388850f 0xe41fd848d017d 0xfec091835d03b2 0x167c20e4039866e))) (q (q (w 0x11fa01cc3fb0072 0xbec035817102ae 0x4c092406b8206 0x5c42b780f300e2) (w 0xec40ad84670746 0xcac292843d075a 0x4e089837b029e 0x10e400985270855)) (q (w 0x9f401c8563031e 0x4e1fd80670246 0x764009828708ad 0x14f2009c3fb06ba) (w 0x9f4033841d01ae 0x8fa009c3fb0026 0xd5c1ac80398afa 0xb3419740bf864a)))) (q (q (q (w 0x32c04d40d7847e 0x14240d78051087a 0x26e00980d90952 0x32e0e1807b0531) (w 0x1132092c0ff0a7d 0xf820abc26704ca 0x1414062418f8556 0x8b42c440c58812)) (q (w 0x7741df8126850f 0x120c0c581bd021a 0x1032093c33702b2 0x1ec06e418b853a) (w 0x6442b940dd8386 0x106420b84110556 0x124c03785948323 0x6742d384a908e6))) (q (q (w 0xf4c1054299866e 0xa441e2420b8576 0x8b42c64291854e 0x101c2b4846f053a) (w 0x1002153c15b084a 0xa7215dc15b09c2 0x10142b4846f050e 0x32a143c15b0846)) (q (w 0x100420284090032 0xeb40ee40cb832a 0xcae0cd840c859b 0x7821abc2fd0811) (w 0x10ac06c814f0a2e 0x7860cb837b0656 0x7841bec0190895 0xa9427941e18026))))) (q (q (q (q (w 0xe740488508871f 0x53c0ef83b101e6 0x10ac00c80d90b56 0x1c40de844b0656) (w 0x7840868397030e 0x12e40cb82eb083a 0xcdc151816106f6 0x67a048c01304ea)) (q (w 0x2440ce81a70352 0x168c06c82cc8123 0x1144114818b033f 0x10e408981c30796) (w 0x9d41bd844b08ae 0x2c420741df83ca 0x77e0ef841c8163 0x8dc11e80bf065d))) (q (q (w 0x56c084857105ae 0x8a412b817e817f 0xb8c1728203021a 0xd8c1b082a5061e) (w 0x76c1d68467090e 0x10e421581c3029e 0xb0c05f81e506f6 0x107413a833305de)) (q (w 0x8a40c541db83be 0x77e13a855d054e 0x139c11482030239 0xb0c05f83ff053a) (w 0x2fe13a833305de 0x2fc01681df0161 0x67413a82bb050e 0x2440ed81a70352)))) (q (q (q (w 0x13cc228402d8026 0xd8c04b82a504ca 0x121c1ce83a30032 0xe241d683b10896) (w 0xcdc0e0837b029e 0x1142048c195040a 0x64279809b04ca 0x121c1b1844b054a)) (q (w 0x4c0ca80b7075a 0x424206837b0382 0x4c048842b0a1a 0x81425c82eb087a) (w 0xb413a841d0a6e 0x5a41c784508123 0x10e422581130aba 0x115c1bd820503ca))) (q (q (w 0x10340848542812f 0xeb42d284fb0856 0xbbc161843902f2 0x9d41bd80970666) (w 0x24420e81e50382 0xb6009802d087a 0x1ec06c83a502fd 0x114420681c304ca)) (q (w 0x14403684390896 0x56c086817109a6 0x1544047800d0206 0x76413a82fb0972) (w 0xa940b484388123 0x28c01280410582 0x140dd81410976 0xc8416b816d047a)))))) (q (q (q (q (q (w 0x17403682db063a 0x434271853d00de 0x1544047800d0206 0x10f413a82fb0972) (w 0x4c0ec802d0122 0xafc1a3402586f6 0x9d4114833509e6 0x13d41be84ec805b)) (q (w 0x11aa02ec19506f6 0xaac0ff8071071a 0x62420a84190836 0xdec0ec81950b0e) (w 0x25e0a7805c8123 0x120c0cb8071084e 0x1c4241409b8832 0x92c1cd405d80ba))) (q (q (w 0x6404c82ab03fe 0x112c0388429084a 0x1740a78483032e 0x11aa051c4f5037a) (w 0x106c15581ff0a52 0x26c0518415082e 0xcdc1bd81a90122 0x172048c1bd02c2)) (q (w 0xff414c82c5029e 0x97c047809100bb 0xbf40de816104d6 0x105414f84188123) (w 0x28e0ec81950b0e 0x640cb85930499 0x156415440b18892 0xaf4227844705fe)))) (q (q (q (w 0x6a414b814506b6 0xdec243836106c6 0x2dc0588418816f 0xfa41ce83a307aa) (w 0xeb41d783b10766 0xdec0d480a303ba 0xa640ca818e8163 0xd5c05bc3fd080e)) (q (w 0x97c04784f50162 0xbf4048826b02c2 0xd7c24b846a8123 0x1c404b40b18556) (w 0x105c0cb8483084a 0x2e40d4809b0162 0x23c02e409786f6 0xbf40b0826b04be))) (q (q (w 0x9ac12f81bd012e 0x28c1f681dc80bb 0x25e1bd80d90352 0xd5c17e808f016d) (w 0xb8c187805d012e 0x80c04882ef0586 0x1760b0833704d6 0xb7c11182250a91)) (q (w 0x7fc17682910416 0xd642be40918556 0xb5c04dc301065e 0xb8c08e84bf0462) (w 0x10dc19982ef0586 0x56c00c80e10122 0x10442188433086a 0xdec0e181c7038a))))) (q (q (q (q (w 0x28e12f826b0406 0x113421a855d08a5 0x9ac22840b18892 0x56c0368464816f) (w 0xea4065817b083e 0xfdc0ce81a70352 0x2dc15581d507c2 0x28c13581e50162)) (q (w 0x59c04d40b780ba 0x142c16a82d70462 0xbbc16182e3023a 0x2dc1fc409b8666) (w 0x26c12f808f0146 0x176135820300ba 0x142403880f3024d 0xbb400c80510a56))) (q (q (w 0xe7422784470296 0x118c1f083b10556 0x7041bd845501c2 0x31204dc1950346) (w 0x118a051c1c1019a 0x6540e080a307da 0xb0c171830f012e 0x80c1bd809b05de)) (q (w 0x107419b81a30382 0x10cc1f7844e812f 0xf841d682ab08ce 0x68c0e080b108c6) (w 0x4742c784be8137 0xccc17782c305c6 0x25c0f281910136 0x80c02e843d0346)))) (q (q (q (w 0x4c1ae825f04d6 0x98c223405d804a 0x25e0ab844902ae 0x26e1ae81d90b31) (w 0x10dc00c80e10121 0x10442188433086a 0xdec0e181c7038a 0x5ec21c4091812e)) (q (w 0x11440ea83f70752 0x2441fc80b103ca 0x7642898097011e 0x812048c09b06ba) (w 0x26c04885450a26 0x174047835d03b2 0x142202ec0250026 0x13a048c1030a3e))) (q (q (w 0x9402e81d906ba 0x13e0d98090804b 0x94c151405d866e 0x25e0128013011e) (w 0x26e28081030961 0xb4a051c4b105a5 0x7dc051816b0a72 0x4a051c02504fe)) (q (w 0xe1c1ee40b18546 0x2e60518454816f 0x2fe13c82f90971 0x2fc21c80dd08a1) (w 0x2c40ce80130172 0xd740ec80b7004a 0x26a051c0250146 0x26e01280a304f2))))))) (q (q (q (q (q (q (w 0xd40a384f70905 0x28e19b815901a2 0x104090806f0045 0xbe40fb8211041e) (w 0x9404d8279040e 0x136c058c013011e 0xe1c1ed40b9804a 0xd740ec80b90162)) (q (w 0x1c28840b1804a 0x83c02080230012 0x10aa003c1f70422 0x13f4012400981f6) (w 0x62c0e1819e8047 0x107411484570872 0x25c138837b0046 0x8e00980250162))) (q (q (w 0xbd410084b90059 0x9c4009808f0046 0x4e01580250162 0x2c41ae81d9016d) (w 0x862009c013004a 0xbe4003402383ea 0xb1c28f400784f2 0x140419084bc8057)) (q (w 0x9e4009809b08e6 0x98c23e4013804a 0xb62c28458804b 0x61a04bc1950a99) (w 0xe041a5409b8292 0xdfc22a40b188aa 0x28e051811e816f 0x3b4094811100e9)))) (q (q (q (w 0x2e623c82d880eb 0x161405fc51b08a9 0x146a062c35d05d2 0x32e1ae82e90702) (w 0x3360df819b0879 0xe62035c06d00d5 0x7f42be83510902 0x8a42a782430536)) (q (w 0xba4035841704d6 0x119c0bd806d06ba 0xdfc0d381dd075a 0x31421580cd01c2) (w 0x4541ec406b8872 0x40c0eb85090266 0x1ac0ec82fb02b2 0xc8c2c0406b883a))) (q (q (w 0xcbc0158170819b 0x5d206cc35502b6 0x3640dd80f90a3e 0xba4081834d0462) (w 0xbec03581d906ba 0x1334048406b883a 0xb62048c4f306d2 0x3fc28440d98afa)) (q (w 0x3ce1cf806a81bb 0xd74174826b0a79 0x119c0bd845081f3 0x10e40df81dd075a) (w 0x49405b84f50806 0x3cc21e80f90196 0x152c04840b780d6 0xd7417483bd09a6))))) (q (q (q (q (w 0x6cc28f80dc8123 0x1ac04780b70122 0x4da035c35d05d2 0x1ac20e40918612) (w 0x2de070849080d7 0x1da065c159030d 0x2b203bc0e908da 0x86206ec06704ee)) (q (w 0xa6c19e81590b06 0x42c28440e98542 0x3f428440f3800a 0x3a4116806d01e6) (w 0x3ce0a7841c81d3 0x4411684610489 0x5c407480fd059e 0x3e619e815900da))) (q (q (w 0x5c407c85770489 0x3a6036815901d2 0x14f207cc26b0a41 0x28c06840fb866a) (w 0x942051c159066e 0xf3c23540d18556 0x1a6176806881fb 0x167203cc15900f1)) (q (w 0x5dc01040ff8642 0x1232010c2f704fa 0x17c0a24111866a 0x115c08884510556) (w 0x1584225853508b2 0x17e13e853703b2 0x19c12182d109c5 0x17c234834f063e)))) (q (q (q (w 0x834121405f84fa 0x40418f806701ba 0x11542b0851b01d6 0x1206ec27d03b2) (w 0x128c19680f103f2 0x3ae033817502de 0xd6c18282f90841 0x51414b83f107d2)) (q (w 0x6740db840d06f2 0x19c06e853508b2 0xf5c228805f01d6 0x464055405f80be) (w 0x8bc040825a8157 0x37616184ce8103 0x4aa05cc3290171 0x156c03540eb88f2))) (q (q (w 0xba41c1837081e3 0x8ac11b80b88203 0x7b40e881548173 0x14740ba411183e2) (w 0x486239858b079a 0x7a2092c48d08d1 0xdca093c1ad039a 0x15ac21c412984e6)) (q (w 0x4ae1fd841d08a2 0x115a099c01904b9 0xb741024137891e 0x55e16e82068283) (w 0x115a0b0c2e308ad 0xb7418b416985ce 0x47e16e811e82d7 0x115a0bcc2f508ad)))))) (q (q (q (q (q (w 0xbcc22b417f8682 0x63e19984568317 0x115a0c8c33f08ad 0xbbc22b41978672) (w 0x67e16584568337 0x115a0d6c31508ad 0x126c22b411b8236 0x6de17884568367)) (q (w 0x115a0ddc4bf08ad 0xf7c22b41c18a16 0x71616e85228387 0x115a024c04908ad) (w 0xb74051411d823a 0x37606e84568147 0x10f203cc2dd00f1 0xd140e141c78356))) (q (q (w 0xab406182b88387 0x31c0cd82d68187 0x74602f83fa839b 0x6461148191065d) (w 0xc09d85690169 0x50c06480428007 0xd9c21e404383da 0x40c006849f021a)) (q (w 0x10e422883fb0256 0x12540e481c6816b 0x2d4047812503a2 0xddc0ec84b70ac2) (w 0x157403540b58872 0x4941fd812b0ab6 0x1114009845905d2 0x11442258439016a)))) (q (q (q (w 0x2d61e0824e80d7 0x120c03880990736 0x1c403c85088193 0xe740a5809900a2) (w 0x3240de80b70762 0x3a427a840d0352 0x65422c83810b0a 0x99419b81ff0026)) (q (w 0x14620e801908a2 0xaac12580fd0819 0x111428185610aaa 0xfec02e826500a2) (w 0x7fc0358337024a 0x9241bb844b08a2 0xfec03d843880a3 0x14413c802102ee))) (q (q (w 0x1222010c24902ae 0xcd413584d30a96 0xd2c26e802080a3 0x14410e845103b2) (w 0x3fc1fd405d80e2 0x17419b843900f6 0x176038805108a2 0x14422880210091)) (q (w 0x10e427c855500e2 0x1c4028845100f6 0x9f413a83fb05f6 0x9ac07d402180ba) (w 0x14604184e48093 0x7ba02ec1e702aa 0x48c078406b839e 0x1ee11d817080f3))))) (q (q (q (q (w 0x266116847b0461 0xcb40ae80110485 0x19c13e816f02ea 0xba429840b78946) (w 0x3a614184a08193 0x11b40e7812d0149 0x3c60ac84ab0362 0x12aa073c0e70515)) (q (w 0x27e2368117013e 0x129205ec06f0179 0xaf207dc1f704f6 0x115207ec223052a) (w 0x9d422a40ff84fe 0x4b613784548247 0x11520a1c38508a9 0xabc22a41758502))) (q (q (w 0x6a615a82b082ef 0x89a0dec2b50565 0xad41c341c7856a 0xce019807683ab) (w 0x1e203bc35d0201 0x69c04b4079811e 0x4061768132812f 0xd2a099c3830385)) (q (w 0xd320e1c335025a 0x47a0bcc18f02f2 0xedc10a40ef81de 0x13940b1811e83af) (w 0x5340a88072823f 0x404034810f01ee 0xd3a034c1130032 0x1fc078407381fe)))) (q (q (q (w 0xcc0c2405780ae 0x15fa019c129010a 0x54c23640f182be 0x8e011814081ff) (w 0x4c404f801b00d5 0x43e02b845e8203 0x4e2007c00f02c9 0x20c0508155068a)) (q (w 0x11740d840a18906 0x6c09881150306 0x28605081cf03ce 0x73c272809d02e1) (w 0x56402e81310036 0x39c26280a680bb 0x15c002409d88da 0x11b40508119022a))) (q (q (w 0x18a073c05d022e 0x28404e807f022a 0x17602e811701ce 0xda03fc0ff013d) (w 0xde0418183098e 0x4040aa81e300a1 0x14602e807f0222 0x14408b805d006d)) (q (w 0x6c097806a806f 0x6e028807f00ba 0x29408a805700c5 0x1fc02880370036) (w 0x5d4058401b821e 0x1460098458806f 0x12bc18d83530351 0x35400e405783a6))))))))) (q (q (q (q (q (q (q (w 0x135c0678033028e 0x504032825902ca 0x9b42a983430452 0x26c0b5401d810a) (w 0x1dc18d832706a2 0x48c24e403383a6 0x18e13c817880bb 0x15ea032c2f90a59)) (q (w 0x10c0f5406b82c6 0xdbc06a81a88087 0x59c197407786da 0x8a4046407f858e) (w 0xf40544083845a 0x4b4238403d814e 0x2360eb81f2810b 0xc407180d30155))) (q (q (w 0x34c08f81988137 0x22a01ac1d3006a 0x13c40c68187009a 0xd40d4821702d6) (w 0xcc40e9803306d6 0xc040b0404d8706 0x2760da81208117 0x147c09d80b30005)) (q (w 0x6bc0b980bd06aa 0x274222400382b6 0x1e424683fa813f 0x28604f801305d2) (w 0x1ae035835301d5 0x14fa050c0a10839 0x4941fd40a58212 0x29e04f801305d2)))) (q (q (q (w 0xebc0dd83e90269 0x68c0df81a109be 0x8d4035851e8153 0x2a421c8509047a) (w 0xba4001843d051e 0x29c0ca840d0026 0x4241bb80a1014a 0x1112001c42b013e)) (q (w 0x27e22c806b8026 0x3ea050c1090855 0x1262052c32903f2 0xfcc0a281430246) (w 0x72402484510592 0x94c086800c814f 0x17c053817b0302 0x114401081c903a2))) (q (q (w 0x140c064400d8092 0x13a006c1d9001a 0x3421c83370036 0x6ac022400d8092) (w 0x36006843d093e 0xfec19882fb0915 0x34222809f00f2 0x6e19e8458801b)) (q (w 0x10aa010c1070855 0x4fc18640458616 0x13e1f1842a8093 0x10aa02fc0870855) (w 0x2e421540878122 0x27604e842a8123 0x29e10f8221047d 0x27a008c0090021))))) (q (q (q (q (w 0xba405f409f8286 0x27404f84450026 0xc120409f818a 0x2ae03381708153) (w 0x21c2be80cd08e9 0x67c043c1cd0336 0x4c174815d0012 0xba406380868163)) (q (w 0xe52043c0a10026 0x21c0af800500de 0x8e40d940878162 0x21c00180a1039a) (w 0x2840b84087813e 0xd4c23a40b18056 0x8a418080768167 0x1142bc832f0432))) (q (q (w 0xba405880b3013e 0x28406c40458026 0x2c4059832f06a2 0x116022801305d2) (w 0x8cc27880ef02e1 0xc94234849d0926 0x135203bc229045a 0x3403b812b04f2)) (q (w 0x21c23480450452 0x4aa022c01305d2 0x1de0438157000e 0xcbc04483510045) (w 0x8a42a7826b01f2 0xc04380770166 0xba4058809f008a 0xa5c20640238026)))) (q (q (q (w 0x28c004805e80ef 0xe41a2857d048a 0xc043832f06a2 0x2cc011809f008a) (w 0x17e00982e90162 0x2601080090ae9 0x17c00480910a11 0xd4401c40098046)) (q (w 0x24114826b065e 0x11400180b10166 0x3404f801305d2 0x16400882468013) (w 0x24033827d0156 0x2604f80450006 0x19c234827d0151 0xc1ca4011813e))) (q (q (w 0x57c002806f013e 0x4aa001c00902ba 0x9ac13c83fb00f2 0xcb40088159010e) (w 0xd2c004801305d2 0x14400982e90006 0x1072001c09d088a 0xddc1de4009801a)) (q (w 0x11142a084588023 0x15a010c37906fe 0x4ac019804d006a 0x11a422c8137001a) (w 0x44010827905d2 0xde41bf844506ee 0x8603d82d68023 0x4dc099808b0375)))))) (q (q (q (q (q (w 0x8e0c780c70426 0xce25981c50699 0x15ea01ac331006d 0x50c0e1403782ba) (w 0x91c030840c8073 0x12a022c28f052e 0xec04180bb024e 0x8340138031007e)) (q (w 0xf44005831f0916 0x39429d80ad0482 0xa3c022807700c2 0x72c08982e08017) (w 0xbc14283ab015e 0xadc06182230722 0xe2c1e783f3095a 0xf1c1e0847706ea))) (q (q (w 0x7fc13082ab0786 0xbb416f83110626 0x4c1308055004f 0xbe00482ab0022) (w 0x83c1088041038d 0x4f417c831f014e 0xbc22580e9014a 0x19c01e402f8426)) (q (w 0x7fc01380d100e2 0x7f40fb844b04c2 0x55c1e4840d005e 0x114400481d10426) (w 0x4422c8013011e 0x2e0ea800d0016 0x10f40de835900fd 0x2040e4809b000a)))) (q (q (q (w 0x740a0843909e6 0x74410983d707ca 0x8a419a808f08b2 0x2e0ea800d0016) (w 0x72421e81ab016d 0x11140e8801d8872 0x4c047800b0a66 0x14cc00e400b88b2)) (q (w 0x23c222856103a2 0x9f422c800b0026 0x2c14185408017 0x8a4134855e8027) (w 0x9e0ff80b4803b 0x112a017c06d0819 0x5dc22c403185da 0x32c02181888077))) (q (q (w 0x14d4005403d82b2 0x2e01a800a807f 0x8a006c00d0255 0xbb403440238336) (w 0x10619d8458806b 0x1162021c35108b1 0x65c22c404586a6 0x1361b284588097)) (q (w 0x1162028c1d308b1 0xd7418c4055835a 0x1661ae81bc80af 0x6e202dc05b0819) (w 0x7040a480570602 0x66c0c7816902c2 0x34c02c405f818e 0x7c0e3405984b6))))) (q (q (q (q (w 0x82200fc211041e 0xa2030c1ff04ca 0x86200bc01702a2 0x212014c0450086) (w 0x3201dc03b0082 0xc8403281cd04d6 0x7f4121810b02b2 0x147c047815f000a)) (q (w 0xf2021c32d02ba 0x95201ec0510036 0x166144804580b2 0x3e28a800f0a41) (w 0x2033c14300b9 0xa40c84001808e 0x7ec02a804880d3 0x40c06e82d702c2))) (q (q (w 0x12e02580c70316 0x6dc10181fb00d1 0x62c081804b05ae 0x62c0828481018e) (w 0xc0c02b404b818e 0x31c0b481610236 0x42c16b405582fe 0x40c02f405783fa)) (q (w 0x4dc0be84b70046 0xdc00240238336 0x584101822901e2 0x7ec02483010052) (w 0x31c02b81cd0376 0x8c001806b00c6 0x472002c18f0336 0x1ac025800502fa)))) (q (q (q (w 0x66c06380030046 0x1540264005831e 0x2640be832f02c2 0x1425c815909f2) (w 0x16063819b031e 0x5bc0b6805b08f5 0xd22011c1590a0e 0x1ca014c2e9096e)) (q (w 0x86c27540378286 0x7dc17c801f0a5e 0xbe4019800704f2 0xda009c013000a) (w 0x252009c01305f2 0x116c00e804104d2 0x224120401d8452 0xcd4114826b00b2))) (q (q (w 0xa3400780d6803f 0x9ac269804500b2 0x3e19b84f30452 0x1415583c101bd) (w 0xde009844a8067 0x64c1e5801f08a1 0x50421c811307f6 0x1401b80090026)) (q (w 0xe4006401f807e 0x2c00f80050026 0x32005c4b7003e 0x140058013077a) (w 0x7e011800b807e 0x11440128033079d 0x7c14b801101b6 0x504007803707f6))))))) (q (q (q (q (w 0xfc002800b0026 0x14c183808c801f 0x18407e829306b6 0xee41e783e70126) (w 0xef422880270736 0x13c1fd80db0032 0x564028818900e2 0x2401482eb0036)) (q (w 0x440ce849d04be 0x12dc01e8507052e 0x1401b800b001e 0x19c005400f807e) (w 0x3e222800b801e 0x1f2008c00b00d5 0xd40608075008e 0xe8c1ea80170742))) (q (q (w 0xecc07a80f7073a 0x25c27684d90762 0x694070837f052e 0x640078003029e) (w 0x3b40004013800a 0x112c00c814b09da 0x54070839d034e 0x65404b83b10746)) (q (w 0x3cc1bf8003001e 0x166c00480310006 0xbc032800f0086 0x6002801105d2) (w 0xbec2cd802b0041 0x4417481030a7a 0x1c00e8156802b 0xdfc0ca80e10022)))) (q (q (w 0x5400480970766 0x14001800f0086 0xc4009844a8007 0x240ca80010006) (w 0x192000c005001e 0x112c001c01105d2 0x61fd800104ce 0x1740a0803b0019)) (w 0x4008802d0006 0xba40924001800a 0x5800100d6 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2465584 : (runProg 5 (evenMask 217) (s2465584,get4 s2465584 0) p2465584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h56 h58 h90 h92 h120 h122 h126
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have u60 := (R u62 (R u58 (R u57 Z2947 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2951 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2952 57) 58) 62)
  have u106 := (R (R (R Z4136 u42 42) u56 56) u120 120)
  have u114 := (R (R (R Z4154 u50 50) u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2465584 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1799,Z3963,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z523,(R u124 Z2268 124),Z523,Z523⟩,⟨(R u90 Z904 90),(R u101 Z2729 101),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z1367 u25 25) u59 59),(R u124 Z3296 124),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨Z187,(R u101 Z1939 101),Z4001,Z187⟩,⟨Z581,(R u106 Z2373 106),Z581,Z581⟩,⟨(R Z969 u67 67),(R u121 Z2938 121),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1503,Z3439,Z1503,Z1503⟩⟩,⟨⟨(R u71 Z367 71),(R (R u106 Z2166 106) u122 122),Z4071,(R u71 Z367 71)⟩,⟨(R u7 Z710 7),Z2483,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1117,(R u121 Z3040 121),Z1117,Z1117⟩,⟨Z1557,Z3716,Z1557,Z1557⟩⟩,⟨⟨(R u106 Z479 106),Z2228,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z777,(R (R Z2618 u49 49) u59 59),Z777,Z777⟩,⟨(R u121 Z1274 121),(R (R Z3233 u59 59) u61 61),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1632,Z3854,Z1632,Z1632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1842,Z3973,(R u65 Z64 65)⟩,⟨(R Z540 u67 67),(R u101 Z2307 101),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u114 (R u90 Z908 90) 114),(R u114 Z2786 114),(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨(R Z1390 u92 92),Z3319,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z261,(R u121 (R u106 Z2093 106) 121),Z4012,Z261⟩,⟨(R Z596 u92 92),Z2385,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z995,(R u121 Z2942 121),Z995,Z995⟩,⟨(R u62 Z1516 62),Z3579,(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩,⟨⟨(R u65 Z415 65),Z2170,Z4107,(R u65 Z415 65)⟩,⟨(R u71 Z736 71),(R u121 Z2525 121),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z1174 71),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1566,Z3722,Z1566,Z1566⟩⟩,⟨⟨(R u90 Z483 90),(R u106 Z2251 106),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z802,Z2645,Z802,Z802⟩,⟨(R u121 Z1280 121),Z3247,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1653 u92 92),Z3874,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1868,Z3982,(R u65 Z71 65)⟩,⟨Z567,(R u62 Z2332 62),Z567,Z567⟩,⟨Z924,Z2817,Z924,Z924⟩,⟨Z1400,Z3384,Z1400,Z1400⟩⟩,⟨⟨(R u71 Z320 71),(R u106 Z2145 106),Z4038,(R u71 Z320 71)⟩,⟨Z631,(R Z2430 u103 103),Z631,Z631⟩,⟨(R Z1017 u92 92),(R u124 (R u121 Z3026 121) 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u90 Z1532 90),Z3616,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨Z440,(R Z2195 u59 59),(R (R Z4143 u56 56) u120 120),Z440⟩,⟨(R u71 Z748 71),(R u114 Z2583 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1194,(R u121 Z3142 121),Z1194,Z1194⟩,⟨Z1585,Z3760,Z1585,Z1585⟩⟩,⟨⟨Z493,(R u124 Z2257 124),Z493,Z493⟩,⟨(R u65 Z845 65),(R u114 Z2676 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z3260,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R Z1658 u92 92),Z3882,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩⟩,⟨⟨⟨Z161,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3992,Z161⟩,⟨Z571,Z2359,Z571,Z571⟩,⟨Z952,(R (R Z2856 u103 103) u120 120),Z952,Z952⟩,⟨Z1496,Z3424,Z1496,Z1496⟩⟩,⟨⟨Z360,(R u106 Z2154 106),(R (R Z4046 u56 56) u120 120),Z360⟩,⟨Z652,Z2458,Z652,Z652⟩,⟨(R Z1022 u92 92),(R u121 Z3036 121),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u90 Z1543 90),Z3652,(R u90 Z1543 90),(R u90 Z1543 90)⟩⟩,⟨⟨(R u106 Z470 106),Z2219,(R (R Z4164 u56 56) u120 120),(R u106 Z470 106)⟩,⟨Z770,(R (R u114 Z2592 114) u122 122),Z770,Z770⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u121 Z3150 121),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1606,Z3789,Z1606,Z1606⟩⟩,⟨⟨Z500,(R u124 (R u106 Z2263 106) 124),Z500,Z500⟩,⟨(R u90 Z892 90),(R u124 (R u114 Z2687 114) 124),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R (R Z1363 u25 25) u59 59),(R u62 Z3267 62),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨(R u106 Z1753 106),Z3940,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3964,(R u65 Z31 65)⟩,⟨Z525,(R u124 Z2269 124),Z525,Z525⟩,⟨(R u114 (R u90 Z905 90) 114),(R u101 Z2740 101),(R u114 (R u90 Z905 90) 114),(R u114 (R u90 Z905 90) 114)⟩,⟨Z1384,(R u124 Z3297 124),Z1384,Z1384⟩⟩,⟨⟨(R Z188 u67 67),Z2022,Z4005,(R Z188 u67 67)⟩,⟨Z583,(R Z2379 u126 126),Z583,Z583⟩,⟨Z970,(R u121 Z2939 121),Z970,Z970⟩,⟨(R u62 Z1504 62),Z3510,(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R u106 Z2167 106) u122 122),Z4074,(R u71 Z368 71)⟩,⟨(R u7 Z713 7),(R u121 (R u114 Z2516 114) 121),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z1161 71),(R u121 Z3041 121),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1560,Z3718,Z1560,Z1560⟩⟩,⟨⟨(R u90 Z480 90),Z2230,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z790,Z2641,Z790,Z790⟩,⟨(R u121 Z1276 121),(R (R Z3234 u59 59) u61 61),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1634,Z3861,Z1634,Z1634⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1843,Z3975,(R u65 Z65 65)⟩,⟨(R Z541 u67 67),(R u101 Z2311 101),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u114 (R u90 Z910 90) 114),(R u114 Z2798 114),(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨(R Z1391 u92 92),Z3323,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z287,(R u121 (R u106 Z2096 106) 121),(R (R Z4013 u56 56) u120 120),Z287⟩,⟨(R Z597 u92 92),Z2388,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z996,(R u121 Z2943 121),Z996,Z996⟩,⟨(R u90 Z1527 90),Z3610,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z2191 u41 41) u59 59),(R (R Z4110 u56 56) u120 120),(R u65 Z424 65)⟩,⟨(R u71 Z739 71),(R u121 Z2529 121),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z1175 71),(R u124 (R (R Z3101 u92 92) u122 122) 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1574,Z3724,Z1574,Z1574⟩⟩,⟨⟨(R u106 Z484 106),(R u124 (R u106 Z2252 106) 124),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z803,Z2647,Z803,Z803⟩,⟨(R u90 Z1331 90),Z3251,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z1654 u92 92),Z3875,(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩⟩,⟨⟨⟨Z141,Z1869,Z3984,Z141⟩,⟨Z568,Z2333,Z568,Z568⟩,⟨Z926,Z2824,Z926,Z926⟩,⟨Z1402,Z3386,Z1402,Z1402⟩⟩,⟨⟨(R u71 Z321 71),(R u106 Z2147 106),Z4042,(R u71 Z321 71)⟩,⟨Z644,(R Z2432 u103 103),Z644,Z644⟩,⟨(R Z1018 u92 92),(R u124 (R u121 Z3027 121) 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1534,Z3618,Z1534,Z1534⟩⟩,⟨⟨Z451,Z2205,Z4148,Z451⟩,⟨(R u71 Z749 71),(R (R u114 Z2588 114) u122 122),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1213,(R u121 Z3143 121),Z1213,Z1213⟩,⟨Z1586,Z3761,Z1586,Z1586⟩⟩,⟨⟨Z496,Z2258,Z496,Z496⟩,⟨Z864,(R u114 Z2677 114),Z864,Z864⟩,⟨(R (R u90 Z1339 90) u122 122),Z3261,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R (R (R Z1737 u33 33) u42 42) u50 50),Z3883,(R (R (R Z1737 u33 33) u42 42) u50 50),(R (R (R Z1737 u33 33) u42 42) u50 50)⟩⟩⟩,⟨⟨⟨Z184,(R u101 Z1933 101),Z3994,Z184⟩,⟨Z572,(R u106 Z2362 106),Z572,Z572⟩,⟨Z961,(R u121 Z2935 121),Z961,Z961⟩,⟨Z1498,Z3432,Z1498,Z1498⟩⟩,⟨⟨(R u71 Z361 71),(R u106 Z2158 106),Z4050,(R u71 Z361 71)⟩,⟨Z700,Z2460,Z700,Z700⟩,⟨Z1054,(R u121 Z3037 121),Z1054,Z1054⟩,⟨(R Z1550 u126 126),Z3656,(R Z1550 u126 126),(R Z1550 u126 126)⟩⟩,⟨⟨(R u90 Z472 90),Z2220,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z771,(R (R u114 Z2593 114) u122 122),Z771,Z771⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u62 (R Z3182 u61 61) 62),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1628,Z3791,Z1628,Z1628⟩⟩,⟨⟨Z503,(R u106 Z2264 106),Z503,Z503⟩,⟨(R u90 Z895 90),(R u124 (R u114 Z2688 114) 124),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1364 u25 25) u59 59),(R u62 Z3268 62),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨(R u114 (R u106 Z1755 106) 114),(R (R Z3956 u56 56) u120 120),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3968,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z529,(R (R Z2299 u41 41) u61 61),Z529,Z529⟩,⟨(R u114 Z906 114),Z2753,(R u114 Z906 114),(R u114 Z906 114)⟩,⟨(R Z1388 u92 92),(R u124 Z3309 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R Z189 u67 67),Z2029,Z4009,(R Z189 u67 67)⟩,⟨(R Z593 u92 92),Z2382,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z991,(R u121 Z2940 121),Z991,Z991⟩,⟨Z1514,Z3572,Z1514,Z1514⟩⟩,⟨⟨(R u71 Z370 71),(R (R u106 Z2168 106) u122 122),(R (R Z4075 u56 56) u120 120),(R u71 Z370 71)⟩,⟨(R u7 Z714 7),(R u121 (R u114 Z2519 114) 121),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z1169 71),(R u124 Z3095 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1562,Z3719,Z1562,Z1562⟩⟩,⟨⟨(R u106 Z481 106),Z2232,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z796,Z2642,Z796,Z796⟩,⟨(R u121 Z1277 121),Z3239,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1636,Z3868,Z1636,Z1636⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1860,(R (R Z3976 u56 56) u120 120),(R u65 Z69 65)⟩,⟨(R Z545 u67 67),(R u101 Z2316 101),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z917,(R (R Z2803 u120 120) u126 126),Z917,Z917⟩,⟨(R Z1392 u92 92),Z3333,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨Z293,(R u121 (R u106 Z2100 106) 121),Z4034,Z293⟩,⟨(R Z598 u92 92),Z2392,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z999,(R u121 Z2944 121),Z999,Z999⟩,⟨Z1529,Z3614,Z1529,Z1529⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z2193 u41 41) u59 59),Z4140,(R u65 Z427 65)⟩,⟨(R u71 Z742 71),(R u114 Z2570 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1183,(R u124 (R (R Z3102 u92 92) u122 122) 124),Z1183,Z1183⟩,⟨Z1580,Z3735,Z1580,Z1580⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R u106 Z2253 106),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨(R u1 Z814 1),Z2657,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z3258,(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R Z1655 u92 92),Z3880,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩⟩,⟨⟨⟨Z155,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3987,Z155⟩,⟨Z569,(R u62 Z2343 62),Z569,Z569⟩,⟨Z945,Z2843,Z945,Z945⟩,⟨Z1411,Z3397,Z1411,Z1411⟩⟩,⟨⟨(R u71 Z330 71),(R u106 Z2150 106),Z4043,(R u71 Z330 71)⟩,⟨(R Z647 u69 69),Z2435,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1020 u92 92),(R u124 (R u121 Z3028 121) 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u90 Z1537 90),Z3619,(R u90 Z1537 90),(R u90 Z1537 90)⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z2217,(R (R Z4149 u56 56) u120 120),(R (R Z465 u26 26) u42 42)⟩,⟨(R u71 Z751 71),(R (R u114 Z2589 114) u122 122),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1225,(R u121 Z3144 121),Z1225,Z1225⟩,⟨Z1592,Z3762,Z1592,Z1592⟩⟩,⟨⟨Z497,(R u124 (R u106 Z2261 106) 124),Z497,Z497⟩,⟨Z865,(R u124 Z2681 124),Z865,Z865⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z3262,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R u106 Z1749 106),Z3885,(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩⟩,⟨⟨⟨Z185,(R u101 Z1936 101),(R (R Z3995 u56 56) u120 120),Z185⟩,⟨Z574,(R u106 Z2368 106),Z574,Z574⟩,⟨(R Z964 u67 67),(R u121 Z2936 121),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1500,Z3434,Z1500,Z1500⟩⟩,⟨⟨(R u71 Z365 71),(R u106 Z2161 106),(R (R Z4061 u56 56) u120 120),(R u71 Z365 71)⟩,⟨Z701,Z2461,Z701,Z701⟩,⟨Z1058,(R u121 Z3038 121),Z1058,Z1058⟩,⟨Z1553,Z3663,Z1553,Z1553⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z2221,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z773,Z2594,Z773,Z773⟩,⟨(R u121 (R u90 Z1270 90) 121),Z3211,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1629,Z3823,Z1629,Z1629⟩⟩,⟨⟨(R Z519 u3 3),(R u124 (R u106 Z2265 106) 124),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u114 (R u90 Z899 90) 114),(R u124 Z2693 124),(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨(R (R Z1365 u25 25) u59 59),Z3274,(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨(R u114 (R u106 Z1758 106) 114),Z3960,(R u114 (R u106 Z1758 106) 114),(R u114 (R u106 Z1758 106) 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3972,(R u65 Z63 65)⟩,⟨Z535,(R u101 Z2304 101),Z535,Z535⟩,⟨(R u90 Z907 90),(R u62 Z2762 62),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1389 u92 92),(R (R Z3314 u120 120) u126 126),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z2061 u103 103) u120 120),Z4010,(R Z190 u67 67)⟩,⟨(R Z595 u92 92),Z2383,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z994,(R u121 Z2941 121),Z994,Z994⟩,⟨(R u62 Z1515 62),Z3575,(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R u106 Z2169 106) u122 122),Z4106,(R u1 Z389 1)⟩,⟨(R u7 Z723 7),(R u121 (R u114 Z2523 114) 121),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z1172 71),(R u124 (R Z3099 u122 122) 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1563,Z3721,Z1563,Z1563⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z2241,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z801,Z2644,Z801,Z801⟩,⟨(R u121 Z1279 121),Z3246,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1641,Z3873,Z1641,Z1641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1865,Z3980,(R u65 Z70 65)⟩,⟨Z546,Z2329,Z546,Z546⟩,⟨Z919,Z2806,Z919,Z919⟩,⟨Z1399,Z3339,Z1399,Z1399⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z2106 121),Z4035,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z609,Z2414,Z609,Z609⟩,⟨Z1002,(R (R u121 Z2945 121) u122 122),Z1002,Z1002⟩,⟨(R u90 Z1531 90),Z3615,(R u90 Z1531 90),(R u90 Z1531 90)⟩⟩,⟨⟨Z436,(R (R Z2194 u41 41) u59 59),Z4142,Z436⟩,⟨(R u71 Z745 71),(R u114 Z2577 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1193,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z1193,Z1193⟩,⟨Z1584,Z3758,Z1584,Z1584⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R u124 Z2255 124),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R u65 Z840 65),(R u124 (R u114 Z2675 114) 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z3259,(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R Z1657 u92 92),Z3881,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩⟩,⟨⟨⟨Z160,(R u101 Z1901 101),Z3991,Z160⟩,⟨Z570,(R u62 Z2345 62),Z570,Z570⟩,⟨Z948,(R (R Z2855 u103 103) u120 120),Z948,Z948⟩,⟨Z1495,Z3417,Z1495,Z1495⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u106 Z2152 106),Z4045,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z651 u69 69),Z2456,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1021 u92 92),(R u124 (R u121 Z3029 121) 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u90 Z1538 90),Z3635,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨(R u90 Z469 90),Z2218,(R (R Z4158 u56 56) u120 120),(R u90 Z469 90)⟩,⟨Z758,(R (R u114 Z2591 114) u122 122),Z758,Z758⟩,⟨(R Z1232 u120 120),(R u121 Z3149 121),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1597,Z3763,Z1597,Z1597⟩⟩,⟨⟨Z499,(R u106 Z2262 106),Z499,Z499⟩,⟨Z876,(R u124 Z2682 124),Z876,Z876⟩,⟨Z1347,Z3264,Z1347,Z1347⟩,⟨(R u114 (R u106 Z1752 106) 114),Z3886,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩⟩⟩,⟨⟨⟨Z186,(R u101 Z1937 101),Z4000,Z186⟩,⟨Z577,Z2370,Z577,Z577⟩,⟨(R Z966 u67 67),(R u121 Z2937 121),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1502,Z3437,Z1502,Z1502⟩⟩,⟨⟨(R u71 Z366 71),(R (R u106 Z2164 106) u122 122),Z4067,(R u71 Z366 71)⟩,⟨Z703,Z2464,Z703,Z703⟩,⟨Z1076,(R u121 Z3039 121),Z1076,Z1076⟩,⟨Z1554,Z3665,Z1554,Z1554⟩⟩,⟨⟨(R u90 Z478 90),Z2223,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z774,(R (R Z2615 u49 49) u59 59),Z774,Z774⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z3232 u59 59) u61 61),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1631,Z3830,Z1631,Z1631⟩⟩,⟨⟨Z522,(R u124 Z2266 124),Z522,Z522⟩,⟨(R u90 Z901 90),(R u37 Z2703 37),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1366 u59 59),(R u62 Z3280 62),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1773,Z3961,Z1773,Z1773⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2465584 ok2465584)
