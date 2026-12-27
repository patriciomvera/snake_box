import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2481076 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454307012636) (lf 155653) (lf 155653)) (lf 125905692565667) (lf 179227241136199) (lf 9076870068535266394310)) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (lf 96218878664867) (lf 1008921229187940496) (lf 17114718443)) (node (lf 1253401) (lf 11879686289) (lf 119311441764553) (lf 16577781975)) (node (lf 35736342749213) (lf 103916399665309) (lf 140202833862871) (lf 3244337))) (node (node (node (lf 1155205) (lf 102266661453876) (lf 1155205) (lf 1155205)) (lf 56627600613411) (lf 114912455598217) (lf 7047028777)) (node (lf 1812127763) (lf 59926672416805) (lf 51132995625029) (lf 15906513073)) (node (lf 50031738724379) (lf 32988906012708) (lf 6376087579) (lf 572024230805094494)) (node (lf 123705863954589) (lf 17114341535) (lf 123710025179345) (lf 3260747))) (node (node (node (lf 92918464454789) (lf 109963645616186) (lf 92918464454789) (lf 92918464454789)) (lf 127005338427555) (lf 5436448837) (lf 7449960491)) (node (lf 12147957893) (lf 7449468967) (lf 4353854988144777773126) (lf 811059)) (node (lf 270233571774644236) (lf 531454995955236886) (lf 53332555767885) (lf 3187075)) (node (lf 2617548835) (lf 4362567712) (lf 6913024035) (lf 3277151))) (node (node (node (lf 95118293082253) (lf 117661166649416) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277372936) (lf 15906480269) (lf 15906726117)) (node (lf 47832447000599) (lf 26941055115281) (lf 6510288983) (lf 16443416757)) (node (lf 6375612447) (lf 35738222026797) (lf 995415378645057692) (lf 3293455)) (node (lf 29140078370853) (lf 55531042021381) (lf 130307497681093) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 15436792007) (lf 9076870068535266164902)) (node (node (lf 5436219409) (lf 1867876) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 5704933395) (lf 17114718383)) (node (lf 396334361072549896) (lf 12953460881) (lf 119311441666201) (lf 8523833451)) (node (lf 18143888220177) (lf 106115557073053) (lf 122610245099679) (lf 3277117))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 8560226109437932765320) (lf 15638257865)) (node (lf 1237139) (lf 103915460010125) (lf 50583239802948) (lf 1071986469257216176)) (node (lf 102815008792731) (lf 4026966052) (lf 14832853203) (lf 69826908110942)) (node (lf 88521223381137) (lf 17114292399) (lf 123709890896033) (lf 3211601))) (node (node (node (lf 92919001391241) (lf 125356808634426) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487970) (lf 7315497029) (lf 16846266603)) (node (lf 14295474309) (lf 1450159) (lf 9076798002144061571270) (lf 2056437)) (node (lf 88521223397517) (lf 67624059232283) (lf 12839366271999406604316) (lf 3260675)) (node (lf 15235063971) (lf 12953559217) (lf 15369789603) (lf 3342701))) (node (node (node (lf 112711552966797) (lf 1638472) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957412) (lf 44535388905489) (lf 15906676909)) (node (lf 10256777031044749778962) (lf 11215908654132681342992) (lf 5973401625) (lf 974951)) (node (lf 423355959239458838) (lf 33539064438813) (lf 69825498701911) (lf 3277079)) (node (lf 55528894308389) (lf 125907840344261) (lf 8707908163813707907236) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 44535120437257) (lf 57731273498697)) (node (lf 10805715081) (lf 1053937981860438178) (lf 14430150867) (lf 17248936173)) (node (lf 14563877015) (lf 3557187603) (lf 123709622395033) (lf 8255135803)) (node (lf 53330676293661) (lf 12953542839) (lf 1144036915530088606) (lf 3227973))) (node (node (node (lf 40134925950981) (lf 105565330604086) (lf 40134925950981) (lf 40134925950981)) (lf 10847144912193109418018) (lf 876621) (lf 15638241449)) (node (lf 12147957907) (lf 8707655931444491223180) (lf 14295916741) (lf 1007735)) (node (lf 120409073885339) (lf 134153036538020) (lf 16846151899) (lf 17114718431)) (node (lf 123705863938193) (lf 864793395251757214) (lf 9445746397716005126304) (lf 3277139))) (node (node (node (lf 756688309946753156) (lf 109964048269376) (lf 756688309946753156) (lf 756688309946753156)) (lf 26940786663461) (lf 14832771277) (lf 16040943787)) (node (lf 954862087250788484) (lf 1433767) (lf 9076798002144061472918) (lf 2023651)) (node (lf 121508719730843) (lf 549472143847800858) (lf 121510733455517) (lf 3178761)) (node (lf 1017906985415508131) (lf 1153027620096835744) (lf 1053968771944571042) (lf 3285391))) (node (node (node (lf 253969) (lf 126458065109076) (lf 253969) (lf 253969)) (lf 1044931881915941000) (lf 1513262256791060496) (lf 1957999)) (node (lf 100615985504407) (lf 106114751783081) (lf 5973385289) (lf 8523800663)) (node (lf 10671579287) (lf 33538661785629) (lf 69825364451359) (lf 3326235)) (node (lf 55528357404677) (lf 125908377182341) (lf 1892455) (lf 94568469331996)))) (node (node (node (node (lf 306264566675865605) (lf 102266124582956) (lf 306264566675865605) (lf 306264566675865605)) (lf 6641602578041397330052) (lf 3837319128084159954952) (lf 57731273269289)) (node (lf 14027071633) (lf 33538393350187) (lf 14430134419) (lf 16040927441)) (node (lf 972865490711134344) (lf 3959840803) (lf 1794139) (lf 16846250171)) (node (lf 53330676293649) (lf 12953510063) (lf 436900847076180000) (lf 3342663))) (node (node (node (lf 40134926082057) (lf 125356540198966) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 1925325) (lf 1925227)) (node (lf 14295670931) (lf 1433647) (lf 9003002018649834406084) (lf 1007715)) (node (lf 1286173) (lf 64874877435942) (lf 1810525) (lf 141304358772929)) (node (lf 123708011454617) (lf 1581121) (lf 6913040483) (lf 3277149))) (node (node (node (lf 24740957921293) (lf 125357211287616) (lf 24740957921293) (lf 24740957921293)) (lf 57727649128487) (lf 15906480325) (lf 59930565189677)) (node (lf 30238247673875) (lf 26941189365801) (lf 48934106603593) (lf 1859795)) (node (lf 14832607389) (lf 12550758555) (lf 121510330736797) (lf 3162383)) (node (lf 55528088969251) (lf 55531042054213) (lf 486445941139456036) (lf 3187075))) (node (node (node (lf 1433759) (lf 125358687682646) (lf 1433759) (lf 1433759)) (lf 32438613270563) (lf 15101206729) (lf 69826438291503)) (node (lf 118209782210711) (lf 97318390276241) (lf 53332287234073) (lf 7986667575)) (node (lf 14966579351) (lf 106115557187765) (lf 12913288357382577635358) (lf 3227943)) (node (lf 95119098552483) (lf 1630279) (lf 4353927054535982596134) (lf 109961632350236))))) (node (node (node (node (node (lf 286725) (lf 1277980) (lf 286725) (lf 286725)) (lf 125906229436579) (lf 127008023060679) (lf 9076870068535266394278)) (node (node (lf 5435957257) (lf 1835104) (lf 5435957257) (lf 5435957257)) (lf 102816082665643) (lf 1728595) (lf 16040943791)) (node (lf 18143619768329) (lf 106114751733905) (lf 119311441764505) (lf 16577781943)) (node (lf 35736342749209) (lf 103916399599773) (lf 123710025162911) (lf 3309873))) (node (node (node (lf 13221601413) (lf 109963242962996) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 119310502109321) (lf 15638257893)) (node (lf 3422740499) (lf 59927477755949) (lf 414379549934633028) (lf 17248886993)) (node (lf 10404368998033204142098) (lf 4026966066) (lf 6107586587) (lf 69827176611950)) (node (lf 106113677910169) (lf 12550856879) (lf 123709890961617) (lf 3293515))) (node (node (node (lf 92919001325701) (lf 116560715481146) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298467) (lf 6241787981) (lf 4501501009324950700074)) (node (lf 14295441541) (lf 495422350444281894) (lf 4353854988144777773078) (lf 679987)) (node (lf 414364153013288972) (lf 12282290327) (lf 53332555767837) (lf 3195139)) (node (lf 3615787041520735256611) (lf 35738154827808) (lf 7181459491) (lf 3318163))) (node (node (node (lf 112710479126669) (lf 123158724870216) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277356552) (lf 8707854109071898083468) (lf 15906726061)) (node (lf 47832446984211) (lf 35737416605713) (lf 53332287348761) (lf 134705476960436)) (node (lf 2080595991) (lf 35738222026781) (lf 1008927826794610844) (lf 3326223)) (node (lf 24741763391493) (lf 11953868503918762827780) (lf 134705812644005) (lf 109961363914776)))) (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 1646665) (lf 9076870067985174806694)) (node (node (lf 2951695242168969035784) (lf 1884262) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 129205167038635) (lf 6107619411) (lf 140203773485287)) (node (lf 48380659310600) (lf 3691421747) (lf 123709622493385) (lf 8523833435)) (node (lf 35736342732825) (lf 103915996946589) (lf 1144037465621479638) (lf 3326269))) (node (node (node (lf 1122313) (lf 1474612) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 8560262138234951729288) (lf 15638257833)) (node (lf 1728659) (lf 130303739076749) (lf 50583441154116) (lf 1153052362329948336)) (node (lf 120407194837147) (lf 12685058213) (lf 16846135515) (lf 572024230805094494)) (node (lf 106113677893785) (lf 17114292383) (lf 9445746397716005191888) (lf 3244369))) (node (node (node (lf 110511187435657) (lf 126456320278586) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531660455) (lf 7315628109) (lf 15906726059)) (node (lf 14295670941) (lf 11745452199) (lf 8191327264458147414166) (lf 2007267)) (node (lf 10537361549) (lf 270248416591036442) (lf 12839352759550854397980) (lf 3285391)) (node (lf 11476983971) (lf 12953559201) (lf 15772475619) (lf 3162479))) (node (node (node (lf 918820095555379332) (lf 117661971955796) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560081976655523119240) (lf 53331750395921) (lf 15906480301)) (node (lf 10256777044239291965458) (lf 97318524526761) (lf 53332287332425) (lf 974935)) (node (lf 10805829783) (lf 35738221977645) (lf 69825498701855) (lf 3195163)) (node (lf 55528088969221) (lf 125908377215173) (lf 9003056068993060733092) (lf 125354526933016)))) (node (node (node (node (lf 2483101701) (lf 126455112319016) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 3837319128084159971396) (lf 57731273498665)) (node (lf 11879456905) (lf 1053944579064430763) (lf 14698586323) (lf 16040960209)) (node (lf 119307280507017) (lf 3959873587) (lf 1008925627905638600) (lf 17114816747)) (node (lf 35736342700049) (lf 12953542831) (lf 1843297) (lf 3211591))) (node (node (node (lf 22541666230281) (lf 109963377180726) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196643) (lf 876635) (lf 128108474212521)) (node (lf 14295441555) (lf 8707709976289488486540) (lf 14832836821) (lf 974947)) (node (lf 120409073868947) (lf 1499191) (lf 14967070875) (lf 9445881521099734106334)) (node (lf 123708011454621) (lf 1144019870952046750) (lf 9445746397715736690848) (lf 3342675))) (node (node (node (lf 900803498022609028) (lf 116561118134336) (lf 900803498022609028) (lf 900803498022609028)) (lf 22542605918217) (lf 15906513101) (lf 16846250155)) (node (lf 954862087519223940) (lf 16040452263) (lf 9076798001593970114710) (lf 2023635)) (node (lf 10805813389) (lf 4501275802401721630746) (lf 123709890928845) (lf 3211529)) (node (lf 1351717) (lf 1613893) (lf 1876069) (lf 3309935))) (node (node (node (lf 148437157003280) (lf 1736788) (lf 148437157003280) (lf 148437157003280)) (lf 1400875) (lf 14027432137) (lf 69826438324327)) (node (lf 118208171548823) (lf 11879702697) (lf 48933972287513) (lf 8523800631)) (node (lf 1302683) (lf 11658630518499585654812) (lf 69825364418591) (lf 3178785)) (node (lf 55528894275589) (lf 954875284611965060) (lf 61029808365639) (lf 98966515908636)))) (node (node (node (node (lf 1122437) (lf 105564659515436) (lf 1122437) (lf 1122437)) (lf 8412526040113556504708) (lf 114912455614661) (lf 7047258185)) (node (lf 14027202705) (lf 24741897609229) (lf 14698569875) (lf 17248936145)) (node (lf 1269787) (lf 3959840787) (lf 6376104027) (lf 16846119099)) (node (lf 87046200935750735069642768) (lf 12953510047) (lf 436900846807679008) (lf 3162443))) (node (node (node (lf 9740061028098951421956) (lf 1490998) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005338443943) (lf 1925339) (lf 7449976939)) (node (lf 10537345157) (lf 3288719399) (lf 1761367) (lf 1007699)) (node (lf 51129505521691) (lf 64874877435926) (lf 53332555817045) (lf 17248821441)) (node (lf 123708011454609) (lf 35738221944865) (lf 7181475939) (lf 3162463))) (node (node (node (lf 24740957888517) (lf 126456722931776) (lf 24740957888517) (lf 24740957888517)) (lf 26940786647049) (lf 13758931085) (lf 59930162339885)) (node (lf 47830433718291) (lf 35737416622125) (lf 5973401685) (lf 1126035163149254866)) (node (lf 8117414157133615939724) (lf 1126003273486385306) (lf 1008927827197329612) (lf 3211535)) (node (lf 29140078338083) (lf 46734143692805) (lf 468429893160960036) (lf 3219847))) (node (node (node (lf 11678236816) (lf 126458199326806) (lf 11678236816) (lf 11678236816)) (lf 58827831877675) (lf 123709085524113) (lf 1648378493627318318)) (node (lf 819742003801809042) (lf 11879686313) (lf 6510288921) (lf 17114783975)) (node (lf 1826975) (lf 106115557187757) (lf 123710025195735) (lf 3309863)) (node (lf 99517145063587) (lf 56630687899719) (lf 4353900032388126785574) (lf 116558702215196))))) (node (node (node (node (node (lf 286739) (lf 139648446742556) (lf 286739) (lf 286739)) (lf 99517413531813) (lf 14362935495) (lf 8781695141208057757862)) (node (node (lf 3288604689) (lf 139653010145376) (lf 3288604689) (lf 3288604689)) (lf 129204361732267) (lf 5839167571) (lf 17114718439)) (node (lf 48380659310614) (lf 12953460905) (lf 123709622509769) (lf 16577650871)) (node (lf 53328528793625) (lf 106115557138605) (lf 140202833862815) (lf 3195197))) (node (node (node (lf 1351813) (lf 116560312827956) (lf 1351813) (lf 1351813)) (lf 56628003282983) (lf 8560262142083443769540) (lf 128108608659657)) (node (lf 5570224147) (lf 33538124849165) (lf 50583441154130) (lf 1153052362330144976)) (node (lf 10404369013426501156891) (lf 3557179428) (lf 4501428942933745877018) (lf 69827176611934)) (node (lf 123705863954585) (lf 12550856863) (lf 141302345474265) (lf 3342667))) (node (node (node (lf 110511187370117) (lf 117660227125306) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 7315529805) (lf 16040960235)) (node (lf 14295670937) (lf 11879702699) (lf 4353827965996922093590) (lf 549504032302579762)) (node (lf 414364153214640140) (lf 16577388711) (lf 53332555702301) (lf 3227907)) (node (lf 11208532131) (lf 4362469408) (lf 15504023779) (lf 3178861))) (node (node (node (lf 112711552868493) (lf 125357748158536) (lf 112711552868493) (lf 112711552868493)) (lf 128104984289445) (lf 1712209) (lf 130307900350637)) (node (lf 47832447049751) (lf 35737416572945) (lf 5973401673) (lf 2023543)) (node (lf 6375596059) (lf 33539064504365) (lf 1826911) (lf 3211543)) (node (lf 55528357437477) (lf 11953940561512800755716) (lf 9003074085041039229124) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 48933166964805) (lf 1908841)) (node (node (lf 10805715085) (lf 2080894) (lf 10805715085) (lf 10805715085)) (lf 129205167022243) (lf 5839151123) (lf 1144045712696983726)) (node (lf 10805780631) (lf 3959857203) (lf 123709622493337) (lf 8523833403)) (node (lf 53328528777241) (lf 864795044787617948) (lf 1144037465621479582) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 139650057355316) (lf 22541666164741) (lf 22541666164741)) (lf 10846928735012546469922) (lf 8560262142083443769480) (lf 128108608430249)) (node (lf 14161240211) (lf 6936768500368374268044) (lf 121510330785989) (lf 1153052362061512880)) (node (lf 102814874558611) (lf 134702859460773) (lf 14832853147) (lf 17249067255)) (node (lf 123705863938201) (lf 17114259631) (lf 8302034753247350751392) (lf 3342673))) (node (node (node (lf 110512261177481) (lf 1523770) (lf 110512261177481) (lf 110512261177481)) (lf 1035927981531652258) (lf 3984911095072614285324) (lf 16040943843)) (node (lf 14295670917) (lf 1433771) (lf 9076798002144061571222) (lf 2007251)) (node (lf 14832345243) (lf 549472143847866410) (lf 123709890978005) (lf 3326211)) (node (lf 15235080355) (lf 17248559293) (lf 15504007331) (lf 3211631))) (node (node (node (lf 918828891648401540) (lf 123159530176596) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044928033423917192) (lf 53331750363153) (lf 130307497500845)) (node (lf 100615582834835) (lf 106114751783085) (lf 6510288981) (lf 974903)) (node (lf 1319071) (lf 35738221977629) (lf 69825364451415) (lf 3244315)) (node (lf 29140078338053) (lf 125907571875973) (lf 9003074083391570215076) (lf 1245208)))) (node (node (node (node (lf 4630585349) (lf 1376296) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 3837319124235667931144) (lf 7047274569)) (node (lf 14026940553) (lf 1053944579064422562) (lf 14295916691) (lf 16040960177)) (node (lf 10805780617) (lf 3691405347) (lf 977398781112287384) (lf 17114816731)) (node (lf 53328528744465) (lf 12953542815) (lf 53332690051105) (lf 3227975))) (node (node (node (lf 40133852274697) (lf 116560447045686) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707747) (lf 181426532859980) (lf 15638012073)) (node (lf 12147990675) (lf 8707709974640019669132) (lf 14564368581) (lf 974931)) (node (lf 981871590655615122) (lf 30239992635415) (lf 14698569883) (lf 17249067233)) (node (lf 106113677861009) (lf 1144019870683611294) (lf 9445746396616225063072) (lf 3178845))) (node (node (node (lf 900812294115631236) (lf 117660629778496) (lf 900812294115631236) (lf 900812294115631236)) (lf 57727112241189) (lf 14027432077) (lf 9224444023324234498218)) (node (lf 1237015) (lf 1958063) (lf 1777753) (lf 2056419)) (node (lf 12684861581) (lf 549471593488007194) (lf 123709890928797) (lf 3227913)) (node (lf 24741763391523) (lf 46734412161093) (lf 55531981545509) (lf 3342703))) (node (node (node (lf 1302673) (lf 139652204838996) (lf 1302673) (lf 1302673)) (lf 32438747504683) (lf 15101206733) (lf 61030076833839)) (node (lf 118209782161559) (lf 12953460911) (lf 5973385241) (lf 7986798679)) (node (lf 14966579355) (lf 11658617006051033448476) (lf 12913153249393756520478) (lf 3178789)) (node (lf 88255274378863047984037892) (lf 1026932878649892996) (lf 61029808136231) (lf 102265050841116)))) (node (node (node (node (lf 11074084997) (lf 1409068) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 110514274869385) (lf 7047258153)) (node (lf 7674638256168252833928) (lf 59926403964965) (lf 981902380739747986) (lf 17248919785)) (node (lf 32437673631771) (lf 1482805) (lf 6241869907) (lf 2089087)) (node (lf 88521357631641) (lf 17114341559) (lf 436899747296051232) (lf 3195211))) (node (node (node (lf 9740205143287027277828) (lf 139650191573046) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127005875314855) (lf 15705260236) (lf 7449960547)) (node (lf 12147990681) (lf 7449485359) (lf 52232641470487) (lf 1007667)) (node (lf 51131384569883) (lf 531454995955236886) (lf 53332555816989) (lf 141304291655872)) (node (lf 7084274890716363292816) (lf 35738154827808) (lf 6778806307) (lf 3211615))) (node (node (node (lf 42334217805837) (lf 1572928) (lf 42334217805837) (lf 42334217805837)) (lf 468400752277372964) (lf 15906611405) (lf 13429720636300764741676)) (node (lf 30238650343447) (lf 35737416622121) (lf 48934106603545) (lf 16443547861)) (node (lf 2214846491) (lf 1548349) (lf 1008927827197329564) (lf 3244303)) (node (lf 55528357404707) (lf 55530236715013) (lf 486444291670442020) (lf 92369177608216))) (node (node (node (lf 1187857) (lf 1753174) (lf 1187857) (lf 1187857)) (lf 58827831861283) (lf 14027399313) (lf 1648386740300103726)) (node (lf 963857191877664914) (lf 106114751766673) (lf 5973286937) (lf 17114783959)) (node (lf 1318945) (lf 106115557187741) (lf 140202833862875) (lf 3309867)) (node (lf 125905424130211) (lf 179226167279687) (lf 131407277777063) (lf 117658213859356))))) (node (node (node (node (node (lf 141839281831940) (lf 98967321215016) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552453) (lf 15436677319) (lf 9076843046387410583718)) (node (node (lf 5436088337) (lf 126459138850916) (lf 5436088337) (lf 5436088337)) (lf 102815948431523) (lf 6107603027) (lf 16040911023)) (node (lf 48380189523976) (lf 11879653521) (lf 123709622509721) (lf 2056315)) (node (lf 53330676293663) (lf 106115557138589) (lf 140202699612375) (lf 3244349))) (node (node (node (lf 1613957) (lf 117659824472116) (lf 1613957) (lf 1613957)) (lf 56628540153895) (lf 7969930299079227113608) (lf 128108608659625)) (node (lf 369322658980085779) (lf 59927477723173) (lf 48384216547396) (lf 1153052362330144944)) (node (lf 87421711769747) (lf 32988906012708) (lf 14967087323) (lf 69827176546398)) (node (lf 123708011454623) (lf 17114292407) (lf 141302345474257) (lf 3178833))) (node (node (node (lf 110512261111941) (lf 123157785346106) (lf 110512261111941) (lf 110512261111941)) (lf 819750800968704162) (lf 6241755205) (lf 15906726115)) (node (lf 12147990661) (lf 11879702695) (lf 4353854988144777674774) (lf 2023669)) (node (lf 10805813403) (lf 135252212498582) (lf 51132995575837) (lf 3252619)) (node (lf 11476967587) (lf 35738154827808) (lf 15772459235) (lf 3309933))) (node (node (node (lf 95118293049477) (lf 126457259802696) (lf 95118293049477) (lf 95118293049477)) (lf 792726454291169416) (lf 53331750395977) (lf 15906676941)) (node (lf 10256632915856673923090) (lf 11215841098488869093392) (lf 48934106505241) (lf 1040503)) (node (lf 6375596055) (lf 33539064504349) (lf 69825498701915) (lf 3227927)) (node (lf 29139809902597) (lf 117111747322053) (lf 9003074085041039229092) (lf 117657945423896)))) (node (node (node (node (lf 10872832132) (lf 117659019165736) (lf 10872832132) (lf 10872832132)) (lf 125905424130181) (lf 40136939708425) (lf 7047274597)) (node (lf 14026940557) (lf 837765199746654370) (lf 12470404365078758055954) (lf 16040960233)) (node (lf 10268893321) (lf 3557187619) (lf 119311307448473) (lf 8255266875)) (node (lf 35736342732817) (lf 851282596235411612) (lf 1144037465621446814) (lf 3178821))) (node (node (node (lf 40133852209157) (lf 102266795671606) (lf 40133852209157) (lf 40133852209157)) (lf 10847144907794660253730) (lf 8560262142083443753096) (lf 15638241481)) (node (lf 10537345171) (lf 8707709976289488486564) (lf 14832804051) (lf 1153051262549885104)) (node (lf 120407060603027) (lf 16443154597) (lf 14967070931) (lf 17249067247)) (node (lf 106113677893777) (lf 17114259615) (lf 9445746397716005191840) (lf 3227987))) (node (node (node (lf 110512261243017) (lf 139650460008506) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 14027432133) (lf 16846282987)) (node (lf 954848893111255172) (lf 16040452267) (lf 9076770979996205891734) (lf 2056439)) (node (lf 121506572230797) (lf 549472143847866394) (lf 123709890977949) (lf 3350935)) (node (lf 15235113123) (lf 17248559281) (lf 15772442787) (lf 3244399))) (node (node (node (lf 918828892453707908) (lf 125358553464916) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881915957384) (lf 1513254010118275088) (lf 1067481769849749676)) (node (lf 118207768879251) (lf 11879702701) (lf 53332287332377) (lf 8523800679)) (node (lf 14966595743) (lf 35738221912093) (lf 52232909938719) (lf 3277083)) (node (lf 55528894341157) (lf 125908377247941) (lf 9003074085041038983332) (lf 92369446043676)))) (node (node (node (node (lf 4630814725) (lf 98967589650476) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 3837319128084159971336) (lf 7047274537)) (node (lf 11879587985) (lf 1417261) (lf 14698602707) (lf 17248936169)) (node (lf 14563877001) (lf 3691405331) (lf 1008925627771322520) (lf 17114816699)) (node (lf 53330676293657) (lf 17114341563) (lf 436900847076180048) (lf 3260743))) (node (node (node (lf 40134926016521) (lf 117659958689846) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774371) (lf 1794253) (lf 1049465172316979368)) (node (lf 14295474323) (lf 8707709976289488437388) (lf 14832804037) (lf 974899)) (node (lf 981886983952621714) (lf 30239925518358) (lf 9224371956933029675162) (lf 17249067201)) (node (lf 123705863905425) (lf 1144016572148727966) (lf 1859683) (lf 3244381))) (node (node (node (lf 900812294652502148) (lf 123158187999296) (lf 900812294652502148) (lf 900812294652502148)) (lf 26940786663433) (lf 14832738501) (lf 1941613)) (node (lf 17044108140563) (lf 1450033) (lf 53332287348821) (lf 2056403)) (node (lf 14832345229) (lf 12685107371) (lf 123709890863261) (lf 3326217)) (node (lf 29139809902627) (lf 55530505183301) (lf 486445941139456068) (lf 3252619))) (node (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 58827026571307) (lf 14027432081) (lf 69826438324271)) (node (lf 118209782145171) (lf 106114751766697) (lf 6510288969) (lf 7986798647)) (node (lf 1302679) (lf 11658630518499183001628) (lf 12913288357932669026334) (lf 3211559)) (node (lf 88255274414894044026257412) (lf 1026937276964839556) (lf 4353927054535982596166) (lf 105563585773596)))) (node (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 30239321546787) (lf 119310502125705) (lf 57731139051561)) (node (lf 1204243) (lf 33538393350181) (lf 1744981) (lf 15906709713)) (node (lf 32437539397651) (lf 33538661834789) (lf 6241869851) (lf 69827243663455)) (node (lf 106113677910173) (lf 17114341551) (lf 123710025212113) (lf 3244363))) (node (node (node (lf 9740205152083120300036) (lf 105565599039546) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 100617059360931) (lf 1679437) (lf 8255299691)) (node (lf 14295474329) (lf 7449468971) (lf 52232641372183) (lf 811091)) (node (lf 51131384602653) (lf 64874877337622) (lf 51133398294557) (lf 3162371)) (node (lf 1335331) (lf 4362567728) (lf 7181492323) (lf 3244383))) (node (node (node (lf 86321394720901) (lf 116561655005256) (lf 86321394720901) (lf 86321394720901)) (lf 468396903785332744) (lf 14832738445) (lf 1639370194860736556)) (node (lf 47830836387863) (lf 35737416605737) (lf 53332287348809) (lf 16443547829)) (node (lf 2214846487) (lf 35738222026805) (lf 1008927827197264028) (lf 3260687)) (node (lf 55528894275619) (lf 55531042086981) (lf 486445941139210276) (lf 98966247473176))) (node (node (node (lf 2214731785) (lf 125359358771296) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 15101206673) (lf 16040943847)) (node (lf 963870386419851410) (lf 12953460909) (lf 123709622509781) (lf 17114783927)) (node (lf 18144022470681) (lf 103916399665325) (lf 123710025195679) (lf 3178801)) (node (lf 99517413499043) (lf 179227241021511) (lf 135805189808295) (lf 125354795368476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21b2447c3eb0971 0x1f9a448c86b09c2 0xcea449c4e109f6 0xce244ac4c30d86) (w 0x225e11385f90d82 0x210c44cc3d90945 0x9ba421c8411092 0x3a424c62b047a)) (q (w 0x22760fd889b8416 0x227e0d881a100f5 0xb9c3ac87d90efd 0x1d3c3a642e780e6) (w 0xc1c356474d800e 0xb5c1df48a188fe 0x1d143eb879e9147 0xf7c452c007086a))) (q (q (w 0x1d403b83b0914f 0x22ae18583229153 0x1d12456c30d0641 0x1d1e00387458e8e) (w 0x1cc3a187db0eb5 0x7942ec48af800e 0x1b6a459c5b91163 0x6441e048b58936)) (q (w 0x22e623f85b0916f 0xa5245dc1970781 0x22f615b82b3038e 0xc8245fc30d0645) (w 0x12413748c183d2 0x19a42f348c3860e 0x225e37b8896918b 0x231e33482130bcd)))) (q (q (q (w 0xce2464c3d3094d 0x72c12648cb844e 0x233e0f78320919b 0xc82468c0610139) (w 0x1d3c3b148d383c2 0x1d8e3cc874f80e6 0x9aa46ac061056d 0x1f643a848d7812a)) (q (w 0x2366039803f0eb2 0x219a46dc02b0211 0x6dc03d48dd8c2e 0x238624884c891bf) (w 0x10f2471c4e910c1 0x239e2ab88e58a9e 0xc0415b808f0d5d 0x124426648e98cd2))) (q (q (w 0x23b62b2872091d7 0x1662477c18b078d 0x189c30148f18ad2 0x6442cc48f38b8a) (w 0x133a47bc54311eb 0x5dc07e48f98922 0x1f6c3ce48fb868e 0x23f603984350eb6)) (q (w 0x9b247fc3050d59 0x21ca480c633041a 0x18bc41449038dc2 0x241e18286a6920b) (w 0x3a484c4ed0955 0x183c2ed490b8166 0x11e4216490d8b72 0x24262a18908921f))))) (q (q (q (q (w 0x2446104863304d5 0x206e17d83051035 0x244e17b820504cd 0x1d943b5c7db0ed5) (w 0x245e37e84cc922b 0x136c48cc485094d 0x24762e4890a9237 0x10b4215844f07ed)) (q (w 0x24861b4884c923f 0x86a491c1fb0661 0x86e138826f038a 0x9ba492c2f100f5) (w 0x1ea493c2f10472 0x24ae164892982da 0xce2496c39500f5 0x24c6376892f8616))) (q (q (w 0x9c2499c30b0649 0x8d41a349359036 0x24e6119826a926f 0x24ee36e83eb0bd5) (w 0x24f62018701099d 0x1da43cbc7d10f2d 0x81417d8270927f 0x250e2e285e49283)) (q (w 0x1ea4a2c1fd04d9 0x8241384947859a 0xdac40e494985f6 0x253614382ae9297) (w 0x253e13781c504e1 0x25461cf83a100f5 0x254e1b5835f1031 0x1ea4aac5b70bb5)))) (q (q (q (w 0x5b44a3495785d6 0x251e2b4872482db 0x2232496c3931259 0xa1c1ad49598e2e) (w 0xea41d5807a92b7 0x257e3ce843492bb 0x134a4b0c5c90bcd 0xfac2f249638806)) (q (w 0x259e168826e92cb 0x25a61d183a500f5 0x1c924b5c6f30675 0xd324b6c6b70d7a) (w 0x1ac4393496f8e1a 0x1b0c25346b18e52 0x20c20947278646 0x12142614729882a))) (q (q (w 0x5d4299858c92e3 0x18ec31e85d682eb 0x20403f83c492e7 0x24f436c860692eb) (w 0x1f6c3a149778806 0x25ee2dc85d892f3 0x25f6186835f0641 0x1d063a0879b0869)) (q (w 0x25fe18482f500f5 0x260633085c70bc9 0xc824c1c2f300f5 0x125c264498583a6) (w 0x172c30049878af6 0xfc42f549898cfe 0x17aa4c5c6dd041e 0x26362e283eb0c4a)))))) (q (q (q (q (q (w 0x9b24c7c3ef0971 0xde41984991841e 0x97a4cac6df1327 0x9724cbc2270c32) (w 0x266e3098999844e 0x9a24cec4b107e5 0x1bdc465499f8c4e 0x100c31286069197)) (q (w 0xd1a4d0c5c50e02 0x69446f49a381ea 0x116400f83f291bf 0x269613685e70bd6) (w 0x234a4d3c98b041e 0x17aa4d4c365061a 0x13f408349ab87da 0x72c14a49ad8072))) (q (q (w 0x88c19c49af8596 0x26ce03482b69363 0x1d2e21a874b0f41 0xd841df47a18f72) (w 0x26de31a86ae936b 0x179a4dcc6270bcd 0x26ee36a86c90c66 0x13cc4dec0390215)) (q (w 0x27060c689bc937f 0x24624e1c3d90955 0x13ac4e149c587b2 0x176c35f84a6938f) (w 0x272e2a189c69393 0x273627781970209 0x133a4e7c21d04b9 0x16e42eb49d181ea)))) (q (q (q (w 0x27560c583c093a7 0x20f23cfc79f0869 0xd8c4ea483d8dda 0x276607b834693af) (w 0x179a4edc03904c5 0x116c2f649dd8c46 0x2786106833093bf 0xf1a4f1c4850949)) (q (w 0x1f643ac49e58322 0x279e23780730f4e 0x17da4f4c2df078d 0x1d6c03949eb8b72) (w 0x27b627c89c08eb7 0x1aaa4f7c3850661 0x6342ce49f18ce2 0xbf4176807a93e7))) (q (q (w 0x27d61fd85fa85db 0x27de07086f90675 0x9824fcc23511f5 0x1b0c25249fb843a) (w 0x274a4ffc32513fb 0x7a44994a0187b2 0x37406c88ae9407 0x278636f89e0940b)) (q (w 0x2292503c6bb0949 0xcc2504c5bf0b82 0xf642534a0b8702 0x283e24284d9141b) (w 0x134a508c0d50209 0x1b1c36684cd083e 0xd1c1688928883f 0x284e23684169253))))) (q (q (q (q (w 0xc8a50ac30b0679 0x10d250bc30d06be 0x27f419147a58f4a 0x6c08a80529433) (w 0x125c2c641158122 0x180250dc4cf09a2 0x1d5250ec6fb0d0a 0x36408347558fae)) (q (w 0x2886027826e943f 0x1e42511c0e1020d 0x1afc26047918fae 0x1f6439f8006944b) (w 0x28a61a1826e944f 0x28ae183804d04dd 0x1b2c11d86870c05 0xa1c0e84a2d8d8e))) (q (q (w 0x7e414382ac945f 0x28ce32882909463 0x133251ac7050db5 0x287251bc0d50aca) (w 0x11c4c84a398b8a 0x158c21b855c9323 0x158e31785e48abb 0x129251dc4850989)) (q (w 0x1b2c2f44a3d8d6a 0x12404e45ef8bde 0x290607a8118947f 0x290e1d683af00f5) (w 0xc82492c3031249 0x291e0f08a458616 0x204a46ec8dd1015 0x204e46e86210c2a)))) (q (q (q (w 0x23761cd839900f5 0x1092524c67111d9 0x130a525c45708a2 0x149c2644a4d81aa) (w 0x19c43914a4f8a52 0x1174322843c94a3 0x295635686af14a7 0x17a610485c50bd1)) (q (w 0x10b252bc21d0671 0xc2c4604a598056 0x1a0433186aa94b7 0x158609c856094bb) (w 0x297e31486850d59 0x1aaa473c8e70fe9 0x11f44684a618cd6 0x213c2b4884491a3))) (q (q (w 0x1bb441b484f908e 0x136c43b48378dd6 0xc2c4654a6389da 0x299e0e9826a94cb) (w 0x1fa627684f50fd1 0x17ea41ec6e71079 0x1f443af44bf897e 0x1c0420184d08ebf)) (q (w 0x132c36984d094d3 0x19a410485ee8997 0x29ae38088f289a3 0x1cc3ac87d90ee5) (w 0x15cc2b688fc8ee7 0x29be0e686da94db 0x1aaa538c6690bdd 0x1952228c45108ba))))))) (q (q (q (q (q (q (w 0x132a539c6d90dae 0x13d44ff4a7581ea 0x136c27a87e694ef 0x117c010806e94f3) (w 0x11e42d64a7b947e 0x1f6c3e64a7d8a22 0x1e7621a867b0f3a 0x1db253fc5650e49)) (q (w 0x1d1609180070e8a 0x1ea3b6c04b11a1 0x16aa468c30105de 0x2a062c084790a0a) (w 0x1972541c6c10649 0x10d43cd87d90f8a 0x1cfc3ec87748cbb 0x17620fac00703ea))) (q (q (w 0x17240e8473f8d82 0x25e04b892a8f37 0xaba495c3d90bbd 0x89c12f4a858512) (w 0x2a261ec8414950f 0x1a545c04104cd 0x38419e47438e86 0x1c4bc8764951b)) (q (w 0x1ca547c0e912f3 0x384261475f8ebe 0x100c3004a91890a 0x16e42fc4a938e02) (w 0x28ce1678a32952b 0x2332448ca631121 0x1b744c648cd8596 0x28b63158a2c931b)))) (q (q (q (w 0x2402463c6df118d 0x18c44a44901809e 0x25ae189896a9293 0x17a24bdc60f12f5) (w 0x18d451545e98c4e 0x25de38089769457 0x2a42531c4f50215 0x184c4594a9189ba)) (q (w 0x2a5e26d89e29167 0x1a4e0c4eb1381 0x1d7403940078e92 0x1d663ac80728e93) (w 0x10d2039c76100e5 0x1ec424744358f46 0x1d863d9848e8ebb 0x1eea247c7af091d))) (q (q (w 0x1f643e547a38fb2 0x1d663ec87588f5f 0x1d0a3c2c7db0f09 0x1f6c4af47438fb6) (w 0x1e563eb87948f63 0x1de23b3c7d70ecd 0x1f5c24747798fae 0x1e3e88006891f)) (q (w 0x10d2039c7c300e5 0x1e343ab44358f86 0x1dc63c687708eaf 0x26723c5c78d0f15) (w 0x1be4548478d804e 0x1eee331843c8f67 0x18223e1c133001d 0xcea302c6050da2))))) (q (q (q (q (w 0x1c6c1ad46098616 0x1b742f6452d8a5a 0x1f462de86c48f97 0x1e943a5875d0e9a) (w 0x2723ebc5670ad2 0xc443a340418082 0x1b7444747d9861e 0x12c23e809c8fb7)) (q (w 0x1b742e386da911f 0x1334380840692bf 0x13dc3f1499d8996 0x13f43f34a9989f6) (w 0x238c3f14a9b89ca 0x15ec29b48e39536 0x14da54dc71b0266 0xbe41334a9d8e36))) (q (q (w 0x3c41d1807b0092 0x8d40e886d1068e 0x255a54fc28703f2 0xe0c46a495785f2) (w 0x2a8e37983389543 0x17ac2f3845907e5 0x2a9e3b18400954b 0x2aa610f81d504bd)) (q (w 0x281411182d904c1 0x2ab61ed84aa9557 0x22ba557c21f1409 0x88c5574ab184ea) (w 0xc40f18018955f 0x2a8a559c05b07b6 0xce2442c885155e 0x22142a18aaf147a)))) (q (q (q (w 0x42c082802d0066 0x28f65578338910b 0x2ad6379831312d6 0x13224dac2df1369) (w 0x100c3008ab78db2 0x48c48a80e89573 0x2d409b49158142 0x187c544413782b6)) (q (w 0x2af60ff83309577 0x2afe03987d30cf5 0x1c8c1aa82bf0c82 0x1e143ad4ac18e1a) (w 0x6340c2819506ee 0x1e1624484a486ef 0x13bc2c9818d1109 0x122406c80a6910b))) (q (q (w 0x2b0e016825e814f 0x2b1613c85c10385 0x2b1e01981950215 0x2b262b3856b11f9) (w 0x1dbc13f812306a9 0x2b2e039875f0efa 0x2b1c19281e71569 0xf644e44acd8626)) (q (w 0x16e42fd4acf8c3e 0x1bdc113861315a3 0x1d243ca83fe95a7 0x251e378894695ab) (w 0x2b5e29d85410f49 0x176a56cc3d90bb5 0x1c344a34adb87a6 0x2b7e168824895bb)))))) (q (q (q (q (q (w 0x13bc570c5430949 0x2b961ec841895c7 0xd1c0bb80a901f9 0x2b9e06a810681fb) (w 0x2ba6130821d068e 0x1e9a575c74d0f59 0x1762576c46f0e82 0x3aa577c5b90c26)) (q (w 0x7841944af18ad6 0xfe4338860095e7 0x2bde2428ae295eb 0xd4a57cc4f3159d) (w 0x15942614353823e 0x2bf6015810a95f7 0x9742db821d0c05 0xfa42b14aff8bb2))) (q (q (w 0x121c29d84a48ac7 0x2c0e00580d09603 0x166a582c5c9001d 0xe6c4bf4b0788de) (w 0x2c2e12885da9613 0x129a586c6710c05 0x1d0c24486c50baa 0x1c92587c1d903d6)) (q (w 0x2c4e3868b118ad6 0x1c9258ac0a10e89 0x111c1f24b1782c2 0x1d0c24484a5094e) (w 0x2c663ac875b0f1e 0x2c6e38681670e49 0x3aa58ac5211629 0x1214244897992f2)))) (q (q (q (w 0x14ec2b38524963b 0x15a40754b1f890e 0x1b142dc8ac09643 0xc6c24480a11632) (w 0x1d7c3b480eb000a 0x42c1e2802d05ba 0x65c56e89cd137e 0x146c2524b238e1a)) (q (w 0x59c082451b890e 0x64c1e24b258306 0x2c6c0824b2785ca 0x15d258dc70d162e) (w 0xb741df4b298f7a 0x2cb60c183c09657 0x1c94597c51b0ae9 0x1ec2598c70d13ee))) (q (q (w 0x129436285470b86 0x14fc28d85248b87 0x1292292c4870242 0xc6c3a14b33827e) (w 0x232c5604b358632 0xf7c2dd87b0966f 0x122458c84a70d8a 0xffa59cc75b000a)) (q (w 0x130436287210be6 0x2ce407584850ad2 0x1e543af87691602 0x1c343ad8b350e92) (w 0x1ef459882308be7 0x1d0c3bb42318eee 0x2ce60168ab4966b 0x2c6c0cb8b230216))))) (q (q (q (q (w 0x111c2a44b23964e 0x15d4242891b094a 0x1d643af87b50f82 0x1ee42a44b3b8a36) (w 0x129422387b98e96 0x129a59ec4851236 0x98a59fc4a5088e 0x1d1a5a0c02d002e)) (q (w 0x15e436280db0632 0x11bc1f2859b0b76 0x2c042538b3f0f62 0x122451e80ea9687) (w 0x1ec251ec6c3090a 0x28f459f8b430e1e 0x1e3c3d387c10ed2 0x1d643ad875f0e92))) (q (q (w 0xf125a1c1971602 0x1f441f24b4585ba 0x9f41aa4b478632 0x1ec413ec3190e1e) (w 0x11bc3d587a90e8e 0x11bc2bc859a9693 0x1d643af87a70f82 0x13d44df8b4b968a)) (q (w 0x11042554b4d832e 0x17042fd4b4f8886 0x2d4e29d859896a3 0x1c8a5aac03904bd) (w 0x4c1304b57857a 0x2cfc3dc4b5984ba 0x2d6e28d84a50f73 0xf1417282dd0eb5)))) (q (q (q (w 0x2cfc31e85950f62 0xc6c24486c5094a 0x2d7e1b188b696bb 0xcc5b0c1930215) (w 0x2d96063800e96c7 0x7642ec4b67816a 0x2dae376881e96d3 0x25c25b6c4790b61)) (q (w 0xb0412e4b6f8dd6 0x2dc638682d90e46 0x2dce01981890215 0x98a5bac4750b61) (w 0xd8c4774b7785c2 0x2de618d874691df 0x35e27a80d70209 0x3745bdc39d1075))) (q (q (w 0x2d3439b885c96fb 0x1b9c3758b3f111a 0x13d45a6cb010d6a 0x2e060168b4296ff) (w 0x2c3a5c1c1970789 0x1c8a5bcc1d916f2 0x2e162dd85d90c76 0x1c344e483df0f4a)) (q (w 0x2e1c0f58b78970f 0x1c343a787490eb6 0xcc43658600970f 0xe443486290806) (w 0x974130870103a6 0x19e4160887d1116 0x2e1c3918add0ce2 0x217439b888d0e1a)))))))) (q (q (q (q (q (q (q (w 0x2c045638b7f1706 0x2c3c3de4b8989ea 0x9745ad85750d86 0x2cec1608677167a) (w 0x1c3439287230a36 0x22344778b630dce 0x220c39d873510ba 0x982587c4f51712)) (q (w 0x2c3c3f64b898582 0x13d45638b4c961f 0x2e2e0c68104969b 0x2d42f98b8d9006) (w 0x2074007803916e2 0x74c109820304c6 0x1b7c55a8331004a 0x1c925c7c4f5158e))) (q (q (w 0x2d0408584ab0b2a 0x22343868b8f005a 0x2d345c1885d0e6e 0x6fc3a34b4d89ea) (w 0x2d64244800f0f7e 0x2d6c06380b50aea 0x2cec33b8b3d0582 0x200c39287230a36)) (q (w 0x23bc5b186e70e1a 0x1cec39a885d111a 0x1fb427a8b4d1106 0x42a587cb0f1112) (w 0xb7459189bf1702 0x2c8e5638197139a 0x22343868b57170d 0x2dfc591885d0e6e)))) (q (q (q (w 0x2cf627a8b01158e 0x275c5a6cb3b0e49 0x2d8c16e86e70e1a 0x1cec39a885d111a) (w 0x20725c0c4f51106 0x21744638b8785be 0x222c39b86230b8a 0x2e3e37386e9111a)) (q (w 0x27c05a80eb1719 0xcc40128203001e 0x40914b8d8dbe 0xc4c4428ab5166e) (w 0x1d7c3b4876f171a 0x1c343918add057a 0x2c8c42e8737111a 0x2b1c59e8889171e))) (q (q (w 0x221627a8b811602 0x2c3a59ec2131039 0x2372442c7ed110a 0x2b3415b883b00c2) (w 0x2224441888d0cd2 0x200c17f873b0e6e 0x207442e81d303d2 0x26a450b832506ce)) (q (w 0x2214415830d117e 0xf12442c7ed09ea 0x1b9c58d4acd8306 0xb42218b48961f) (w 0x42c0b185990b36 0x273459280d7137e 0x220c42e81851602 0x2c3c44687350e6e))))) (q (q (q (q (w 0x20ea58dc07109ea 0x1b9c376888d1486 0x1fb458d88849693 0x982442c873109a) (w 0x222258dc2630382 0x1cd44464b8d8dbe 0x2dfc5914b8f9106 0xefc27a8b631702)) (q (w 0x7545b84b2386ba 0x2ad42f9c5f3163a 0x2704082810b005a 0x6343738b7315c6) (w 0x220c4468803103a 0x1cec39b8387070a 0x22fc4158b2310ba 0x2232591c4f506ba))) (q (q (w 0x5fc587810516fa 0x22fc41583871006 0x21725b8c4f506ba 0xd745918b71165a) (w 0x1fb4439884d110a 0x2c8e50b882a910b 0x2cb64da881d118e 0x185c44585c50c1a)) (q (w 0x21f25b8c61d1112 0x1c8c56e86711526 0x75c58c4b7f8e1a 0x22343738b7e9703) (w 0x217439d87371106 0x21a444585c516e2 0x187431086171112 0x221642688850c1a)))) (q (q (q (w 0x1c3c3888b3f0f49 0x7ac1314b718d76 0x2c045a54b7f805a 0x1ccc2c08883032e) (w 0x18a420186010daa 0x1a1443e8b6310d2 0x22e45214b4b911a 0x26fc0cb88830b02)) (q (w 0x21f441d888b1696 0x1bb43748b3f111a 0x1b9435a86e70dd6 0xb745c14b4b89ea) (w 0x26fc085802d1686 0x2d0e5b18197139a 0x1d1c2dc83190d89 0x13044b880db07fe))) (q (q (w 0x15942c0887d090a 0x2be443484790b62 0x1d6c3cc8b7116f2 0x4da57cc74f0e92) (w 0x16142be807b00c2 0x21a401c8ae496f3 0x2072572c46508f2 0x26d41ae880316f2)) (q (w 0xae416e8b2b11de 0x21f448d83e115f2 0x20ac57285b10b02 0x220c4468b63142e) (w 0x213427a8b4b1686 0x2c640fb89da95f3 0x31c05a800f037e 0x1dd441587ed052e)))))) (q (q (q (q (q (w 0x26d440e41f78eb2 0x285c477880303ee 0x7de3f684f516c6 0x2c642f6840b07e5) (w 0x26cc00781bf0b92 0x8436f8873016a 0x1dd64448213056e 0x19a43ba89d71005)) (q (w 0x7dc16b82df103a 0x2d8c4448a171056 0x7de43987ed09ea 0x121c2a484311595) (w 0x129c25581e30d86 0x1d643da8b4104c6 0xc5b1874f16e2 0xb4085818b0002))) (q (q (w 0x18bc1f9443189ea 0x172446385ed0eeb 0x19a4109800f1366 0xb5c16f881d016a) (w 0x42c0c588030862 0x1b7c0fb8011005a 0x13d450b882b1112 0xefa0fbc8730fda)) (q (w 0xc642e147b586ba 0x26fc0828b19147a 0xe2c401818b0a4a 0x20ac3da82df103a) (w 0x1d7c3b4875b142e 0x13d45b1874f16e2 0x20741c588028b87 0x10c408582df0316)))) (q (q (q (w 0x20ac0fb85c3005a 0x21cc3f684f5142e 0x10c62e485ec83ef 0x11e423a800f07e6) (w 0x2de42d880b5018e 0x200c40e86690426 0x2cac47789b506ba 0x1b7c0fb82b905ba)) (q (w 0x2d0c4418af91112 0x2d2c50b882b111a 0x1fb4426888509ea 0x2ce407541f790e6) (w 0x273456e8b5d0216 0x1d7c59d8769032e 0x146c39189d716c6 0x170e27a870d0e4a))) (q (q (w 0xe42d8847910d1 0xb045c182611106 0x1c8c2b285c305ba 0x2d2c0fb870d0e4a) (w 0x21cc44287ed109a 0x297c23e8b4883ef 0x17ea2e1c6e91116 0x1e542dc87b587fa)) (q (w 0x11bc52f87ab1116 0x16c2477c86908ca 0x166c4418ae50b02 0x26fc4e483df11de) (w 0x2c12477c87d09ea 0x18bc46380b5018e 0x95c2e188ef1112 0x200c43480df04b6))))) (q (q (q (q (w 0x42c16b888d103a 0x26d44eb89bf020a 0x2c940c18acd161e 0x285c4158b6303ee) (w 0x22143f684f5109a 0x64c3a441f790e6 0x20ec37d8ae88b87 0x98411282231116)) (q (w 0x20ec189833a91df 0x2dea4edcb7d073a 0x2abc19d4a3d8dda 0x2b1c1898a5f8672) (w 0x48c1a74acb89ea 0x1d6c35d83770ed6 0x23bc253890903c6 0xb45a0810b04c6))) (q (q (w 0x2c045638acb0002 0xc4c27a8a3d063a 0xdde42e839d1076 0x27dc45c858110f9) (w 0xa641aa48ef92a2 0x6341748123069e 0x42c3b5877f16e2 0x3643ad87590e9e)) (q (w 0xce419d82bb04ae 0x220c5808ac706ee 0xe7441d831311de 0x223427a885d147a) (w 0xa66342888a84af 0x20741ae82ff07a1 0xdde41589a9117e 0xddc51e89db04ad)))) (q (q (q (w 0x95e42e87ed111a 0x2cc21bbcb0907a1 0x1f040858123031a 0x1d6c3af802d0ed6) (w 0x25ac06c8b37140a 0x87c38687250a36 0x1dfe18983390446 0x2d0423c841910d1)) (q (w 0x21404385b10e86 0x2b1c08588830462 0x87c111877f0066 0x1c9419c80d90aca) (w 0x1c34189896b1196 0x41402d85f28463 0x150c0c689c1028a 0x13d45b986e715c6))) (q (q (w 0x17ce0758104828b 0x237439285651171 0x20740a2877f9106 0xd741c383851006) (w 0x13d4118883b06ee 0x13d4587870d0dce 0x235446e414590ba 0xbfc40188890cd2)) (q (w 0xd9c0e981e91076 0x2c3c118881d06ba 0xc344d488bf064a 0x95c37381451056) (w 0x13d442681f710ba 0x51644287ed10e6 0x2dea0fbc5c51659 0x121437584c501c2))))))) (q (q (q (q (q (q (w 0x28741fc840310fa 0x2944300423189ea 0x95e381870d0806 0x21f42428ae30efd) (w 0xddc1c3880304ae 0x8c444686e70e1a 0x268443e42578b8a 0xc4c19c89f7043a)) (q (w 0x74c47488dc8eff 0x22fc192881d06ba 0x95c415830d1352 0x2234373877f1076) (w 0x7dc42e85c50462 0x185c44488691116 0x514306861d0c42 0x21cc3f6884d110a))) (q (q (w 0x7de4ba8b60828b 0x1b6a118c70112c5 0x51440a4257892e 0x171431285e6910b) (w 0x23a62de8b6891ab 0x217a477c039082d 0xe420a496389fa 0x28f633b872293b7)) (q (w 0xba23e3c4350f8d 0x3ac08447838f06 0x2b3618983549597 0x2b961f081eb1391) (w 0x27be36f821313dd 0x1c0c2e682430c05 0x1d1a584c62915f3 0x1cca587c79f0b7a)))) (q (q (q (w 0x17ea58cc6810e26 0x57c4df4b2d8d7e 0x37419d4b31935a 0xc4c4d84b378626) (w 0x2ce615e879c9363 0x2d0616082bd04b9 0xc6c5a1c4890d89 0x1f4618c87d09693)) (q (w 0x2d2e0af81670b31 0x22c25aec6830d55 0x12242534b618b76 0x2de62e288c696d3) (w 0x1b1258fc121163d 0x13744f14b7d8c7a 0x246626e89189723 0x231a5c9c217001d))) (q (q (w 0x1afc2514b958b92 0x84c5384b978bae 0x2e6e16982469733 0x2e7617f838507a1) (w 0x78c5cfc2e11409 0x265c554833d04c2 0xe430c86f7044e 0x130457a87209743)) (q (w 0x15a43904af58de2 0x1bcc3924ba38de2 0xc0423b8a60974b 0x2986070833e88ef) (w 0x2e9e18a83170e85 0x2ea606f80db115d 0x2eae3cf856f0e91 0x2eb6245848d1149))))) (q (q (q (q (w 0x1c8a5b0c65916c1 0xd9c1914baf8d7a 0x2ece016810a9763 0x12e41fac02707e9) (w 0x2ede23c842e976b 0xff20b5c16b01f5 0x28dc2cc47638ec6 0x8943b14bb9820a)) (q (w 0x176a3b1c5f90bee 0x1e543cf4bbb83d2 0x2eea5dfc3fd177b 0x109a541c1e91506) (w 0xdfc1984bbb87a6 0x1c344264bc1840a 0x260e18389829787 0x118a5e2c1f30649))) (q (q (w 0x1e4c1fe4bc788e6 0x121424485fb0e86 0x6a40694bc98d6a 0x61c1e04bcb8232) (w 0x3542b2899c979b 0x2f462e28606979f 0x127c42084d91085 0xc0c1e84843890a)) (q (w 0x2f562b4859697a7 0xfca5ebc3fb0bed 0x1ad452f4bd98052 0x7a45774bdb8d86) (w 0x27dc36184c295df 0x17da5eec0e109c6 0xb5c1334bdf8d7e 0xac5dd4be18056)))) (q (q (q (w 0x1c2c47e4bbb8bb6 0x2f9624884b897c7 0x2f8a5f3c4850981 0x2f642f24be38e12) (w 0x132c0bd8a1a97b3 0x2fa61b683c09437 0x5e45f5c0a901f5 0xeca5f6c4cf0992)) (q (w 0x2a0a397c72f05aa 0x1f643624bef87b2 0x2fce39f832097e3 0x2fd63a487d90645) (w 0x2fde2e285c90499 0x1bcc303821d125d 0x24be379892e97f3 0xcf25fdc6c30989))) (q (q (w 0x139c1fd84c50d86 0xfca5fec6f701c2 0x179c3578215089e 0x2ffe17f86690bca) (w 0x3006111821f115d 0x1a9a601c1c10641 0x1fc2cd4c0585f6 0x1b744b2407f8106)) (q (w 0x301e39a873292cb 0x188c51c4c098b02 0x302e0be81049473 0x8c36e845b07e5) (w 0x8242f485e7056e 0x2a4a606c5c50cd2 0x303e2e289a11736 0x26ca608c19f00f5)))))) (q (q (q (q (q (w 0x172c30149b385f6 0xc141344c138cfe 0x19fc2e58a92982b 0x30460d78c10982f) (w 0x1d1a5bcc62316f1 0x1b042ed4c1983be 0xaec2fc4c1b8642 0x13c43934c1d857a)) (q (w 0x3c408c4c1f87b2 0x13b42a18a189843 0xf8a612c36d1847 0x2722613ca270f1e) (w 0x23e2614c3d909e2 0x23e607a87050a06 0x2c3a615c30311b9 0x8741334b0f8b76))) (q (q (w 0x1d7438486c4985b 0x159c2cc4c2f8f3e 0xdc4467453d8a7a 0x175a618c30b119f) (w 0xc92619c4a70d7e 0x2a1261ac1e90622 0xda41a74c378cc6 0x1b7c10183309873)) (q (w 0x277e23089de9877 0x30f638a86fd04ad 0x30fe16682d103a1 0x14da620c71b0879) (w 0x310e24186bb14fe 0x13e601c84f90215 0x311610781fd001d 0x9b2623c36d10b9)))) (q (q (q (w 0x2fba049c2690126 0x7c1fb461f8c3e 0x312600d811897df 0xd1a625c0550231) (w 0x19fc3054c4d8486 0xbc0854c4f8b96 0x314e026827098a3 0x1a3262ac04f04e1)) (q (w 0xb341484c578c8a 0x316e05c800e98b3 0x9c21fbc45907ed 0x19e43914c5d841e) (w 0x29242644c5f8dde 0x1cba524c4031526 0x8f4301834702ee 0x31860ed87468e5f))) (q (q (w 0x318e41583651039 0x10a2632c06102b5 0x1312023c04707da 0x81c1384b2d965a) (w 0x15642a8843c98cf 0x15662a785368aa3 0xd1a634c02707e5 0x1aec2604c6b82ee)) (q (w 0x2292636c569128e 0x1062637c3d707ba 0x16e44fa4c7188da 0x1672639c61113eb) (w 0x134a63ac46d0332 0x190a63bc49901ee 0x344fc4c7984f6 0x2b463088ad093f3))))) (q (q (q (q (w 0x31ee2e682370c05 0x31f6049805304d9 0x31fe03b8053124d 0xbc463f801d04d1) (w 0x2f4200ec9270472 0x2dc00742f18c4e 0x26425e8c0c9124f 0x159c5df49918c66)) (q (w 0x81c5454bbf8ad2 0x31fe1818c529517 0xbc611e870305e1 0x320636886c70bcd) (w 0xd6a5efcbdf0989 0x4cc006843b18b2 0x16e430885d88267 0xf740f985da98b3))) (q (q (w 0x12407f81189907 0x89c5fe4c8580ea 0x3842718b8a990f 0x322e145835a9913) (w 0x2b662dc861115b1 0xed2646c5270b21 0x72c1244c8f859a 0x2ede2888bb69923)) (q (w 0x324e16682d50ca9 0xaca64ac6cf0da2 0x46c0a7835504e6 0x2a161008a84829f) (w 0x305a620c7191881 0x1c1463b4c178c52 0x276638289d898ef 0x2dba54dc4991535)))) (q (q (q (w 0x199c2b14b6f89b6 0x27762e289dc8ac7 0x30224e8c70513a1 0x18cc0234c098dfa) (w 0x18463088a00808f 0x4ca17cc2f91515 0x199454241338e36 0x29e18b80a69403)) (q (w 0x2c7a542c3191589 0xc345d84a8b8e22 0x2c7e3128c0e958b 0x269a4d9c66b1365) (w 0x19ac3dd49919322 0x269e1b683288f77 0x2f7a5d8c6231819 0x1c442924bdf8dea))) (q (q (w 0x298637c8a608a4b 0x22525eec6f917b9 0x1bc463648958df2 0x303e35a8c42981b) (w 0x2f223bfc6f30efd 0x1c045244bc98d7e 0x1c4c38a843c9493 0x2ec617d8bb09887)) (q (w 0x195264bc1311539 0x326614586630cfe 0x323a586c21d1619 0xcf2647c35b02f6) (w 0x326e18586f7044e 0x32762e681f9145d 0x3a64fc96d1195 0x66a108c1ff0422))))))))) (q (q (q (q (q (q (q (q (w 0x198421e419b8ee6 0x1d1a650c6670ee7 0xeca651c1e703ae 0x329663581d1059a) (w 0x329e3af876901d5 0x179a141c2830559 0x1c641ad4ca98cc2 0x179c22b87749957)) (q (w 0xc244a844578bda 0x1cc3e9477587a2 0x6540198108995b 0x19e03382b6995f) (w 0x30ca658c1ef0651 0x186c659c3d909e2 0xa361468caa996b 0x114e35684530d4d))) (q (q (w 0xc925dfcbbf0bed 0x18cc1f94cb78e7e 0x1b3424985ed0bce 0x1c6c4ad4cb98db2) (w 0x284a4adc3830262 0x19b421e4a13806e 0xb5415586549977 0x5cc4b483b5187e)) (q (w 0x25742e78cab0e32 0x1a4030843d125a 0xaae143895b0706 0x27da655c1970fd9) (w 0x199465d4cbd8616 0x32ae65583c48ccb 0x32ee10086650569 0xab432b81d30bb1)))) (q (q (q (w 0x8dc64e4cbf8566 0x3306501883a993b 0x1e72661c82b1112 0xe946614cc5888e) (w 0x7fc0fc881511a2 0xaac65d82b50566 0x1eec1c1895b050e 0x28dc39242ab92b6)) (q (w 0x1b04359833892b7 0xcfc35b83368d67 0x31ac1d1807a866f 0x28de1898aa2867f) (w 0x2a8e18b80d90679 0x32ee318820d1829 0x19ba661c227146d 0x81c0334cc7852e))) (q (q (w 0x81e113833680cf 0x182a664c1990e9d 0x3b41a34ab7956e 0x33360e582469997) (w 0x3a667c56911ed 0x7a465b4cd1892a 0x25c62b4897099a7 0x130219ecc010679)) (q (w 0x103c0834cd587f6 0x1e663a6879899af 0x22aa66cc78b06e5 0xf4c2144cdb86e2) (w 0x21cc2a8880299bb 0x1664221859a8aa3 0x20742e58c988887 0x207266fc7191116))))) (q (q (q (q (w 0x10ec2a84ce18cd2 0x18a423c84248aa3 0x153c24b8c9699c7 0x339e28087da99cb) (w 0x32662e587191931 0x9ba674c5310db5 0x31f2675c0950136 0x26462e28c451322)) (q (w 0x264225cc0270971 0x31144cf49918c4e 0x33b66238802933f 0x2592677c94b10b9) (w 0x339a678c5c50cd2 0x194c0e84ce78922 0x8242e288c48ca7 0x33ce389843c918b))) (q (q (w 0x180a67ac4f31419 0x7141234cf78d0a 0x222430f887299f3 0x33ee373888c8c3f) (w 0x213250ec6291439 0xd7c41d8cfd874e 0x1adc1918cfb0dda 0x90c47d4cff90ba)) (q (w 0x34063428c0891f7 0x340e184847d14a9 0x19b61f7866d0bdd 0x33fa682c5c90db5) (w 0x2dee67d86ed16f6 0x219267dc3ef0879 0x14da67fc6210c3a 0x126436d4d07892e)))) (q (q (q (w 0x342e67d85ea9a13 0x1fda686c5c50db5 0x213241fc83f06ce 0xd7c3fa4d0f86be) (w 0x20fe41f8d1186da 0x258a687cd0f10b9 0x2bc007496389ea 0x345601282669a27)) (q (w 0x345e0218c49012e 0x217a68cc04b00f5 0x218226fc86b09be 0x137e26f84d709d6) (w 0x181a4a2c2351289 0x26c3534d1b8486 0xc040d4876c8137 0x34764c188488edb))) (q (q (w 0x30120d4c1a900f5 0x119420c4c058c56 0x6d40d1807a9a3f 0xfc410a87ca9a43) (w 0x348e18486ae8f97 0x2372692c76d12d1 0x33844ee4d278092 0x34ae04a86a89a53)) (q (w 0xe2640e83891005 0xea696c0c3001d 0x133a697c4150e52 0x3a698c267021e) (w 0x2cc0618d33926e 0x34de066800e9a6b 0x3447d4d398172 0x346e2e68d1a91f7)))))) (q (q (q (q (q (w 0x8f42e681fb1949 0x34f60f0897c9a77 0x2bc69fc0bb001d 0x203466787ee9a83) (w 0x44c68e47ef901e 0x8f4381834718d6 0x203647b88028227 0x343c4154ccf8ad2)) (q (w 0x35160c385989a87 0x254c4108361102d 0x252e4a5882a92a7 0x31326a3cb871029) (w 0x35260078c4d8e06 0x144c07a80af0176 0x7a45674d4b893e 0x16362c684d29a9b))) (q (q (w 0x209a6a7ca171099 0x2fc4394d5195ba 0x2b744264d4b9a96 0xb7c12e4d5390fa) (w 0x2d165a287489aab 0x355e6128a170fe9 0x200a6acc19113d1 0x1b746944d5b984a)) (q (w 0x27a40e981e91112 0x200c0c88873134e 0x20ac6768d5b102a 0x1c243cf4d299a96) (w 0x12144a38b01167e 0x35762b48be69a97 0x357e07380a30645 0x35745b783ff127e)))) (q (q (q (w 0xaac6a0493f8ad2 0x343c6b1c94b1ac3 0x21cc49f887c9acb 0x4046b2888d179a) (w 0x142420585f10666 0x359626a8d290a1e 0x359e2dd863b0bb1 0x2f34612893f0ff9)) (q (w 0x166c17289e6927f 0x15a40c883c70886 0x2cac49f886b0ff6 0x21d23f7cbcd0fde) (w 0x33b43f78805184a 0x135419981011aca 0x143c284840b0be2 0x14ec3d847ef9a52))) (q (q (w 0x352a49fc5990886 0x20946ae83ff0f2a 0x143c3f7882d104e 0x1354694840b0a12) (w 0xc4419147ef8be2 0x328e651832893cf 0x34a60c0818f0e91 0x1fbc4414d4b8782)) (q (w 0x1af419147ef90ba 0x228c1374d658e4a 0x35a611e804f0c5a 0xd1a3f7c1130fdd) (w 0x1c0c4a386bb149a 0x35ae2b48a4d847a 0x15a443e4d6d90aa 0x35c6060800e9adf))))) (q (q (q (q (w 0x6444014d738162 0x35ca6bbc3c11aeb 0x35ee07a8d79989a 0x21ca3f7cd790fdd) (w 0x2dba4b8c87d12e2 0x4443f74d7d8ad2 0x2e4e1018b928fdf 0xdac6bfc2df077d)) (q (w 0x1fc61b687f09b03 0x355e3f98d570ff5 0x2d7c1e0883f1041 0x2bb241fcd570322) (w 0xf14221859b05ca 0x19e40cc875e9aaf 0x1da45e686b10782 0x357e1b58bcd1abe))) (q (q (w 0x6646c1cb3f17c5 0xfec3ce4d85830e 0xf142218d5705ba 0x355e1b78d588887) (w 0x1c2c33c8d850885 0x15a44a386b10e12 0x6445f44443890a 0x209c6c2c7fd1ab3)) (q (w 0x20041fd87f89b0f 0x36262a18a969003 0x2072073c76901cd 0x19e45f14d8b9b02) (w 0x1c94358818708ce 0x31d663a85990b2e 0x362c6c6cd611a9d 0x363e6b0881c9b17)))) (q (q (q (w 0x2052606c3fb1819 0x35926c5c82b1b16 0x21cc2818d870ad2 0x20ac676888d1ab6) (w 0xb940cd4d659b16 0x220a6c5c3bf0782 0x32426b2c85d1aca 0x2b7c1a34d918596)) (q (w 0x19a446882b695bf 0x5ec1ad83b29b27 0x1b2436684d302ea 0x324412481c50662) (w 0x14241a3840705a2 0x1fbc43e817581ea 0x21f2648c35d1aca 0x32466488d958e0a))) (q (q (w 0x35dc1df838b170d 0x324443e870502ea 0x200a0bacd650fde 0x150c4014b87817a) (w 0x35940ba80bd152e 0x3246062887282eb 0x220c40a8d6502ea 0x1c34392417590ba)) (q (w 0x34ca6cbc84b1acb 0x34ce05780bb0e0a 0x1c8c62f86731591 0x1aec53f84d29b33) (w 0x34cc4064d9b8906 0x127c28984d501ea 0x33b46bb4d9d82ea 0x2ec6cfc82b1aef))))))) (q (q (q (q (q (q (w 0x36742b28c77001e 0x144c38280f5126e 0x127c0ba87ef080e 0xe94515807a9b3b) (w 0x354c6a083a3046a 0x20aa6d0c1750a12 0x36746d08803184a 0x35466a888209b3b)) (q (w 0x140c4128d590ff5 0x208c60688269b43 0x1c3426188449047 0x209a6d1c7250d76) (w 0x368c4278569142e 0x34ce6998da0909f 0x13046d0c3fb10d1 0x33b46c283230d86))) (q (q (w 0x35bc05f888b1046 0x1fbc26a8d330a26 0x21ca411cd9d02ea 0x36842634d338a1e) (w 0x3d46b7888b10fa 0x1354699882301aa 0x1d1a411cd9d0fde 0x208c42e4d3383da)) (q (w 0x130435d87249047 0x200c2a18c749b0b 0x21cc44584d510d2 0x159463b8d7098eb) (w 0x24dc20380bd18ea 0x1fbc38285030a12 0x314289417582ea 0x3676411817518eb)))) (q (q (q (w 0x135405e880d10e5 0x36740ba8d6f0a1e 0x12920bac1111046 0x2f43fb85431b36) (w 0x140c2848853080e 0x1fbe3f784d50e0a 0x121405e8ae10fed 0x215463a850f10a6)) (q (w 0x5d441184d50fde 0x1ddc11641118222 0xb6c0cd41758e86 0x1dde1e083bf010a) (w 0x1fca088c1111105 0xeca1afc36306be 0x7e454f826705d6 0x255c13347ef846a))) (q (q (w 0x444446480d83f2 0x208e4f488148223 0x255e0f4897d1099 0x107a54fc8151112) (w 0x17bc2f586650b12 0x2b862b38b52883f 0x110e40a84431ab9 0xaac40e894b15e5)) (q (w 0xdbc4f44b539a82 0x309e2248c2693d3 0x2244439844310f9 0x17ec2dc88888887) (w 0x185c1e0835d1876 0x2f2c0be8c75902a 0x2c03d8d190232 0x87411f83a5001a))))) (q (q (q (q (w 0xd1c56f83f9080e 0x17c438280f51436 0x107a11fc1110886 0x4644828829083a) (w 0x205c2fd819d0b72 0x7144da86170766 0x201c168821d039a 0x3c6a783471042)) (q (w 0x1c1441f80bb015e 0x17c420383f901ea 0x8746ba8c74839b 0x2f40608347001e) (w 0x286c1fc81cd0162 0x354c08880f50e0a 0x18bc21241cd847e 0x3146cf423f87d6))) (q (q (w 0x73642e81cd017e 0x1fdc429854313c5 0xece27080bd018a 0x328a20fcb2b1a95) (w 0x110e1b6841f13ce 0x20aa0e6c1cd1105 0xdfc40e47f79ab2 0x20fe591884c9053)) (q (w 0x1fdc4018b531055 0x241605f88028fef 0x35223fbc7f7107d 0x3546bc483f81ea) (w 0x222c41f889112e2 0x1fdc05880c1018a 0x12720e6c815039a 0x73442e449d8a6a)))) (q (q (q (w 0x3d450d41cd9106 0x1fde26b88f68a6b 0x213a41fca171089 0x137c56e88191abe) (w 0x15a46cb883f0ad2 0x34fa41fcd51107e 0x24a2427c0f5126e 0x3c07681190132)) (q (w 0x2514216842b07da 0x31b250dc04f0c66 0x253c0074b5387f6 0x4641d181a89797) (w 0x20046c241a9874a 0x213e057884e9003 0x276449b8d17001d 0x31b611e870301ea))) (q (q (w 0x13842b48a4d0399 0x31d61fd8d84949b 0x328e4158d5b10e5 0x328c68bc0b31a59) (w 0x1c1407a884f126e 0x3544b84ca3839a 0x9bc31a883e92e3 0x67404b87ef0352)) (q (w 0x4046a08119046a 0x328c0e681110666 0x354a0cecca312e2 0x7340ce804912d2) (w 0x22420cec0bf1946 0x367c651819d017e 0x8f43818346833b 0x22446b5887c8353)))))) (q (q (q (q (q (w 0x29346c347ef817e 0x4440ce8c6d0fde 0x676441885d039a 0x137c43c8b5310c9) (w 0x87444e82668fdf 0xd1c10e89f4907f 0x31cc4c1883e90f3 0x20fe058887901e2)) (q (w 0x20fc3fc87f710bd 0x1fbc43e8569017a 0x219a41fc6310c1a 0x21ec433c871141e) (w 0x20fe318883f110e 0xc1c07889291841 0x227413848799306 0x20fe058883f10f2))) (q (q (w 0x1724652835703a1 0x20fc0ce4357846a 0x4440e684070a6a 0x21ee49b8d70907f) (w 0x22441fd8a3b01aa 0x2204436886310ee 0x6740588535107e 0x20fe2038111039a)) (q (w 0x83431880c11549 0x1fdc05e880092e3 0x1fde5a9856910be 0x219c443480189be) (w 0x1b446ca89711002 0x1fe2400c7050d8e 0x220a433c0bd11ee 0x7340ce883f1002)))) (q (q (q (w 0x20fe07a887a9003 0x21e448f820b04e1 0x102443cca1b0c6a 0x7340ce80b1107e) (w 0x3a43dc8010222 0x10ac48f894507da 0x30431a88f78162 0x200443d87050812)) (q (w 0x200608881cd033a 0x1ff605e89cb0ff9 0x1c0c11e8c6b1a39 0x6740e680c51002) (w 0xcc41ab800e9003 0xd5e021820d0dbe 0x219a3f7c7ef110d 0x219e2b484df18ea))) (q (q (w 0x8d419f8add1095 0x217a425c867001e 0x137c425887118ea 0x124021887d0ad2) (w 0xfec544484b809e 0x21dc43f88910c1e 0x218e440886d10c6 0xac0ce83571096)) (q (w 0x200402784070a6a 0x6740588111039a 0x1b44027897086af 0x1ff4430484b8d8e) (w 0x2f466747fd90d6 0x137c3fe87f710e2 0xac42588630fde 0x6741ab8705009e))))) (q (q (q (q (w 0x3a1abc1cd1002 0xd1c19f80ed1a76 0x3141ab8703047a 0x73440080430092) (w 0x21e44284357833a 0x102442a856918ea 0x215c42984ed107e 0x674058835710b6)) (q (w 0x215226fc111039a 0x67426f87050766 0x14d21d9c35710ae 0x101c5a988550e0a) (w 0x216c1d9804f10a2 0x214c27681cd0222 0x35b2088c35710ae 0x214c27681111af6))) (q (q (w 0xd5c42b81cd033a 0x446446819d018a 0x2d620cec2271aa9 0x176a0e6c75f05ca) (w 0xd84426435787c2 0x8743024361903a 0x7343a143b38ce2 0x19e407487650ed2)) (q (w 0x225c18a831702ce 0x89c4658c9f040e 0x81c35984be839b 0x12fe1138617193e) (w 0x181c30081c51735 0x38c1f088a689bf 0x1ae4384833b0bb6 0x1ac4391856d0d7a)))) (q (q (q (w 0x15b622585de8a6b 0x21a23f7c4410945 0x1e641ff47f78c42 0x20060c38cc88ffb) (w 0x20fe16f836f077d 0x212e172818f0789 0x197a428c22718e5 0x24341ef87c78f8e)) (q (w 0x19c455b485392f6 0x1af44b687230aca 0x1c0419b833b043a 0x215e501888890ab) (w 0x29a442ac0d510a9 0x18ec637485b8806 0xc5c39f87230bb6 0x218635e86c1062a))) (q (q (w 0x2efa1abc1eb06ad 0xf1238fc7090e3e 0x219e0cc886385c6 0x1c8c6cc867310a6) (w 0x24341ec83df0e3e 0x1c7e2dc860f0ace 0xb9a435c1ff1299 0x2ebc19c486d8112)) (q (w 0x21de15d82bd10e3 0x10f243cc2271529 0x353243dc12d1916 0x22d421e487f89d6) (w 0x132a440c00f1882 0x5cc09a488781e6 0x121424480e8826b 0x229e1f685ee9123)))))))) (q (q (q (q (q (q (q (w 0x213248fc4450f8d 0x100c42a494d936a 0x3144154855927a 0x2186128886093eb) (w 0x212c0728223157d 0x1d3a50dc33b0672 0x19ec3ce87d508d6 0x4d609a835a88d7)) (q (w 0x1822526cbcf0e49 0x33b4455495b92b6 0x12fc0e64a69817e 0x7fc00741cd8c2e) (w 0x16545f18724897f 0xb6c1718a190a82 0xdac5e683bf0782 0x6441b783c09513))) (q (q (w 0xa0e1758282956f 0x299a175c2091901 0xefc522821d05ae 0xb043af4a67925e) (w 0x1aec44887230ed2 0x2242ce4abf894a 0x1ac25a9c199078a 0x21b25acc5410f3a)) (q (w 0x21b61e2859d057a 0xcea5dfc56b1a89 0x2d4c5df8339157e 0x183c4f54abf89da) (w 0x2a26544881c93d7 0x200c5e7c0bd1055 0x4044fe8abe98db 0x2a2463649fd8a86)))) (q (q (q (w 0x31b46c68d769513 0x27f2544c4ed1512 0x27f641d8a8909da 0xd6c61f81730769) (w 0x2a2636486cb050e 0x21cc08889fd10b9 0xfd61fa8be493fb 0x27f40888a691075)) (q (w 0x4464fe80c51056 0x25ca3b0c74d0ec1 0x7bc52249fd8c36 0xaf458b819a94d3) (w 0x220a55fc3c1010a 0x1e4c1ff41118222 0x320601b8c00987f 0x2232645c0c31239))) (q (q (w 0x187466941118222 0x13ec3f487e4993f 0x15b6223856c8fd3 0x159e38585670e49) (w 0x1c8c651c63b0f3d 0x1c4590807e994b 0x1d0c3a98765007e 0xc4450684a707c2)) (q (w 0x1ec2038c6c3061e 0x17543a986c50e12 0x2c8650684a7007e 0x2c8435d8b111639) (w 0x65c4e68a6312ea 0x1c419281df178a 0x2c860cb89cd14c6 0x103c2cd8d5d15e1))))) (q (q (q (q (w 0x1d943c783e50822 0x129c00a8743144e 0x2bc6361830f0622 0x33260e082bb1409) (w 0x2f860858be10789 0x3292667c86d0e45 0x1c464f802d0fb2 0xc942a086bd15e2)) (q (w 0x42c4e6893314ee 0x333a038cb01032e 0x2bc62528bbf0d76 0x33845504c9f832e) (w 0x1504590888912d2 0x32ac16b825b193e 0x2c040cb810b06d6 0x2e02590c83b03a6))) (q (q (w 0x4c0f480330072 0x327e24286c49703 0x3322590cb2100e1 0x2c8419c8cab12ea) (w 0x42c038831f0026 0x220c3f48197139a 0x1fb46768cef1a1e 0x22ec3f640718222)) (q (w 0x21cc08880711106 0xc7e1ef84aa80e3 0x2c863a387b70a91 0x48a0a0c0590281) (w 0x2a82652c4870912 0x1b12550c9690602 0xdca655c7d9091e 0x1d5c3d64cc98f0e)))) (q (q (q (w 0x2d3c208846f007e 0x12ac2ce810b0106 0x1c442e475789de 0x1ac431d891e80e3) (w 0x25ec38f82a30b36 0x1d5a38fc3c115c2 0x1eb6484810b002a 0x12aa667c4ef0215)) (q (w 0xc4c2f94cd389de 0x18f45a481231582 0x15a45708ac91b32 0x1d7c3b787490ece) (w 0x1c8c0cb84ef0ad6 0x1d643848a3c8be7 0x11bc3d487a70f62 0xdd43c587a48c7b))) (q (q (w 0x1e2e38687090e16 0x2b063c58b5705cd 0x17741f088d90215 0x1aec3f7878a8bbb) (w 0x18f42208cd28fdf 0x2d5c01c8cce96af 0xf043f7872310da 0x16745df8b5315c2)) (q (w 0x18f23f7c4ef032e 0x2d3c085863d8822 0x2efc2ce8b531212 0x65c2778ae10fde) (w 0x15045648b588fdf 0x15ac30d85dc90db 0x1c242dd87250bb2 0x2d3c31e45dd90da)))))) (q (q (q (q (q (w 0x18f6277810b0956 0x2cea436c2ab16cd 0x1ee45034b4f92ea 0x1aec384870b0f73) (w 0x22f25abc72516a7 0x15043c54b59859e 0x15042f94ccf8fde 0x1d7c3c487ef06ea)) (q (w 0xb7466787250ad6 0xb9645d8b8305ca 0x205417285430fdd 0x205416f8b8285cb) (w 0x44403887ed05ca 0xe4310826285cb 0x17ce381888a86eb 0x15ac56080810215))) (q (q (w 0x15046678725078a 0x93c3f783c10a86 0x1e263f6819709de 0x2b845df863d0b39) (w 0x222a31ec19709de 0x1c7c2ee4237846e 0xa8c31e89e11112 0x219c1e28ae105b6)) (q (w 0x13bc0cb83c106ba 0xb9412787890fda 0xb9608880711056 0x364a2eec6690d5d) (w 0x84c198463d842a 0x2d4108471f86fe 0xb923c4c38b0662 0xb9638e83b9093e)))) (q (q (q (w 0x1fb23f7c02307e5 0x200a433c3b90222 0x2d44918ae196ca 0x1c744334b659006) (w 0x2efe12d810a90cf 0xb940cb84ef1706 0x15ac5604b8390ce 0x150c2a0878b0e4a)) (q (w 0xf14085897515e2 0xf1414f819709de 0x219c5c181970782 0x1c741dc849f00e2) (w 0x1d4401f407185ca 0xb961018960807f 0x1e2e51b8b0d0e45 0xb9a433c1930eb5))) (q (q (w 0x1c44414961857a 0x2b06414884c80e3 0x136624284d919a9 0xf0a487c635121d) (w 0x271444443c385c6 0x35ca4e2c87d09e2 0x2bc638280f5126e 0x21a4288804f121d)) (q (w 0xf0a586c5f10812 0x1c21e1c36f031e 0x195c4bd4b83961a 0x13c31988f6999f) (w 0x17346b848f78a22 0x46411c88de99a7 0x351607981189a7f 0x9c4163898311be))))) (q (q (q (q (w 0x18d4027851104da 0x2ae63808ab89a93 0x1ea6a5c23504d1 0x314e31a898318a6) (w 0x260c629823904d1 0xbc00c4d4d8c6a 0x362a00cc05b03e2 0x354659583c102c2)) (q (w 0x21ee43d87190879 0x1f626a9c54f0aae 0xe41304d55802e 0x356e44f815a9ab3) (w 0x12fe19880c1097d 0x357e40180b515c1 0x325a2e1c1830b85 0x60c4334d6b8936))) (q (q (w 0x35b632385d090cf 0x1c924d1c7051345 0xaac6af4d759aa2 0x1ee26bcc8031aef) (w 0x35451d47b98d76 0x2c9428d88fc9af7 0x361e0c581049b0b 0x2fa26c6cba70675)) (q (w 0x1aec6c14be98316 0xca46aa83229b07 0x365607c807a9b27 0x3332254c6bf0951) (w 0x127c2a84ccd8596 0x346e3818d1a8aa3 0xb926a1c3b91a85 0x164c3f442e58dbe)))) (q (q (q (w 0x18265bd86088fd3 0x2312678c62319e1 0xe0c43d48c58c46 0xdfe1bf886a90f7) (w 0x1362435c6f518e5 0x1b7c38f44d98dea 0x31ce1c18d528e3f 0x32e23bac7370ee9)) (q (w 0x2dec50a4cb9886e 0x214637c8850942b 0x21e2378c6f11ab9 0x1c0c68646138c26) (w 0x34363818d3a90f3 0x1cba35ac6b51b35 0xf7400c472f8e06 0x53e0a8814e8033))) (q (q (w 0x256a0a8c6f310b5 0x1c0c47d485b96f6 0x1bc626b86f08e07 0x21e2309c6f70c25) (w 0x186c49548798dba 0x58c4b6833a91f7 0x1af419d416582ca 0x1272495c15f162e)) (q (w 0x141420340ad815a 0x1bcc5d789f6893b 0x2ebe012800e92b7 0x34ee0b180a1194d) (w 0x354e43e80f50fd9 0x1c8c33d864112dd 0x98c0c7803c9abb 0x79416f89e915b2))))))) (q (q (q (q (q (q (w 0xf630b85b906ae 0x21a225fc0b1097d 0x195c2968cb314fa 0x3c143837f026a) (w 0x21a21bfc0b10182 0x1b241bf452d95b2 0x237c4688565097e 0x20a41d183a50e4a)) (q (w 0x214a53ec81d0dce 0x19cc3e881d9090e 0x21345a487230e8e 0x1d541ab803d14fa) (w 0x1c4444841f0b72 0x29f609c86e70c2e 0x17ec26d84f107f9 0xefc0c082511b06))) (q (q (w 0xf4429884b0782 0x222420f87950eaa 0x29f435c87090e16 0x2e1c3738b2b0c2e) (w 0x13c409d84aa807b 0x9fc43483d306a2 0x17243be862f0bda 0x58403981bf05ca)) (q (w 0x212c1e0800f0ce6 0x2c406087230e4a 0x338438f8213109a 0x1b9c595883f103a) (w 0x207209dc03d0dbe 0x213438f827f907e 0x2e1c01e813b0e1a 0x4d4299835a807b)))) (q (q (q (w 0x3041bf800f050e 0x1b2446f88d10162 0x12fc44483a3074a 0xdbc426881d0e3e) (w 0x1b9c038813906c6 0xf430b8b8706ba 0x2bc44e28b82807b 0x25c209dc8150dce)) (q (w 0x102447b80b1160a 0x1b7c40a8af10182 0x1b9c038849f0276 0x183c432413b8be2) (w 0xf409d437f8c2a 0x90c517403d8fda 0x1b2c05880c1001e 0xcbc40e8829097e))) (q (q (w 0x20fc40e8829097e 0x9fe5bc827e8277 0xc6418d83570e8d 0x1cc3e98d5d0d82) (w 0x212c1e0841f0302 0x213438683631656 0x9fc444861d0276 0x1fb45c3888b0dce)) (q (w 0xc60188c808277 0x2eda073c00701cd 0x9fe317804507da 0x346c014c029001d) (w 0x171431189dd0bca 0x1245148118865f 0xe8c4c188df00f6 0x69461044bf874a))))) (q (q (q (q (w 0x18cc645893a8a67 0x214e2e38ca88efb 0x3844ad83b3066d 0x21961ee84148767) (w 0x316a46fc4b9124d 0x2fec4fb48f78972 0x1c34526896a924f 0x1e2e379878a938b)) (q (w 0x33ea493c0e1124d 0x1c6c36d4a298e36 0x293633385e4945f 0x29f63ac87a708e1) (w 0x282a578c0691ab5 0x27da505c6df041a 0x2840824b838626 0xf9e1f3843c97f7))) (q (q (w 0x34e25eec56917b9 0x18cc10685eb0b92 0x23c2640c3eb0dba 0x8a450244e389c6) (w 0x8ae19c833b0456 0x20ac1ec81ef1835 0x2ca439248f190d2 0x7a41944b298f62)) (q (w 0x32a602789409917 0x1f9209dc03d0275 0x1c741dc811100e2 0x44c25f4cb38dce) (w 0xf440a888b0c56 0x12fa089c82b0276 0x144422188150c6a 0x44c1b68c1f10d2)))) (q (q (q (w 0x34340768d70897f 0xf444588150352 0x20ac38e83b90276 0x32cc44484bf1a9e) (w 0x2e1c3f6403d8fda 0x200a25fc82b007a 0x346e6c08d0d9b1e 0x207410d863511e1)) (q (w 0x12451f806100be 0xe8c1d2807b08fe 0x17e40a81ad063a 0x186c4458d6910d1) (w 0xefc16b805f0c1e 0x346c4018d63102a 0x1fb465984bf063a 0x2afc391405f807a))) (q (q (w 0x343c1df884d0e1a 0x164c1dc805f18da 0xf43f686e71966 0xa8456c403d9112) (w 0x18d4356405f8c22 0xf1409f84aa8437 0x111447d413f877e 0x104c20a8a7d04b6)) (q (w 0x6043ca8a0f0802 0x212c30e83c1083e 0x73416e83d909e2 0x107e37383bf1076) (w 0x21f425fc539152d 0x2afe0a885ad11e3 0x1c9435887090cf5 0x11e43e98abf0aca)))))) (q (q (q (q (q (w 0x60443480730a22 0x2cac1e0841f02fa 0x734445884b0b26 0xcda20fc6e71076) (w 0x59c2b8833b10c2 0x25cc33d87d50e9e 0x1b9c30e87230e4a 0x1ae458583388ae3)) (q (w 0x4fc16e85710d7a 0x187442584f107b2 0xf844b945718dce 0x38c474867b0e8e) (w 0x1cc51d86570fa6 0xb5c16e83ff0d52 0x2ccc5a283c50f2a 0x2ae443e84850ae6))) (q (q (w 0x1c8c39286710aca 0x15c443486291096 0x1f56373861d1116 0x94443e8a1b0a69) (w 0x87410f83c512ee 0xcec19c8b3301aa 0x1f5435e86bb0e12 0x222c2b888690c52)) (q (w 0xada128c6e70c3a 0x10f43dd88d108b6 0x160c36c8ce309be 0x54442a84030af6) (w 0x94426d887d0e02 0x21a428884790c52 0xd8c4268cdf0ae2 0x734445841f06ba)))) (q (q (q (w 0x93c41f883b103a 0x24ac6c541518dce 0x9463738b2b0782 0x10f220fcd1b12ad) (w 0x107c5e7453599be 0x1fb465981511006 0x107e01e883a82a3 0x3524058894f1135)) (q (w 0x21a45868635009e 0x1b1202fc2d700be 0x15d41f08485174e 0x19ec21985bb12e6) (w 0x164c373872500be 0xf7c32d85d680bf 0x1c8a219c6b917c6 0x1f043e9843300be))) (q (q (w 0x6043af80730eb6 0xefc1e0882b05b6 0x1b9c1b783c31156 0x60443b82e680bf) (w 0x1b9c1df83c1031e 0x2f04544800e8303 0x63e10280c10162 0x63c219c36d1055)) (q (w 0x6041ae8363109a 0xee440a805f103a 0x246c43e405f8e3a 0x2edc20183d30303) (w 0x21a4288804f121e 0x183c30d88151116 0x2f3a02fc05f0c1a 0x252a0c7c8031156))))) (q (q (q (q (w 0x15c64018297017a 0x207405e8d611a85 0x17c0c788030ae2 0xf40a887ed1966) (w 0x24ac3bb403d883e 0x325a02fc6e70782 0xf44444151991e 0x18d4654403d90e6)) (q (w 0x107e0f68328831f 0x3c13780ed1a7d 0x13c29989451306 0x9fe318851104fe) (w 0x2c5a299c20d1a91 0xf042c9819b16a6 0x364c393419b8dce 0x66c69481130ae3))) (q (q (w 0xefc1e082e305b6 0x32cc13f886909e2 0x9c2089c7ed007a 0x4fc41582d7041a) (w 0xf4c2c9805f1156 0xf4318804f176e 0x299a02fc7ed1966 0x44c41d803d0c62)) (q (w 0x20aa09fc7ed009e 0x21f409f819b8a66 0xf4659805f09b6 0x4fe089883b0fda) (w 0x25c406080b11609 0x4fc455882b0dbe 0x1fb401e81131076 0x21f4533819a8227)))) (q (q (q (w 0x9fc41d805f09b6 0x18c43f68cb3009e 0x2784415405f807a 0x34a409c8571071a) (w 0xf040b082db0eee 0x21a42788725077e 0x44c426870d00be 0x32cc2c983b9052e)) (q (w 0x24ba02fc6e7007a 0x244441d882b043a 0xbec027827f031e 0x29c41e987268227) (w 0x21a427886310412 0x4fc38f882a827f 0x1c8c58b8960827f 0x21409f884d0e1a))) (q (q (w 0x207408983bf0782 0xf4659824f00be 0x205202fc6e70fda 0x2a82089c05f1afe) (w 0x4ec426882b130a 0x35d441d896d0e1a 0x164c40182511aa2 0x17c40a86e71966)) (q (w 0x44c40e803d19c2 0x73409d883a827f 0x4ee3738b791116 0x4ec4158443027d) (w 0x17c40a8113103a 0x2f642f3405f807a 0x4ee22d87ee8227 0x82417d82b714e2)))))))))) (q (q (q (q (w 0x20544a586310cd2 0xd745b2413f86ba 0x2cea0cdc8150dbe 0x1c944458b2518be) (w 0x13d403885930e1a 0x5f44df41cd8dce 0x115c31781451082 0x31c5b385c9172a)) (q (w 0x84c5b181cd0fea 0x127c080866916f2 0x84e1b086df09ea 0x2074128c8031aee) (w 0x1b542b18c4084ff 0x18bc1728d5e88af 0x80c46485ea88b7 0xb3460782910b92))) (q (q (w 0x19842a7813106b6 0x18bc22b845b1942 0x2cea22dc8030dbe 0x2d4c39187250582) (w 0x9841e281830326 0x116c43486210072 0x84c128827f05be 0xd7427a80710b26)) (q (w 0x1c7c40e42138dce 0x84c1b1836f109a 0x200c50588148427 0xd845ca8d5e84a3) (w 0x9fc318881484ff 0x2f0440e425184a2 0xd8c1b7884d102a 0x84e36f821304a2)))) (q (w 0x4b44b481b118c9 0x24cc00785391076 0x13d40e9821513fe 0x2a6a128c2ab06ba) (w 0x3c43d887d0a72 0xfb41f4891b0956 0xaac3178a7107a6 0x4ff))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220454363217924),(12,3726571090403085459461),(14,70125077104573321095487640),(20,108312969625746),(24,22064925534484117701410825),(30,1026937271796375576),(31,14314997682363089100804),(32,62870636635070970534658181),(35,8449545644995675234437),(47,7821991491139132686360),(51,71333560125763489614766213),(56,1008876143438897217),(57,222654191878160),(63,436900846807162889),(73,1044928033423917201),(75,1450145),(77,9445804952208547651729),(83,382836206641291283),(86,117661972979867),(107,382823562593116179),(115,16321753078515690612342788),(126,1108003168359596184),(136,1144037463540572278),(137,604186074354943536047022768328),(138,13423091849),(153,986391685037916307),(154,75565907353110006476275858),(155,4462669911486872444990746554245260),(157,116561655931021),(159,69218825493243658984988712),(160,2213811968422510280721),(162,8117522257818525302825),(167,4787195889158277701776605744422962),(168,345768427629214151516081261221994000785562),(178,572022027553333275),(181,819743653069250706),(182,11476934800),(186,16322195845417702990692356),(192,14361993284),(199,905323042515001497),(205,1031423824564125724),(206,31435871632023758079074340),(212,127005875314838),(230,569490804602286949873769193488),(250,30224768984008544149979140),(251,48382873903121),(259,56628540153878),(264,99517413499026),(265,69217681466296089392422937),(269,9445804936813304217769),(277,35667111955636213795389444),(280,8523395679382683590806),(283,92919941062758),(287,8449581680390435315910),(296,38053715384545905310280076955130175513),(299,9224480056518695936215),(318,58827831795738),(319,4645228933009333245339214577074261),(321,56826413392396192471875724),(326,1058449279075770522),(332,17114718310),(341,102815948365981),(370,1062977070777671843),(371,1807988108998335512592),(373,9113754549483296104617),(374,106114751766686),(376,1040457421293019305),(380,779215655408902277),(399,454914145805574221),(407,73753182900152591858458770),(411,3691298838),(414,2393460521748304015173008079585284),(415,1107988324952621200),(425,36874451373274903599095827),(427,3837377684775725506565),(431,810733699196231739),(432,102266124640317),(442,328789163828871193),(443,1153027620096893088),(447,125357748199527),(452,106115556016156),(473,70126220825193096992448537),(481,35737148039185),(499,1053962173867958469),(506,604183656060523896177241456840),(507,1067478470241067140),(527,32988905971717),(536,9003074083389556687011),(537,98960409075741),(538,222658218901580),(545,35737685008413),(552,1153052361323290800),(553,1153052362061488304),(555,1130537662258159803),(565,274854729019146898384798203934),(571,1153052360249286801),(583,14647120165776485146642),(590,1035951623917723847),(596,54432000286788),(604,9003002018649834406021),(607,14831771733),(613,999917878962077846),(616,1044961020786090153),(620,463922444504834121),(623,609136625549358428175966994597),(625,4685909894469454659609),(636,436889298781077529),(653,52232909946965),(658,409875950307074077),(662,900776557101621284),(666,981896881502994476),(670,4685909893919765954589),(680,121510733455388),(684,75566165760667020611002522),(686,123160135106716),(688,995415378645057565),(689,1099004218328064201),(691,69826908004443),(694,468429892825489444),(710,5152341173534742342002605238239382),(737,1783461189653897241),(750,9445777926760881848493),(756,8707903660212067082409),(759,1062977070777794724),(761,16577388646),(770,1071984270166769830),(772,3691421718),(776,486445391383535689),(777,495452590638030889),(783,1026937268172398633),(798,8449455557607280443525),(809,9261323995170582331555),(814,4021867644610805334060),(818,130307497607341),(822,8560320691627646886052),(856,8523726942),(857,6644228134),(858,9076766467046702571603),(888,572010484829167686),(897,1040449173949014168),(911,125906632220845),(915,396363501016678453),(916,3837319124235667931153),(919,636371306413636790925481402537),(927,486445941139071012),(928,213862125879372),(929,216056316706820),(930,27202085455049552476389380),(931,218255339962372),(932,217706389553168),(933,220459195646028),(934,224852409729028),(935,224853215133712),(938,3252489),(939,29319845709392280750858244),(940,213858098855952),(941,215507366297616),(942,14757800630218742456338),(943,220455168622608),(944,27204004159657835187290116),(945,19608344260406572436241149817239355408),(947,3252503),(949,3219739),(950,905318643394617489),(952,3350811),(953,130307497607372),(954,140200686092448),(956,3252519),(958,8449568162991865888921),(959,69823915596823941863628825),(961,14905257468874591666192),(962,50583441154067),(964,134152566710429),(965,609136625549358389139276783671),(966,116012168577221),(968,3252549),(970,3252551),(971,3285319),(972,179772432990212),(973,1031417784297619619),(974,4095654622005155168302),(975,217710416576588),(976,191871893323852),(977,3187039),(978,224307486343244),(982,240188176162224694735036194841),(983,3187055),(984,216061149134924),(985,423386199433338905),(986,807172572763133262769930436646),(988,37178380095288521704251420),(989,15906586797),(993,986391133604241540),(995,490950639540076588),(997,8707894651364685750405),(1000,4501537034272000925731),(1003,1416263397510015110796392331549878651709440004),(1004,218256615301124),(1005,8449599696438547857609),(1012,116558433886297),(1016,6346382558636177530924),(1019,13422633001),(1022,3763460089244863840260),(1024,1842025578270933025),(1030,6383334649110935617672),(1033,126457260343401),(1037,97318120980524),(1041,756640475553046560),(1044,103916399665196),(1051,14362787959),(1054,17047142519),(1055,35737148137501),(1057,68916151253383460843855930),(1060,1040432131049070728),(1061,35736879603729),(1063,9076766458801640677529),(1064,3800484190580187258921),(1065,1099007517265797284),(1067,125348016988201),(1069,609131789255712062669834346549),(1073,35737148063761),(1074,31435797948640151952490501),(1075,1765446791144415257),(1077,463926292795432998),(1078,102816485318813),(1080,572022031244517414),(1083,572022027553480751),(1084,9224412494277075681463),(1085,8043699253277296402579),(1087,3726679198787327926313),(1088,609140252437497739804618801284),(1090,8117522257819062239384),(1091,8191327264457341788313),(1095,7416383839136856023180),(1096,10256772556582583205911),(1097,117657945514073),(1098,423386749323370518),(1099,495453140528062505),(1100,3726656682439264059465),(1102,99517145063570),(1103,123706736386205),(1104,9445804950009054306449),(1105,11878801468),(1106,3911115109376611991556),(1107,8707908163812029923461),(1108,105565600006289),(1109,4026982453),(1110,32989308690468),(1111,1697253593662491852804),(1112,3984965149814423920681),(1113,486445391383207977),(1114,9224480056518695936147),(1115,53330676514845),(1116,9445746397716004733073),(1117,53330676514841),(1118,584378427639960483573290868876),(1119,4027015221),(1120,454896551270432809),(1121,1044928033423827089),(1122,1099005318040756393),(1123,1044961022799421613),(1124,108307801612370),(1125,56628540227625),(1126,126456052408487),(1127,454892702778368029),(1128,11879686302),(1129,270245118056177705),(1130,9003074084491283210404),(1131,70125409069397757016703121),(1132,21762362033678585266511876),(1133,617041529609068566),(1134,12953510032),(1135,73752592536779443454361757),(1136,9076798002144061595846),(1137,117661167190105),(1138,1053966022695551133),(1139,8634089657920746111004),(1140,486445941138989091),(1141,9076798002144061595798),(1142,1004372544080232558),(1143,31435318297265438485454873),(1144,14832812117),(1145,9076870067985375895718),(1146,3579091739248066830365),(1147,73752592536779443454517410),(1148,968391031162069145),(1149,486444290798067748),(1150,3911115109377417396240),(1151,9445804950007913652393),(1152,8449514108801221181593),(1153,16443154516),(1154,14295441436),(1155,9445804952208547520681),(1156,53332018757661),(1157,117108861247620),(1158,56631627382820),(1160,69218419556783805007446152),(1161,7121258459103539544200),(1162,27204003916433218269806615),(1163,9408839395470833500310),(1164,47834460618777),(1165,5839167556),(1166,1031449123533037700),(1167,490950639540117548),(1168,102258675392541),(1169,1098981675319500963),(1170,106114751733918),(1171,4353827965996116664345),(1172,1107986124452839568),(1173,572022027553349663),(1174,12953542800),(1175,69822679785510),(1176,3691421734),(1177,3691421732),(1178,8560050448707338371116),(1179,1107986124989816982),(1180,70124191579785292424700040),(1181,8560320698775009566884),(1182,8523368657784919367830),(1183,118780872923781789647544352),(1184,1044934630963486856),(1185,9003074085041173471428),(1187,69827176439895),(1188,125905692598408),(1189,98967589756989),(1190,102258943828009),(1191,1044931881915932808),(1192,17114341520),(1193,837768498280669245),(1194,1022374296796299300),(1196,16845856894),(1197,572017631654502425),(1198,17114292368),(1199,9224480051571094888658),(1200,4095397884937202024464),(1201,116561655046169),(1202,8707908163813708046537),(1203,1044931882318635144),(1205,69822948237334),(1206,8523595827),(1207,571990141984718890),(1209,499958389490360388),(1210,4362215433),(1212,25993897523213369436422148),(1213,59380540940324),(1214,35738087759908),(1215,12953460894),(1216,1099007517265797316),(1217,11879653534),(1218,90713736257586),(1219,9076811514592278274246),(1220,1108014716520554694),(1221,8560320698775009304709),(1222,1040457422299799716),(1223,73752924596188818204934349),(1224,604184563086857917589934506130),(1225,1098984424501321892),(1226,1031430430090764452),(1227,3800358072196287201288),(1228,3837386668332997222436),(1229,3800484172986323378212),(1230,8191327264458147430550),(1231,8523427183136846692498),(1232,1040457422434017446),(1233,118209782268057),(1234,4949482416688578056022602984767652),(1235,35737684967453),(1236,32439150157865),(1237,73753035317191153861034117),(1238,40134926082070),(1239,128655344099495),(1240,531457195314110505),(1241,7564011842069960360093),(1242,35738087694377),(1243,9445795929614049476777),(1244,73753182900152593737392292),(1245,9261328500421825994916),(1246,396356902134743065),(1247,382846103252631577),(1248,3579051196402905620505),(1249,454914145805574217),(1250,534855084482621865784955592759),(1251,454916894853079113),(1252,3837377679278167588900),(1253,454916894383218717),(1254,436895897461399574),(1255,752158315597078564),(1256,7969961829224420925593),(1257,486445941273698372),(1258,35738154672153),(1259,35738087563289),(1260,118209782268051),(1261,31435318265738591692202009),(1262,1099008066954502308),(1263,9003042556543501631629),(1264,125906699329705),(1265,50583441170517),(1266,436884902009765917),(1267,4026966035),(1268,292758717542432797),(1269,531485236082286662),(1270,436889298781052953),(1271,125907034874029),(1272,1153051260939010159),(1273,3579082729849251667993),(1274,14295441460),(1275,47832447205401),(1276,9076761955202013356184),(1277,752158315597078536),(1278,499958389288804420),(1279,414379549934395428),(1280,8671001142324062691491),(1281,55529028624425),(1282,16624427273292065200537604),(1283,67626139844693),(1284,3800475185030400983044),(1286,454911946580967497),(1287,55531176370249),(1288,83019033739289),(1289,31435650374687562276347921),(1290,30240126844950),(1291,4362559541),(1292,414379549934452789),(1294,1148544913740734662),(1295,396347005456244744),(1296,8560194570494699421849),(1297,396364599655604232),(1298,4353877509441516658758),(1299,213857293451268),(1300,9261319493223376789691),(1301,110512261349521),(1302,134705677983913),(1303,9076897086833690296507),(1304,56826413396899792099238028),(1305,131403183644834),(1306,9224471039423098273975),(1307,69822948237350),(1308,140203236565190),(1309,4353827965997123420182),(1310,572024230805069871),(1311,62870636635070971071570060),(1312,7969961814378463568008),(1313,17114259600),(1314,32989040255012),(1315,270246217769132073),(1316,38552297673995191534375228919312760950),(1317,8560284664479895593158),(1318,9003056068993060806852),(1319,9076793500193768792262),(1320,131400163344502),(1321,131407546130650),(1322,9445777922363506688176),(1323,91817140215858),(1324,8560262142083443769353),(1325,454896551404675113),(1326,9445881512850846253229),(1327,35665341045682191739256836),(1328,47832447107097),(1329,46731391868936),(1330,56628540252201),(1332,454896551404675117),(1333,8781690636508180324518),(1334,38387305910397901178519568),(1335,9224480056517621768355),(1336,1044961020786090148),(1337,1071986469458567338),(1338,8191327264457341984921),(1339,414377898519330841),(1340,117657945448533),(1341,4482927558662444386088048768786577),(1342,3542139695506580029456),(1343,122604070322294),(1344,9445881507354093740233),(1345,468429891147571241),(1346,3800295016303744548899),(1347,3837386668332527419400),(1349,4685909893919564849181),(1350,4353823444802960932889),(1351,25993159635432724009992196),(1352,4353854987594887520281),(1353,8781695141208057897161),(1354,4353927054535982620710),(1355,6174728277),(1356,109961364119641),(1358,8191345281055680061594),(1359,1026922980896677941),(1360,8707705476538151764125),(1361,531454995149824019),(1362,604184865318429938479321612420),(1363,3763523139640452431888),(1364,3837170490052855488520),(1365,17281079589159103469449283220818427908),(1366,414379549934559237),(1367,16624242828369326241873924),(1368,146090526637718666236546646020),(1369,3136275280045185146885),(1370,38385571736285695195611140),(1371,53330676391965),(1373,30528623955072464741277704),(1374,1098981675319533731),(1376,103915996004396),(1377,3837107435809445978117),(1378,3959857181),(1379,436897545118228497),(1380,38387305919409498479771664),(1381,5638727773255976118991888419274760),(1382,549471593823551514),(1383,3726638666390681493540),(1384,4353895527687310065702),(1385,463926291654434857),(1386,3763460089245669244944),(1387,1837526928593756245),(1388,463926292661215268),(1389,887266307975430180),(1390,69825498636347),(1391,9076834012795984167062),(1392,99516675145756),(1393,436895898602283033),(1394,3837377679278167367685),(1395,83019033681928),(1396,609121811521973575024938000392),(1397,185269991129092),(1398,3911115112128210075664),(1399,486445391383273513),(1400,557139516162511770929199292570),(1401,32988905971753),(1402,40878466961410817424006821977403351122),(1403,436896998315237401),(1404,1071984270166646947),(1405,8227779330014840504342),(1406,75322452344857),(1407,40878588658345829868817308748528033828),(1408,53332421574741),(1409,954862087989035154),(1410,125909316288644),(1411,831925026319285443900576366608),(1412,1071983718397567139),(1415,3726688208735562776580),(1416,572024230804987935),(1417,572022030372134943),(1418,28713242729567838944813060),(1419,572024230804463647),(1420,1153061708850094302),(1421,468400752277348360),(1422,25692736069540179337207812),(1423,69823915659915026832359586),(1424,237712598388855278441920086020),(1425,12080128059),(1426,427890347474149401),(1427,35736879570961),(1428,2576168112700570597398611401211934),(1430,292185285143085369019565654038),(1431,105784551419032553904578590),(1432,382846103252623385),(1433,3247009808025278226461),(1434,162180246945796),(1435,531457195313979417),(1436,4095654622005155168305),(1437,237713202778018648455519633424),(1438,125906229436460),(1439,48384216547405),(1440,499956736397221924),(1441,4501537032622934736915),(1443,53836208575439373411277148594419032068),(1444,4501537032622934810643),(1445,436899747295649815),(1446,21103969179240051724169942854982139920),(1447,1947346557157528853724805984387081),(1448,4353900032386247475235),(1449,4686026990258857091100),(1450,3837251552646923583513),(1451,38387748636763118931451932),(1452,4848080273700389191806966281101452),(1453,32040076422540174180368412),(1454,9445795944457926213807),(1455,53330676506653),(1456,481942341511651369),(1457,396352504088174609),(1458,1098981675319500828),(1459,12148031645),(1460,48384216432659),(1461,100067638698036),(1462,9445746397716005068960),(1463,51682885672982),(1464,1837536273838547003),(1465,396339309143334929),(1466,9445746397716005101728),(1467,3837125451857222836232),(1468,127008962420909),(1469,974901),(1470,4501537039771236974642),(1471,3837377657284981891077),(1472,1785062510947989906970636508667913),(1473,47832715681817),(1474,38387896309802048309469220),(1475,12147957788),(1476,4095645585116200509448),(1477,436897544312922134),(1478,16443154532),(1479,17248010336),(1480,50583374045209),(1481,125906229436562),(1482,1044961019779457187),(1483,32644834507276465109377092),(1484,1044961020786155693),(1485,1076460377775333538),(1486,1153027619627049120),(1487,1115653860228999157785186401443844),(1488,255037713018363356992864854041),(1489,572024230268117079),(1490,69827176415287),(1491,216057726263300),(1492,26295833830209098598187012),(1493,119687567279481713177509904),(1494,3911101602428839280644),(1495,11074289810),(1496,8523427196332261351593),(1497,396339309344661509),(1498,604183656060523895077528502472),(1500,4990007617582793082266803685818393),(1501,4381515518200931344485162485579785),(1502,179777265418316),(1503,3246847655897093898265),(1505,12483289211),(1506,55528894382085),(1507,8707854107422362206348),(1508,257522661147534504764931063812),(1509,8560081976654180712580),(1510,53330676514847),(1511,10537345076),(1512,14295515293),(1513,9445602263832808652945),(1514,4685909894469522219088),(1515,35667370430758769427931209),(1517,3062407236756957167620),(1518,572010484828921881),(1519,33249297426088779860983830),(1520,51083240936389275965194265),(1521,4686026979260921790480),(1522,9003002018649968648388),(1523,4353854988144777797702),(1524,35737684910105),(1525,100066162573463),(1526,74356907868128918665347224),(1527,1026937276964839561),(1528,119990389133784568323022852),(1529,3984965149811873849380),(1530,2213848004916177666052),(1531,1031449121452834983),(1532,609136625549358428172275081269),(1533,396334361206792211),(1534,3800421132487614578713),(1535,5192901043400146058468975651070125),(1536,16624242828372074685399044),(1537,270245118056128547),(1538,9445804952208480247977),(1539,9408965512754617917662),(1540,1148555359906701527),(1541,88516591820822),(1542,4685936918816065511497),(1543,9224362949179656364115),(1544,106114550341789),(1545,1108014716520554662),(1546,1044941227764793508),(1547,129208120172745),(1548,14647169687227289714692),(1549,3837377668281373466660),(1550,4353900032388126613551),(1551,454910296508039221),(1552,7969817686545936883848),(1553,436895897126084637),(1554,436895897461628957),(1555,32946327961800136819097604),(1556,468429892288585764),(1557,106115154452649),(1558,792726454156722215),(1559,544517586435451098012144985773925164531730),(1560,454893802491322397),(1561,3984965149813753159748),(1562,55528894308371),(1563,8670816488142069334179),(1564,4501271293853956284442),(1565,125906699329699),(1566,1148552060566462679),(1567,215511124738119),(1568,16845996219),(1569,17114816716),(1570,125905424130194),(1571,105557210341405),(1572,972865490711134341),(1573,534850549461091679044652630148),(1574,127005875265686),(1575,1108014716453175462),(1576,396356901530705925),(1577,905319193955827870),(1578,8560194570494699405465),(1579,1144045712898310318),(1580,486445391383437348),(1581,117110136389764),(1582,8560320671284265549957),(1584,14646953510047129419780),(1585,98967589724219),(1587,8560081978854747472005),(1588,116561924391109),(1589,135252212498591),(1590,10268082204),(1591,32040260867454665727688722),(1592,31435650374687562141933576),(1593,8302030231502895423635),(1594,38387748668288316323061833),(1595,999917328065290387),(1596,36876296268389996135145517),(1597,9076870068535265927331),(1598,70125076996477583451422852),(1599,8560194579840548241553),(1600,1031441426146566313),(1601,3837377684774920298501),(1602,534854781218009700555769921681),(1603,3800421132487614603289),(1604,436896996301971481),(1605,55529364168745),(1606,1144036915731415198),(1608,12147957844),(1609,1126029664987136175),(1610,135805525647535),(1612,129208119943341),(1613,463901001746030614),(1614,1040434329870999715),(1615,4501537032623069241394),(1616,15906676954),(1617,1783486482649661516),(1618,10404346509172259651611),(1619,25993897577256564964868112),(1621,65965414036981566971374739240761049092),(1622,201763470950416),(1623,3579064689608527888401),(1624,55529364168749),(1626,59380406591561),(1627,486445941139087396),(1628,71335072952453208495915140),(1629,1031430429688012966),(1630,47832447229977),(1631,465518653890705165458709717090),(1632,100062336557097),(1633,572013781484757033),(1634,33551602663467881345884206),(1635,1067481769849749549),(1636,14610109570293113913372),(1637,1107986124788408467),(1638,100067035119783),(1639,130299040931876),(1640,117112149655684),(1641,1040456320640295058),(1642,35667112131297494145056841),(1643,3246955758782972633110),(1644,15089724916209562255388),(1645,30240126902301),(1646,8560226109437932273733),(1647,129205166456876),(1648,15906676780),(1650,8302034752697527656605),(1651,1031445275377049801),(1652,9076897086833958805714),(1653,1044950023857815697),(1654,105563585749045),(1655,105564659490869),(1656,1040457422299799725),(1657,140204578652364),(1658,454910297112125465),(1659,9408947490659057287334),(1660,819750800968704165),(1661,1053968221517553861),(1662,17114259514),(1663,125357748199465),(1664,1148555359436939479),(1665,77379812740001846319915153),(1666,9224480056518897189027),(1667,9224371956933029716122),(1668,9224480056518695903379),(1669,604185469892033728732838142116),(1670,102814605213724),(1671,105565599014965),(1672,837755296960454709),(1673,89070979195012),(1674,792726454290940037),(1675,14295515289),(1676,905319193217540233),(1678,1040432130579218568),(1679,7711207445555250233352),(1680,106114550341785),(1681,9445795942808658911377),(1682,7416433391378483093657),(1683,869295344739098761),(1684,1783461189653897245),(1685,8781713156152967176329),(1686,117108861247634),(1687,5354813653491273922465216791248900),(1688,40878142403238244656550305591467475097),(1689,14646953510047129550866),(1690,9076757451602385903766),(1691,117110136389778),(1692,14295670946),(1693,3173083200348500451344),(1694,292766414929240105),(1696,10872922265),(1697,102266661511229),(1698,7969961801734012739720),(1699,94569274810417),(1701,8560113505701406736547),(1702,905324141758152862),(1703,12482781237),(1705,100615448084504),(1706,1787966988774432805),(1707,436884901003075613),(1708,3837251556495415623705),(1709,68010194767487721274556556),(1711,12148031516),(1714,69826907979835),(1715,499958389490360356),(1717,8191345281054136311955),(1718,1067479570826682530),(1719,117656267792479),(1720,99516675203218),(1721,12148031641),(1723,842272647731716124),(1724,102816485318684),(1725,5571448183400665096262),(1726,572010484829167638),(1728,35737685041193),(1730,2150170653194045607514320832503824),(1731,396352503282868246),(1732,53332153114653),(1734,1769979528433811460),(1735,102814874542124),(1736,126455314186407),(1738,968374536876777616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481076,get4 s2481076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8c3928b891675 0xe44df81830776 0x94413f88690c42 0x200c4158b6316a6) (w 0x1b9c27a80710b26 0x946109894b1a86 0x1c6c24d8aa102a1 0x3c43d812d18e6)) (q (w 0x18bc53883ed07d2 0x5463f982ab0cd2 0x8240a8827f19d9 0x10cc128813f102a) (w 0xee41098d431296 0x13d4038871d093e 0x356a09fc35d0dce 0x18ec5ad4151859a))) (q (q (w 0x32dc39187250942 0x7a45418b5313fe 0x164c444882b0c3a 0x4fc37384f500e2) (w 0x2cfc1f08b208427 0xc94361830f094e 0x35ac21e425193fe 0x74c15789b30516)) (q (w 0x27c2b2851b04a2 0xaac17d8067001e 0x19c0078c730e4a 0x164c5a982ab05f6) (w 0x16ec5f887b680cf 0x2cfc5ad83e10a92 0x1c9460784a7094a 0x153c098871b0a32)))) (q (q (q (w 0x22245a980670f76 0x252c40a882b19da 0x13d403885930772 0x84c09f835d0dce) (w 0x35dc033c4331a86 0x94659289608427 0x27e2109c2131005 0x2a741da86d3092e)) (q (w 0x1b421e807700ea 0x9fe364833080db 0x1c8c3928b411b09 0x2d8c5b089c907be) (w 0x4fc444861d03ca 0x164c5a98213103a 0xed627a86e700e2 0xa3438e8a7f00d9))) (q (q (w 0xcdc0708b2880db 0xeee39182c10cee 0xeec0fbc1f71675 0xb3403d83a51076) (w 0x2c9428d827f06b6 0x1b421f80630e4a 0x2d4c1da881503f6 0xee40808d5f02ae)) (q (w 0x1b9c27a80710b26 0x31c1ae80670426 0x153c0a8406d80ce 0x546620843d06b6) (w 0x227c08582b9169d 0x5442ab815b02fa 0x2d4c1468725164a 0x1c42c9806d1abe))))) (q (q (q (q (w 0x19c1ae86e709ea 0x1c8c5a08b3a80db 0xf145a9818316ae 0xb7c0f282630066) (w 0x13d403885930c3a 0xd640e841518dce 0x9fe11a8b650d96 0xeec434865b1969)) (q (w 0x11fc04e8b3b009a 0x146c2c98b5300fa 0x218a146c6e709ea 0x1ec15c8b3b0326) (w 0x20ec5d28b25051a 0x51c0a58b5304fe 0x20544c1889d1abe 0x4b4444881d02a2))) (q (q (w 0x1c42c9806d0252 0x19c09f835d09ea 0x1b640182130dce 0x99c134863500a5) (w 0x272094c00b046a 0x357c0334151809a 0xa240ab82b48427 0x153c2ab87bb087a)) (q (w 0x54c156427f83fe 0x68444f88d10502 0x84c0ff827f028a 0x1c424f8101102a) (w 0x1b41b0806706ba 0xb040fb41538dce 0x2c94094883b146e 0x10f42a7815b00c2)))) (q (q (q (w 0x164c0808d5f186e 0x13d4392872300e2 0x26cc17d884d0e1a 0x1b9c0338153040a) (w 0x4a6036836106ba 0x227c6af823317c1 0x54c102812902fa 0x1b41b0806700e2)) (q (w 0x1cba094c6e709ea 0x22e441d81cd0d3a 0xd5403d831300fa 0xab41398281039e) (w 0x46c2b2814b056e 0x30dc21e812b0a9e 0x213438687251abe 0xbec1dc807100ce))) (q (q (w 0xd7437381531366 0x51c094806d06c2 0x1f2432f412b8252 0x18e42ed874d07be) (w 0x10f436083190e7e 0x27c14b8557029e 0x2b6c2314147825e 0xd5421e86c108ea)) (q (w 0x227c1598273050a 0x2b940a381450292 0x20543dd88d10c3a 0x844102812f024e) (w 0x4a408d812b03a6 0xd84444884d0e1a 0x13d4038849f0202 0x19c09f835d0dce)))))) (q (q (q (q (q (w 0x3612033c80300da 0x2d8c39187251ace 0x13d430e89c907be 0x1f1c2ec406d8dce) (w 0x1b435c87090e16 0x96c16e89c907be 0x62c085836f078a 0x19c444861d09ea)) (q (w 0x1c92036c815027e 0x46e373872304a2 0x1d041ec83e1007d 0x1c2438584a7167e) (w 0xf144ba811b0d76 0x13d40c5810b049e 0x19c1b7813f1112 0x2d4c5a6403f80da))) (q (q (w 0x9e44b740678dce 0x2c3c2ed406d8632 0x4a66aa8328824f 0x170c1e3808114c5) (w 0x1c9c00b812917ea 0xfc41583290646 0xb6c033412989ea 0x1c42c98d79103a)) (q (w 0x62c0c183bf010a 0xfc37384f50782 0xb6c5a9811a8257 0x60c095812905ba) (w 0xefc1e080850316 0x13d401f80710b26 0xaf4033411b8dce 0x164c426870d0e46)))) (q (q (q (w 0xefc042811b00e2 0x13d41e081830316 0x1eca01fc03f0dce 0x1b7c55240678aca) (w 0x46e4c1815080e3 0x4a644f85571171 0x220a095c541063d 0x51e401813f8aae)) (q (w 0x52e0ea82211509 0x222a0a7c4870949 0x5463388685152a 0x17620a9c5390289) (w 0x1e2440141cd83e2 0x38408241cf86c6 0x2cfc58341f79076 0x231444541ff8af2))) (q (q (w 0x84e0f78bf28423 0x8ce0828ac7194d 0x10f2128c02b19b9 0x153c094825b8d02) (w 0x2dd213fc89f1172 0x1a0421e82858aae 0x9fc39942898e66 0x220c4ae86fd0b02)) (q (w 0xf040cb83a910fa 0x1cd4441427f9006 0x9fc1e08197051b 0x239c683843c84ff) (w 0x1ccc3fa8681050a 0x1ea15ac6fd0b02 0xad416a81731152 0xf040be87351812))))) (q (q (q (q (w 0xee442288bb108e 0xae645d8882856b 0xa1213fc27f0569 0x16041e0817d0e6a) (w 0x22ec42287f5108e 0x9fe13f87171886 0x129215ac4970ab1 0xd3c0918ca50a3e)) (q (w 0x219c3a7876b16e2 0xefc06c82bb0326 0xcec19c8b370782 0x48e18986ed09ea) (w 0x5cc14282b50879 0xb5434083b1113e 0x5ce2c086fd0e66 0x9fe13f81231075))) (q (q (w 0xad65b685150b5d 0x2cea18fc6351141 0xaec0c18193032e 0x2dbc19b83c1077e) (w 0x9fc41d80e109ba 0x155c03181368307 0x8141984063886e 0x2d444e8330826f)) (q (w 0x297421e4193902a 0x18c0a2847f0a9e 0xebc1d38a4300c7 0x5f416b82df103a) (w 0x127c39a83c1077e 0x153c45c41938326 0x4040c9427f8512 0x60e0c188030572)))) (q (q (q (w 0x20ec1c081231099 0x18bc35241239006 0x153c67941938cce 0x1cd445c828504fe) (w 0x1bfc15c889f0b02 0x9fe1d6887d1486 0x9fc25d89f91abd 0x205437f81011006)) (q (w 0x20744da81830246 0x200c1c0838b109a 0x59c2bb41238306 0xd4017822a8307) (w 0x339412d8c08805f 0x2a0212dc5810e2e 0x22ac41d427f8e6a 0x33f2144c82b050b))) (q (q (w 0x20ac1448323061a 0x17e432081c286b3 0x48c1ac41c39412 0xd6637c89268247) (w 0x20ba1c0c2750585 0x1ee21c5c30b061a 0x35b21d8c70f0e22 0xed62f083f70016)) (q (w 0x1332017c02f0215 0x13d401743bb893a 0x125c52a402f8dda 0x9fc2828635122e) (w 0x361c06a802f10d2 0xbe2c084f50316 0x18542fc83351b0d 0xfde36086ed09ea))))))) (q (q (q (q (q (q (w 0x295421783b51879 0x141431a804d0d5e 0xbc1fb886904fe 0x19c41d5849f1306) (w 0x11fc680888b1812 0x48a017c71712ba 0xeec269412393aa 0xed6308886884ff)) (q (w 0x11f44db43bb9112 0x96c094895c87ef 0x3024344880302e6 0x27541dc87350b02) (w 0x22ec44181230d92 0x4a447285b0887f 0x3546c388030362 0x183c2fb83f909a6))) (q (q (w 0x1a2423f86e90b72 0x290c58c888b0ce2 0x1cd42c08d011812 0x1b1c15c845b89ea) (w 0x222421f86cd0d92 0x9fa21fc1230dbe 0x353a13fc6cd0d8e 0x182441d849d874e)) (q (w 0x340413f80d51056 0x10fc09186c90b02 0x8945d4443f8572 0x20aa28dcb1b04c2) (w 0x302c15a451f971a 0x2a442b28a970a72 0x1cd427a849f0202 0x21f441b883b01c2)))) (q (q (q (w 0x20ea2a4c43f0a67 0x152415c4557997a 0x152621f887c8573 0x146a2acc51f0245) (w 0x307440a83bd0206 0x2bec3988ba9063e 0xec444f87d1056a 0x290c03e89d51006)) (q (w 0x127c080884d10d2 0xe9c1d6843f1176 0xae439a84850b72 0xf8454b8539141e) (w 0x1bac27a860f1236 0x21a215ac5490ab2 0x2f9c50783f9143a 0x1ccc2b286eb0d96))) (q (q (w 0x1b1c36487350d0a 0x13d409182b51116 0x22ec44185590a92 0x16bc23d85148247) (w 0x127415c42b58b62 0x2bac23741238246 0xc7e29785908573 0x22321d8c5310b21)) (q (w 0x48e091843f807e 0x31cc43d83a915e1 0x4a412d451b825a 0x4a64ae83a90b02) (w 0x96e25582510215 0x20ea056c0ad0db5 0x120c36d45498f66 0x257444f82b48ab3))))) (q (q (q (q (w 0x4a215ac6fd0752 0x2b41ad41298e6a 0x4a419881c70392 0x127c06380b5001e) (w 0xad2056c12306ba 0x71c1ad872d029a 0xcc45488d5f0aca 0x1bf437f887d1076)) (q (w 0x127c08080ad0dca 0x2b609c812306ba 0x5440e82db1409 0xf144e6810b094e) (w 0x4a6441819709ea 0xcc409481c90ab1 0xe9c4ae883b00fa 0x4e41ae8d5f037e))) (q (q (w 0x3844e641298246 0x1bf437f887d1076 0x2b443688830252 0x340413f40ad9056) (w 0xeac07d85330b02 0x21f2094c0ad0202 0x5362b285810f66 0x4b41ad8a33180d)) (q (w 0x20ec0a68129001a 0x48c05686c706ba 0x31ea094c86d074e 0x222c434862d0d0a) (w 0xa7c151897b11f6 0x1b1c5b3881d1112 0x65c1e280ad0dbe 0x351c09481231106)))) (q (q (q (w 0x4a44418197078a 0x342056c82b10da 0x160467282f90a36 0x32f4498887d043a) (w 0x20ec4ae831d0202 0xee4677835d093e 0x3461d38123015a 0x24cc10e81d317c1)) (q (w 0x65c1d3883b1262 0x2b427a80d11106 0x4a65938a5e81a3 0x4a4096c1e71265) (w 0x205441d830b16f6 0x2b61d380ad01a2 0x5ca068c3a71075 0xc4c4fb887d0e6a))) (q (q (w 0x2b41dc884d1076 0x65c4ba810a829b 0xa5c12782e682e7 0xc4c19c82bb166e) (w 0x4a20e4c6ed109a 0x5cc0e488151766 0x5344418197078a 0x213441d86ed0626)) (q (w 0x48c056836109ea 0x357c22d89f88253 0x40409b86cd0a3e 0xee4687813906ba) (w 0x350c09486ff06c2 0x18a09bc123015a 0x290c03a81b10602 0x40409b88150e6a)))))) (q (q (q (q (q (w 0x4a41b0835d093e 0x18e05681231a86 0x1bfc6af8a11126d 0x1f043d381fe826f) (w 0x8cc3af87590912 0x53627a8b0109f2 0x1ea43a3827d127d 0x15042cd846f0f56)) (q (w 0x53406b8b4b164a 0x2ecc593803f1a76 0x41427c83c505ba 0x2d1a01fc4f5032e) (w 0x1d643a7878f16e2 0x246406f8ba9167e 0x41401f84850dd6 0xb745d98b2709f2))) (q (q (w 0x20540cb84f5078a 0x18c4418197026e 0x4a4199813909ea 0x2b442681231a86) (w 0x340413f802e807f 0x354070887d0b02 0x361c01f87351006 0xfc41d880309ea)) (q (w 0x220c2a187ac805f 0x62c27a824f005e 0x220a017c03f1006 0x2b8c0a8887d1812) (w 0x361c5ed8aaf01c2 0x222430e8ae516e6 0x1bb401788150e3e 0x207441584f51076)))) (q (q (q (w 0xee4676880306de 0xbe1d3803f0246 0xbc42683631005 0x48a017c123007e) (w 0x350c1b0884d039e 0x48c01786c90e2e 0xdbc1b587f2805f 0xfc3f88816807f)) (q (w 0xbe017843e807f 0x3162031c1f31831 0x7f413440ad83de 0x48e67d8a4c81af) (w 0x18d410483eb14e1 0x4de070887c8253 0x21ca0a6c6670d5d 0x32b433e4151805e))) (q (q (w 0x65e22385d682e7 0x1bac1fd86150bf5 0x6dc69081108363 0x83431882708393) (w 0x7fe5c9898c839f 0x2722119c1e506e9 0x9f61ec84eb0c36 0x203213fc6310bb9)) (q (w 0x39456a42b5846a 0x19ba16ec4c30982 0x33da17cc4370876 0xafc39143018df6) (w 0xd9419042bf869a 0x1ab21b0c30d03de 0x1c6451443a988fa 0x10fe30c8d588757))))) (q (q (q (q (w 0xcf61898b370679 0x116e0e981ef1269 0x32c2275c70d0e45 0x2a40b544f986d6) (w 0x6d41e8410d821a 0x146e6248c4a82d7 0x25bc08e811f1561 0x24b208ec70d069e)) (q (w 0x133a299c3d1036a 0x1b12267c49901de 0x15665bd830d0e1a 0x4422b8c633114d) (w 0x125c26489870b0e 0x3d469a411196f6 0x17144dc45758e0a 0x13c316826c8aef))) (q (q (w 0x18a433f86a684db 0x167404482628bbb 0x1ff2044c1950066 0x178626184c101b6) (w 0x2aaa320c6650861 0x3b456f46659552 0x30ac1e8466f801a 0x1a162a189f28cef)) (q (w 0x1d643a08a3d0af1 0x11041f2878f0f46 0x104404180dd002a 0x2c0450385990d0a) (w 0x1bb408581051212 0x2a9a00ac54309ea 0x5fc08240838576 0x47c053417f81ba)))) (q (q (q (w 0x1046185898487cb 0x32aa34ec4851131 0x8d406b46b996f6 0x1b560218c5c81af) (w 0x18d43568c5707ed 0x24b21fbc47d00ee 0x1c5e1e887118612 0x1c7e1e882fd1259)) (q (w 0x1e7a396c5091481 0x5c194472f80c6 0x3482393c7270e6b 0x8542f6474f8732) (w 0x34a469983288ed7 0x17a3bbc36b13ce 0x614082405f805e 0x5c2eb478981ba))) (q (q (w 0x20c12f478f92f6 0x20e01c8375132e 0x97a3d1c039150d 0x1aba040c25d0102) (w 0x1a923d5c3050c62 0x188c44547b38cc2 0x1ee6424888a8c47 0x1a32203c5f1080d)) (q (w 0x17c4204468d8be2 0x17162e2888a8813 0x17422e5c5cb1115 0x180444545d18be2) (w 0x181e303888a8c03 0x222a301c6031115 0x182c44546058c0a 0x9362f8824c8c17)))))))) (q (q (q (q (q (q (q (w 0x92a124c5f10491 0x17c4466424b8be2 0x18a6314888a8f83 0x18da312c6251115) (w 0x18b444546378be2 0x189e313888a8c5b 0x222a315c62b1115 0x1bec44547018e02)) (q (w 0x17fe2ff888a8df7 0x222a11ec23d1115 0x19fc44545cd8b9a 0x1a2e345888a8cff) (w 0x222a2fec5fd1115 0x100c44546878d0e 0x90e121888a8807 0x222a11dc23b1115))) (q (q (w 0x9044454245848a 0x1f2649e888a8483 0x222a3e9c9a11115 0x17a444547d5931a) (w 0x1fbe2f888128bd3 0x222a3f8ca2d1115 0x2bfc445477f8efe 0x204e57c888a8ffb)) (q (w 0x222a40bcb091115 0x2bd4445482f91aa 0x211e51c888a9083 0x222a424c9dd1115) (w 0x305c44548559826 0x218e58f888a90c3 0x222a433ca931115 0x2ec4445486d97f2)))) (q (q (q (w 0x22665bc888a90f7 0x222a44dcc4f1115 0x3274445489f9492 0x8c6118888a9143) (w 0x222a453cc991115 0x33c444548a99322 0x23164cf888a9173 0x222a466c5f11b21)) (q (w 0x21e444541a98352 0x23564a1888a90f3 0x222a472cd1d1115 0x23cc44548e7980a) (w 0x1c0e381888a91e7 0x222a487cc4d1115 0xbc444544df89be 0x245e669888a85e3))) (q (q (w 0x222a197c32f1115 0x262444543b38766 0x1e2e3c5888a926b 0x222a49eca6b1115) (w 0x7fc44543018602 0x9b6136888a83ff 0x222a2bbc5771115 0x17c433745dd8bba)) (q (w 0xfde2f883f68cdf 0x18ac2f9823d0c0d 0x3d4283858c8be3 0x6722c6c70513a2) (w 0x1404264419d8c2e 0x15ac58b85989117 0xc341b28322927f 0xe433281069287))))) (q (q (q (q (w 0xdc4579466596e6 0x255e1fe8b50928b 0x47247dc1e511f5 0xb1c123411d86d2) (w 0x124438086da92bb 0xa1c155813492c3 0xc0c51f4135801a 0x25c606d810692d3)) (q (w 0xc9a4bac0e112d5 0x1d3c1bb432786ce 0xd1c0158ae692ef 0x261611e85f30f72) (w 0xc9a4c3c4050c0d 0x36459a4327861a 0x262651b896b045e 0x42c08381891409))) (q (q (w 0x263669081188313 0x1f2208ec06d0239 0x18ac30249918a02 0x19c410e85f5133f) (w 0x249c4ad833707f2 0x1cca493c0e10dda 0x100c267495b8532 0xf1459983be9343)) (q (w 0x7fe05c81fe9367 0x242a4dac0f10a35 0x1df63be81fd041e 0x26e611e8a2b11b9) (w 0x2542163c2c719f1 0x9b23bac775036a 0x19c4305426d846e 0x8dc3158c1492a3)))) (q (q (q (w 0x18bc49d49cd83f6 0x27ce4d782b093bb 0x1ee2504c63518a9 0x103c5694a0b9a4e) (w 0x170c1744997932e 0x1972174c0850f02 0x251c4bc45c38e5e 0x1af418780131622)) (q (w 0xc8c08583291156 0x13ec5bd8b8b031a 0x139466a401393ce 0x1cbe27e88ee8cbb) (w 0x1cba3c0c3051441 0x100c303472f8c42 0x142c44148ef8e02 0x6ce0d988828a17))) (q (q (w 0x220a39cc7391105 0x1694441450d8a1a 0x1cee39d88828b4b 0x220a0d6c1ad1105) (w 0x154c44145558aaa 0x11d623a88828aa7 0x220a2c0c5811105 0x15fc441457d8afa)) (q (w 0x16162c288828aff 0x220a2c1c5831105 0x11e4441459f8b3e 0x11ee23d888288f3) (w 0x220a23fc47f1105 0x16a444145a38b46 0x16862d088828b53 0x220a2d3c5a71105)))))) (q (q (q (q (q (w 0x141444145118a22 0x141e28388828a0b 0x220a27fc4ff1105 0x153444141b98372) (w 0x153e2a788828a9b 0x220a2bdc57b1105 0x69444141a7834e 0x6860d08882834b)) (q (w 0x220a0ddc1bb1105 0x16d444141b7836e 0x16ae2d588828b6b 0x220a2d7c5af1105) (w 0x16b444145b18b62 0x16ce2d988828b5b 0x162a2aec5930ab9 0x164c2c7458b8b26))) (q (q (w 0x12062c984808b1f 0x157a2adc5930ab5 0x164c28b455f8b26 0x144e2c985128a2f) (w 0x13422c9c5930e79 0x1dc0e444d18c62 0x1cf61b58a688393 0x35920c9c4730325)) (q (w 0x1bcc27544738de6 0x220e0da896889d7 0x1e024b4c5091341 0x1d408d47818c6a) (w 0x268637a8cd48237 0x48a0b2c6f302c9 0x18643d14123886e 0x1e8e37a865c8c33)))) (q (q (q (w 0xb7215fc70d057d 0x1bbc63a42dd8df2 0x271637989c49423 0x52115c6f70455) (w 0xda408e4015831a 0x70e00281c28def 0x286e28881b90b69 0x1ec4bf86870d59)) (q (w 0x16d40b781bb143b 0x113c21e4a218b56 0x1aba514c42d0856 0x2642d54a2b88f2) (w 0x100c4454a2d8b5e 0x18942e289649467 0x11d42a985aa9473 0x21841f38424947b))) (q (q (w 0x11e4285857b0806 0x346423d842c9483 0x2926284858300f6 0x278411e83c904d1) (w 0x1092526c627041a 0x99a52ec4030a0a 0x31ac46e8925009a 0x16ca533c1fb046a)) (q (w 0x2e52535c47b0376 0x3544b54a718c62 0x14be2978ce894ff 0x35404289fb068d) (w 0xd1e01981070216 0x27ee1e8839b05d9 0x109a2d6c57f0b59 0xcd40d8442788f6))))) (q (q (q (q (w 0xcd42fd41b18d82 0x6ec46e43358d82 0x8f44ec840488f7 0x3410c4a8185e2) (w 0x11d42da4a878012 0x7160e282489513 0x25ac56e821f151d 0x153421e4249946e)) (q (w 0x16041468b18951f 0x1b96372883d106e 0xf8e1f187910f3d 0x1e4638084911465) (w 0x1eca41bc6fb12b5 0x17cc36d47b38cfe 0x222c3148a40907b 0x222e24887010806))) (q (q (w 0x256e249854d0fb5 0x28ce36e88531a15 0x1cec0dd81a71439 0x10b45258bee943b) (w 0x100c50e8a5d0b6a 0x290623c86290a0a 0x346452781a50b59 0x10b41f48241087a)) (q (w 0x100c52e87d310c6 0x144423c88610e02 0x1a0c35345ad8c52 0x12c46e468380f6) (w 0x3d40dc81190097 0x26d603a89b494bb 0x256c2b189810879 0x2a462e286dd07d6)))) (q (q (q (w 0x100c26582451491 0x16b428880f50fa6 0x2a1c0e380288b5b 0x198438c8655114e) (w 0x171433f88531302 0x19ee3e7867a838f 0xdec38f81bb1259 0x1c7e4c186ac8e33)) (q (w 0x28aa453c04d04d5 0x11fc46e4a2b8c6a 0x2a1e03b84809493 0x2aa40f182d9173d) (w 0x89c01c8619087e 0x2a5623f85b29527 0x269254dc4790859 0x83436f86271202))) (q (q (w 0x1e842a549018b8a 0x69c0dd807a8f43 0x2a7646886aa934b 0xf42550c5050b55) (w 0x100c5274115822a 0x2d641594a4f8e02 0xabc046816c954f 0xbec4db416d856e)) (q (w 0x2aa62028600936f 0x48608f81211149 0x2aae46e81bb0ced 0x3541958c2d0681) (w 0xd061e583c90232 0x3032558c0e30989 0xdbc4ea4ab989ca 0x160427b88f4957f))))))) (q (q (q (q (q (q (w 0x1f411548f58aca 0x2b6e5dd826295ab 0x16ca183c30707ed 0x167256fc1a70b06) (w 0x273c44d4ae795da 0x2bae2be8836939f 0x1a92578c237001d 0x35ca227c5e5089e)) (q (w 0x18545eb4af59876 0x2bee0ee88a495f3 0x2bfe315823d10a9 0x2bee32d865915f5) (w 0x1cb407a81c91251 0xb044b98172960f 0x21ac2fb872902ce 0x16e41ec84d91476))) (q (q (w 0x1cec5ce44d987f6 0x2c2e10688529613 0x16d2586c6331275 0x2b0a588c1ad0a22) (w 0x12a41ab4ac383d6 0x87c3a144a987c2 0x2e9c6c6833901b2 0x28143ca8956962f)) (q (w 0x255e07080dd0e92 0x241a58cc47507e5 0x1cec55549078e76 0x1b8455e8d389557) (w 0x2c7e66284189637 0x13041ff87950cf5 0x251c35886bb0e12 0x165a33dc56909c2)))) (q (q (q (w 0x1fc58f4087810e 0xfe4302860d0cf6 0x11ac2cb821d0ce2 0xb0435d84c10bea) (w 0x2254072896d0672 0x251c38586b10e12 0x1fe2b486ed09c2 0xc401d8003045d)) (q (w 0x1d443bd84470832 0x1d6403982dd17c6 0x11ac306859700fe 0xb041fc85f50c0a) (w 0x19c419c84c1043a 0x38c35d870b0e12 0x251c358896d01ca 0x15a427086ed112a))) (q (q (w 0x66c4a5400397ba 0x1fe04385988063 0x21ca043c50f0fb5 0x20ac0cdc8030196) (w 0x123407184c2845f 0xb7623c86a481c7 0x101408986c70c01 0x19a4352847908ea)) (q (w 0x16c2223c5c50c46 0x33643d2446b943a 0x17d610e8a368983 0x16c4334c17b0b21) (w 0x16d233dc43708ea 0x2c7e285875988f2 0x16c42d784790a29 0x153c33f843c964b))))) (q (q (q (q (w 0x8dc477413f827e 0xb6c3a44b278b9a 0x1d1c1df8b2985c6 0x25f45e68b2b83b6) (w 0x69403d4b3386d6 0x11142094b35836e 0x349c1334b3b8892 0x282e6158a0a968b)) (q (w 0x28225a3cd2d10e5 0x17442974b4d860a 0x2ac63b858d0876 0x101c28986e3001e) (w 0x1636058800e8157 0x28fc010890b0156 0x8d41a286310d46 0xe6c024826704e2))) (q (q (w 0x1d3c182877511ba 0x2ae5a683cd1416 0x1cea2e8cd170a25 0x12461640ab8156) (w 0x1dd61e78b448dc7 0x9c401086a30081 0x43c492807b001e 0x348411a80ed01e2)) (q (w 0x462020c7750472 0x8e469080411a4e 0x2cb2020c0ab0eea 0x174408c40ab8dd2) (w 0x8d446e83430092 0x12ec3a78305168a 0x19dc1e48b4481e3 0xd0c087c0410e9e)))) (q (q (q (w 0x23741e483f68687 0x1d3c33b839d01e2 0x462078ca0b0082 0x19ea1fbc04f0a22) (w 0x22222e8c06f08be 0x19dc1e482710c62 0x10669380410e9e 0x874020886b10d1)) (q (w 0x43c1a180f107ee 0x21ca020c74f1416 0x1292078c6b5141a 0x1ffc33dc5430d6a) (w 0x144c078886f1a82 0x3c620384d51a2e 0x104351c50710f9 0x1d3c1a18d270232))) (q (q (w 0x350433d87f88083 0x345c078851310be 0x101c1a284d50082 0xc1450482710c62) (w 0x8d41a18d270232 0x2234505874f021e 0x5542e84041873a 0x1cec5248a3f0552)) (q (w 0xe6469080251556 0x3c646e83030082 0x102087c3991319 0x2ae45054155804a) (w 0xd0e53d85b48553 0x7e439d88dd08fe 0x3c0dc804104ca 0x2cc154850d017e)))))) (q (q (q (q (q (w 0x101c47c886910fa 0x223205fc1551416 0x21cc05f8155873a 0x30ac4a740bf8c6a) (w 0x104012890a84cb 0x2fe05f887304ca 0x200a132cd8910f9 0xc9c42642a99a82)) (q (w 0x163441543459006 0x17460208025046a 0xe4402081d30689 0x10401285d11a26) (w 0x144c0784345846a 0x2fc24f8781073a 0x11fc2da40f1868a 0x22222e8c8dd0a27))) (q (q (w 0x2fc0fe81d30a5a 0x9bc31a80411416 0x2ebc1a2839b124a 0x104078810f01da) (w 0x276449b8bae817f 0xd1405f80f50e0a 0xa4a020cd270082 0x31ac36383a510a6)) (q (w 0x35c162898305f6 0x2fe11a81fd0f36 0x223206bc04318cd 0xc3c0fa40f19486) (w 0x269c1918727183e 0x135443a880506da 0x72408c80b3015e 0x27c1278297093a)))) (q (q (q (w 0x1dda076c04901da 0x1fd41e083bf05b6 0xc8c187830d1032 0xe9c057831d12a6) (w 0x21a437480ed111a 0x332c00740ed81e2 0x116403289f281e3 0x11fc04e40658872)) (q (w 0x72622e843c821f 0x7d64018705109d 0xfc41689490079 0x15d40fa813906da) (w 0xe8c1d2807b0092 0x344201fc101074e 0x24dc01f88211a82 0x223201fc70501ea))) (q (q (w 0x31401e81f599fa 0xd74080803f13c2 0x357c6a0835e807f 0x3d449b803f06c6) (w 0x10442e403f8e0a 0x46201fc03f058b 0x29d21a2c049036e 0xfdc1afc17b080e)) (q (w 0x8f41a2892900f6 0x3d428389a30472 0x1ea1a2c87d0e0a 0x268c11c823d06be) (w 0x3d408c804f0092 0xfc1e0423990fa 0x21f411c817d058a 0x285c1d387f48473))))) (q (q (q (q (w 0x1fec3f9805f111a 0xb1401f83c10322 0xd7e06080bb068a 0x1c1407a8937001e) (w 0x21f411c85030932 0x134c47a888c8747 0x17c07a87050746 0x21f401f82390a06)) (q (w 0x21a41a28543058a 0xd1643e82390a12 0x21f411c850306bd 0x3d43828937001e) (w 0xd143f9435f90fa 0xb1438e80ed10e6 0x2bc11c85030a12 0x21f44ec80b1047a))) (q (q (w 0x17c416434586be 0x25b419143a5904a 0xfc1a283a501da 0x134c2b28509058a) (w 0x8f407a87050746 0x140c1af89d90162 0x6a201fc87d0472 0x8e4284803f080e)) (q (w 0xd4201fc87d01ea 0x2a6a076c34b0d7a 0x16d211cc04f0a22 0x12404e834302ae) (w 0x17c4394157836e 0xd0e1958af4858b 0x109c08c83f91af5 0xd1603d8d19036e)))) (q (q (q (w 0xd2e30686170601 0x28221a8c4050c15 0x18d411c435f85f6 0x5c60b885368473) (w 0xe8e2e786530db5 0xc1a08dc47d0235 0x1022183c8dd079a 0x9c21d2c42f0a02)) (q (w 0xc4c08e43f78c66 0x210202cc05b00b2 0x16e24284d70ad2 0x34e208ec5530879) (w 0x2c32213c6e11246 0x18b4593449d8b92 0x173431488ee89af 0x27e469c452d8486))) (q (q (w 0x124436980c50aeb 0xc4439a8c268b9f 0xc8460d8bf3061e 0x18b667085ee8623) (w 0x279c0ba830f1805 0x17ec160822c8ca7 0xaf41df46b58bee 0x1cd627f8be48e4f)) (q (w 0x1062393c7270cf9 0x28aa3a7c449088a 0x23241a247758e76 0xd16242851100ee) (w 0x2d0a3bbc62116a9 0x14442d94781862e 0x1b7c19847f388f2 0x19e0338b248feb))))))))) (q (q (q (q (q (q (q (q (w 0x1fe62e286230bd5 0x1fee496807d14bd 0xfda01ec02f0079 0x15ac0b443f7809e) (w 0x2df23ffc0dd02ca 0x142c4ad463f8c7e 0xfac31288d4900b 0xff458b87929033)) (q (w 0x2ecc416c6ed15a6 0x1ffa420c18d09f6 0x5740924185830a 0x29c3b8834917f6) (w 0x1d5a0aec8a50f4a 0xc2c00a8a03178a 0x1e2a1a4c18d0a86 0x1c1468247578e1a))) (q (q (w 0x207c00188268ee3 0x14840f687448f17 0x1c9458983210142 0x2dec4b5834f00da) (w 0x28638683650616 0x1272290c0030fcd 0x205c1a847e783fa 0xd462e682430be6)) (q (w 0x2c6204dc09b0901 0x14ec25147ff88f2 0xa8415383be8947 0x16e430d85db0bae) (w 0x13140b3865c854f 0x1dec24680730a77 0x17dc16086b502ea 0x25ea0bac6e907f6)))) (q (q (q (w 0x1d6a151c2a3053e 0x8ba40bc1870332 0x2adc15383d909f2 0x196432d87b0854f) (w 0x217e27f88e0909f 0x19f42b7870b0e49 0x25ec53e8659109e 0x16e4374861b0bee)) (q (w 0x1ebc3d482db07f6 0xa9c1eb84710f4e 0x2eac24589a08f4f 0xf5c3a98755109e) (w 0x37c47e47538cb2 0xfec4d084c70916 0x1f342b7884e8f5f 0x1ebc536872702e6))) (q (q (w 0x105c32c87530076 0x186c2fb897b0546 0xfec27285b90dd2 0xf741eb82db05be) (w 0x1312151c90d0f4e 0x1d543a3803b01b6 0xec5d587a28077 0xfec27286e9175a)) (q (w 0x3943a4403b87ae 0x1974263848d0e8e 0x15be1fd84e50dd2 0x12f636184bd0675) (w 0x12f431f81b10989 0x1ba42fb803b0ade 0x1394435817507f6 0x1ea201dc61b0b72))))) (q (q (q (q (w 0x15bc23881671b1a 0x5d401d841714fa 0x21ac1fd84e507ae 0x175c2dc861b0dd2) (w 0xa8c0f881dd0542 0x16e430d82df05b6 0x14ec53e403b854e 0x104c4fe865b175a)) (q (w 0x1ba430d85f70bae 0xa9c1fd84e50b72 0x16e42fb82c103ba 0x21ac1fd861b0dd2) (w 0xfec272861b0e52 0x7c44864175921a 0xdec426417582ea 0xa86562884c8363))) (q (q (w 0x2072151c37b1039 0x300419b42a785fe 0x2a0411e88a885ff 0x105e3b5881c86f7) (w 0x1ed2238c1d30c59 0x1da42e082210f2e 0x25ba075c0eb12f2 0x2cd42d944bd8626)) (q (w 0x5840af88948a77 0x51e0a3843c82bf 0x2540b0c94f0499 0x114c2408ceb00ee) (w 0x82440e456f8d5a 0x17de2e6800e8b83 0x1faa31fc8c71039 0x80440e465d805e)))) (q (q (q (w 0x1c9e24987da8403 0x25fa394c50b1521 0x287435785b10afe 0x11e450d47538e76) (w 0x38426e81068eab 0x1714477887c89bb 0x188410e860d10d2 0xc24354476b844e)) (q (w 0x18743b588888f2f 0x200c4998bce8ed7 0x217424284db1366 0xc39d872910e6) (w 0x96412a87ed111a 0x87430683010ed6 0x2c4212ac2270b8a 0x33bc6768447027e))) (q (q (w 0x21cc23c885d00be 0x1d5429c89e2827f 0x4fe43984bb027e 0x1d5412cc5270b65) (w 0x111e23c8511143a 0xdbc401854f1621 0x10f4223885d00be 0x147c4638563103a)) (q (w 0x1ecc26d813f1056 0xc394847910e6 0x9542e287ed111a 0x1834180876b0c3a) (w 0x4fe11385c5043a 0x21cc08084bb00cd 0x51e2a7814680cf 0x12fc03342559006)))))) (q (q (q (q (q (w 0x21cc017885d143a 0x2234001872908f2 0x87430683010ed6 0x19e09f82270b8a) (w 0x21cc3d3c02f10b9 0x2234001873b0e52 0x874180813f00ce 0x89c2e2876b0c1a)) (q (w 0x2222033c62110d2 0x19e033813f8c3a 0x2d2c0b2892b02d1 0x82462a41658ad6) (w 0x18c417541698c66 0x19d413b86428413 0xbae23c853a84ef 0x1272180c6e913d5))) (q (q (w 0x12546688405188a 0x18944d544958922 0x13c43f2449d842e 0x189637089608a77) (w 0xa361468581106d 0x113a23bc4771039 0x190e311844f8cce 0x26e233ac4f11431)) (q (w 0x18a450e4307860e 0xc4c362472988f2 0x1c8c10e89508ed7 0x19c443847af946e) (w 0x1c043038867043a 0x185c44b47b58806 0x1ce03987828f9b 0x21ca3c1caf51055)))) (q (q (q (w 0x1f6e43e886919ce 0x2232320c6411039 0x18bc35746fd8dfa 0x2c2440e47eb88f2) (w 0x462438c1b9106f 0xb840b940a98152 0x5ce1b388aa8233 0x1d7c3df857900fd)) (q (w 0x129444887690ece 0x15e62768a971602 0x20723afc3131195 0xb0449842ad855a) (w 0x2cfc00b815c8ed3 0x5e35d8709094e 0xd220aec5070b5d 0x2b5449643498006))) (q (q (w 0xd641fc83b290eb 0x224655986648767 0x1e4c26e802d0e85 0x28ec18a831707fe) (w 0x81a18ac0e113ee 0x3841fe44dd9526 0x1e4c35983370bf6 0x2a8c0f181d50e86)) (q (w 0x255c10341d5844e 0x97c0408b41005a 0x185c3e684dd03aa 0xe020eac6ed044e) (w 0x78e5a082d9044a 0x2072103c03316ed 0xe0c40e4381870a 0xbf617e881c8707))))) (q (q (q (q (w 0x2072102c2051039 0x85440e42fb85f6 0x7e60fc881c842b 0x20721c2c66b1039) (w 0xa5c1c746638cc6 0xe3614b838c871f 0x207215bc2b71039 0x1a440e42af855e)) (q (w 0xace159881c80d3 0x2072158c2b11039 0xa5c149466b917a 0xa3e14b828e8527) (w 0x862148c2970521 0xbdc40e4219852e 0xa1e143881c85ef 0x1ba145c28b1039))) (q (q (w 0xbbc40e406f852e 0xa06140881c85df 0x2072030c0611039 0x244440e48979226) (w 0x22f64a0881c9153 0x2072463c9491039 0x28c440e48c991a2 0xbb6176881c91a3)) (q (w 0x207247ac9ef1039 0x2e7440e49119732 0x24de5ff881c9227 0x2072099c2970265) (w 0x280440e4941997e 0x1eee3dd881c9293 0x2072155c2ab1039 0x1db440e42118422)))) (q (q (q (w 0x19b6336881c8edb 0x20724a8c29719dd 0x203440e49539a4a 0x252e14b894a901b) (w 0x207231ec63d1039 0x4a440e418f831e 0x1346268881c8253 0x2072141c2831039)) (q (w 0xad440e427f84fe 0xbe614b82f8856b 0x207243dc87b1039 0x22e440e48e791ce) (w 0x226644c881c9173 0x2072450c8a11039 0x17a440e4957957a 0x256e4fd881c8bd3))) (q (q (w 0x207209ac1351039 0x5b440e496d94e2 0x1f2e3e5881c82db 0x20724c6caa71039) (w 0x2c6c40e49a1936e 0x1c6638c881c934f 0xc24d5ca9d1039 0xa5c6314031852e)) (q (w 0x196032881c9367 0x20721afc35f1039 0xa5c0ab41b18362 0x35e06b881c82af) (w 0x20720b4c1691039 0x197442c42098412 0x138e0c684e2852f 0x21ba32ec3e11391))))))) (q (q (q (q (q (q (w 0x20a41984297852e 0x20d401787e0903b 0x2d2c07548299062 0x20d631888529063) (w 0xac242cc8d31029 0xac20e2c8cd038a 0x9ba437c00b052a 0x5443f6416182c2)) (q (w 0x2402a80a882a3 0x9be388853280ab 0x9ba072c0e50675 0x9448e426f86f2) (w 0x14ce670862d0bca 0x1c4649681bb0e2d 0xf4238bc4b50bd5 0xc2c41d48cd82da))) (q (q (w 0x238420387f0936f 0xfd42d786c7134a 0x1cec27f854d0af6 0x53623a814c87eb) (w 0x2386343823b11e5 0x2b0a06dc0db0209 0x20b630e882d044e 0x2612479c67f120d)) (q (w 0xf4c68f49eb860a 0x27be27f87350b6a 0x1aa2320c2010c81 0xaec03949f3950e) (w 0x27e6236877706ea 0x1f1a4fdc1d71409 0x27242248a850386 0xc6411081d9090e)))) (q (q (q (w 0x16e41ab87d111d2 0x19e411282c28387 0x25fa13ac2d904ea 0x1cec3aa42c395be) (w 0xd161a2807a86af 0xc3e0eb830f0641 0x26aa3e8c2fb1455 0xbdc0b44a0188ea)) (q (w 0x282e248899082d3 0x212250dc8a11a71 0xbf41574a3199c2 0xbf61518287125a) (w 0xc9a388c73b0e21 0x2132193c84d03d2 0x290e3f6887d1706 0x1d620d9c1b31005))) (q (q (w 0x34e2524c50b0e52 0x15544014a6d92ae 0x13c610834494e3 0x262c24a4a7b8a22) (w 0xbc431385c510f2 0x21e60fe8938892b 0x237a46cc8d9020d 0x16ca49cc80319a2)) (q (w 0x321253ec5b5191a 0x200a542c0490152 0x12c58341ad835a 0x2a46020883a950f) (w 0x1c0420181111451 0x1424027863510c2 0x28a6001880e8223 0x29f2549caeb1119))))) (q (q (q (q (w 0x200a34bc2990d2e 0x2a1a53ec0bd1396 0x2cb2543c39d0e0a 0x32c4014a9b87f6) (w 0x2a76001887c8197 0x20ea553cb7b16d5 0x217255ec1ef148a 0x4e40a34ac38e76)) (q (w 0x2b5654e883a828f 0x223452280d1153d 0x286254fc49f00be 0xe45114a1986e2) (w 0x16ec32c85d89447 0x2c1e0dc83d095d7 0x2c264d285a916b9 0x1aac35786370cfd))) (q (q (w 0x2b62588c5a30a22 0x7c457d4b1983ca 0x2c6e380840495f7 0x2292592c4f11385) (w 0x1d1a13cc27904f6 0xc6618d83190032 0x572550c57b1541 0x15243f6415d8af6)) (q (w 0x2172593c87310fa 0xfb420b4b2d82a2 0x1b742a9898e882f 0x1b6438687ae931f) (w 0x26bc15647af8da6 0x1c425a1c89705ee 0xdbc6364b4586f2 0xbc02f88990fda)))) (q (q (q (w 0x185c18e81ff10e6 0x24bc4154b4b8fee 0x4fc44680671696 0xdbc401492f9076) (w 0x2d2e44c80bd817a 0x254a5a6c4331005 0x1fb45a58b4d1296 0x350c434805f005e)) (q (w 0xbc02f87ed1696 0x254e30b862110e6 0x25f45a5ca2f1099 0x32840e9882b0926) (w 0x17142f988190faa 0x185c31088690dba 0x2066446892f12a6 0x1fda5a6c2031a71))) (q (q (w 0x254c30b881903fe 0x2f1a40cc88d125e 0x2064444406980d2 0x1b2c3da48198c3a) (w 0x158c223843c8f6b 0x11e43d985c50dbe 0x293c68144478e76 0x16b421685b500a2)) (q (w 0x1ca439d84030a0a 0x20f42a445ad88f2 0x15942bf831f0762 0x4fc36f86170b8a) (w 0xc5441d431f90fa 0x16c4294852b107a 0x29e443e843d063e 0x1ecc2d684470fda)))))) (q (q (q (q (q (w 0x12742b1872908f2 0x1b9c310860d049e 0x1b7c30b85c5111a 0x21a439d8873027e) (w 0x106c30243158c42 0xb2e17a82cb0d52 0xa3a18fc47d0f2d 0xc7c32a82cb125a)) (q (w 0xf3c35442cb8cfe 0x1b3c49a841b0f66 0x235421e867f0596 0x1b7c2b1863f05ca) (w 0x1b7c2b187730b8a 0x17cc02d42cb8b8a 0x21f42018c76863f 0x20f42978707063e))) (q (q (w 0x2a7218fc49b0be6 0x3c18f883b10c6 0xc7e36f85c5093a 0x1c0424b84571a09) (w 0xc51b887d109a 0x1e6a1d8c61700ce 0x90c4c986870526 0x80c1d8883b1026)) (q (w 0x1b7c1278873063e 0x183430b85c50c7e 0xc5443482cb0876 0x4fc310888d0c1a) (w 0x1db446e42cb8c2e 0x1a61f48068862b 0x20ec4db80670671 0x1c92033c6e70722)))) (q (q (q (w 0xec6430831f9ade 0x5121e7c1d30649 0x227c34385091822 0xc7c3738867092e) (w 0x33841d88069087a 0x1714426870d1352 0x200c43480670dce 0x188430685390a86)) (q (w 0xf4c23840678c2e 0x13b4484894513fe 0x25a418a8ad480d3 0x85453b800f0fda) (w 0x18b436381d30402 0xf4c255431591aa 0xc521d8c4ed063f 0x7844ff431599c2))) (q (q (w 0x188443483b1062a 0x1a440184ed0c2e 0x223409f860d00ce 0x19e165882b10e6) (w 0x32843578945054d 0x11e43d981471006 0x2a5c43e40698e76 0x16cc18ac505028f)) (q (w 0x1ca423c80690a4e 0x185c30685390fee 0x26a442640698e76 0x338459383b18722) (w 0x14142b286690ea6 0x11e43aa85b50b62 0x1a4434873b0e52 0x185c09f806710e6))))) (q (q (q (q (w 0xb2c415860d0c42 0x20aa033c81910ba 0x21343ea8b4d1286 0x1b742e285f3145e) (w 0x140452740698926 0x20ec001887d0fb6 0x3384650880500d2 0x223424f85c512ca)) (q (w 0x185c09f806710d2 0x33e2033c60d0c42 0x16ba034c2c713e6 0x11fc03d857f096a) (w 0x269467d854d0ea6 0x1b7446a86870cfe 0x108435442c78e76 0x106e39d8a488597))) (q (q (w 0x10862e482031275 0x348a1d2c3a50851 0x11ec1bb442988fa 0x15ec2d944578e76) (w 0x11fc35744718a0a 0x31e224dc8dd0792 0x1cec52045498cb2 0x1a1c16886048cd3)) (q (w 0x26e04d86a48e0f 0x1d1c13d831b06a5 0xab218dc74911fa 0x22aa156c38105ee) (w 0x1cec583435386ba 0x16044464753860a 0x4242328a588b03 0x1f242b280d50b36)))) (q (q (q (w 0x124431487910806 0x1b644c747558a02 0x18bc4c0843d0246 0x1b74402850b07d6) (w 0x110422285de8db3 0x1acc0e68ba68edb 0x58c48a41cd8672 0xbec31580d682c7)) (q (w 0x211c14684048d67 0xe0e1c18802851b 0xac23cbcc611651 0xe9c446479b8f82) (w 0x1f265958a44874f 0xbc3f68c251a19 0x20664158d4f10e6 0x1f261b58bcd0f91))) (q (q (w 0x342423cd811029 0x2234599884d0f92 0xdac20f805f13ce 0x17e439882b1032) (w 0x34649281a31a89 0x188c2e3867f0c05 0x1b7421c81228347 0xaac5e881508247)) (q (w 0x200c1b583b91a1e 0xdac6c745c786da 0xee4687836d1006 0xaac5e8436b8b8e) (w 0xdb61b588ba8557 0xbc43982ab1099 0xaae50b8be91006 0x1c1407c85830999)))))))) (q (q (q (q (q (q (q (w 0xaac27c88888b8f 0x13ec36c886889f3 0x13e4017887309fa 0x15f62be888c8f93) (w 0x200a40cc36b083d 0x27dc329486197d2 0x2f7c26282c10d86 0x18543e4836b1536)) (q (w 0x1b644348b7b1032 0xbc43984f906da 0x1e5c1de44c58556 0x131408180df0652) (w 0xaac40c836b13ce 0x22ac3b8883a81bf 0x1b7424884ff11be 0xe406f41038aaa))) (q (q (w 0x40c43e83fb082a 0x21843e4836b0c2a 0x13e41b686d910d2 0x20ea06fc02f10e6) (w 0xbc4398495124e 0x2234081887d108e 0x1f241b580df051a 0xdb436c82ab10c2)) (q (w 0x37e017887309f2 0x3104081c9431099 0x13e41e983ef01be 0x37e01788730556) (w 0x74c40a86310bd5 0x2f441948d810b92 0x21cc27c86dd06d6 0x37c1558861005e)))) (q (q (q (w 0xbc425d840481bf 0x16845da428d807e 0xaae36986c70b3e 0x1aac35289830c6d) (w 0xf601e887285e3 0x15c21b6c4fd10d1 0x1c044b4420f841e 0x12562f98afe882b)) (q (w 0x2782104cce10411 0x10400e44c586f2 0x13e637088f6803b 0x2ab213fc2fb04fd) (w 0x25c0b644f389e6 0x15563188b0a82db 0x29722b8c6230f65 0x1be407146538a22))) (q (q (w 0x19e1a5806681c7 0xfda1a5c3050ee9 0x18c405f43f7841a 0x12762e2849c817f) (w 0xab23b8c6df1a09 0x1c6c45a42ad840a 0x1a1627786848eeb 0xcd227ec4fd1379)) (q (w 0xe7418343358d6e 0xe7624384a2860f 0x190a175c51105d5 0x16fc13b44a38b8a) (w 0xbf610082fc84ef 0x1522072c6f901c9 0x222c33445498e1e 0x190e379892a8b7f))))) (q (q (q (q (w 0x71a35bc4fb0f11 0x1bd457c41c78c46 0xee171803a8df3 0x462171c28d06f5) (w 0x1b742994119857a 0x11ae39d846a86f7 0x2b3a24dc3cd0935 0x1b9c39044ef89de)) (q (w 0x1c3e36f87168a67 0x284234bc6990d2d 0x16e43c7469989ca 0x136637a84d88e2f) (w 0x2c4202cc36900b1 0x188404145a58b4a 0xc60188a308107 0x23aa0b2c6f302c9))) (q (q (w 0x1bfc44646f38a02 0x1bfe389888c8deb 0x2232389c7151119 0x1cdc44646fb8df6) (w 0x1cc6398888c8e2b 0x223214cc2991119 0x1a2444646818d02 0xe5e1cb888c8d13)) (q (w 0x22322c3c5871119 0xeb444643af875e 0xe7e1cf888c875b 0x22321d0c3a11119) (w 0x1ce4446468b8d16 0x16162c2888c8e6f 0x1642399c7331119 0x1c7434645918e3a)))) (q (q (q (w 0x163e38e858e8d1b 0xeda2c5c71d0b15 0x1c742c943b78e3a 0x4be09788028b27) (w 0x200a0a4c1491005 0x2d440141318262 0x2de05b8802816b 0x200a057c0af1005)) (q (w 0xdf44014387870e 0x6ae0d5880286fb 0x200a0d7c1af1005 0x31c401415982b2) (w 0x3260648802818f 0x200a05dc0bb1005 0x67c401406180c2 0x153e2a78802833f))) (q (q (w 0x200a0d0c1a11005 0x4e4035415b82b6 0x1be09c806e80d7 0x34a2aec1390ab9) (w 0x4e406740d38272 0xe3e09c838e819f 0x157a0dec1390379 0x4e41c6455f8272)) (q (w 0xa642dc86f88273 0x198c4d5438d8ce2 0x86e4c1821a8e3b 0x16bc51681a100f5) (w 0x1ce62c2807a8343 0x10123c4c21d1545 0x1a2c399860b0b02 0x4c41ad468b8b96)))))) (q (q (q (q (q (w 0xe0e1c18287026a 0x8c216ec62905b9 0x56a3c7c56501aa 0x1bcc4ce415b80c2) (w 0x124427f86fd0b02 0x99c04b8c208f2f 0x8d4287804f101a 0xd5458a872484cf)) (q (w 0x18a41d443558e1a 0x23e04784808753 0xa423d9c1ab07a1 0x4c4099835b1606) (w 0xc143d942918876 0x1741eb844c86b7 0x181a02ec65b0a8a 0x1b6a3e4c6cb0d8e))) (q (q (w 0x2fbc21648038b9a 0x5e40b8480d884a 0x5e60f289c882e3 0x12bc401481987b2) (w 0x210c42248478dc2 0x20ec37283390626 0x211c439855b0b02 0xe7c2938247087a)) (q (w 0x14e410e8733072e 0x188c14c87150df6 0x1bfc21e46e58c52 0x1b9637288438e26) (w 0x1144422c3a112fd 0x1b9614c87150dca 0x167c12388470ab5 0x210c399839f0a4e)))) (q (q (q (w 0x1b9442284510d5a 0x1b9637d87150532 0x167c2ad86250b15 0x32c2ad458b8b9a) (w 0x13c4506455b8abe 0x2674241888910d2 0x1ec312887302ee 0x11e423f85a3080a)) (q (w 0x1804330858b0ab6 0x1b942e68241087a 0x91a2adc6ad0d4e 0x156e2ad855f85a2) (w 0x14a437088030abd 0x8c454e455f8ab6 0x24b416883b702ee 0x14a429386e50752))) (q (q (w 0x2641e8458b9076 0x15741c3858b0902 0x157e2af855b0d5a 0x5dc2e684cd1551) (w 0x24b416883b7048e 0x157c23c847f0b46 0x1b942ad85270a52 0x288c43e455b8d5a)) (q (w 0x157e47187ed10d2 0x20ec426897510f9 0x2d145c3858b8fda 0x18a421745a388ae) (w 0xe1c22b46e588f2 0x11fc34686ac90c3 0x222e46e83990792 0x3043b8866f001d))))) (q (q (q (q (w 0x14ac29482f91526 0x171441e488d8dea 0x45c2d9489f8dbe 0x23741e4847f013a) (w 0x1bc39d89770372 0x11744388b870182 0x101c121800e813b 0x194c4e889a30166)) (q (w 0x11fc06185b30b22 0x1cec0aa88dd0736 0x1584257850d0372 0x11fc2d9852702b2) (w 0x1cec4bb81b911ba 0x235637a87329177 0x237e315823d04d1 0x1ab4138847f00a5))) (q (q (w 0x23565c788d491d7 0x2e3c4218a930879 0x167c0bd871e91ef 0x1c7e31586fb0e66) (w 0x23fa48ac0431a29 0x23fe31a84790e76 0x249e1c380c50ac1 0x24ae1d0839f00f5)) (q (w 0xf42493c9270ea5 0x812497c1b3070e 0x1c249dc20d198e 0x1244954953960a) (w 0x259616a868d02c2 0x254a4b4c9a5106d 0x28240588043018a 0x9642b0495384e2)))) (q (q (q (w 0x22f40628b87022e 0x1a4c348868f08ba 0xf442e4259966a 0x10f414c854d117b) (w 0x191422e82590496 0x20ea125c87119c2 0x202a12cc8150f9a 0x1366408880f09b2)) (q (w 0x1f3441986111071 0x22f414c87ef09b2 0x1434283851110e6 0x10f226cc67109aa) (w 0x13643f7c5b30a4e 0x1914348845d0cae 0x13664388ce10d26 0x1364405c93b04d1))) (q (q (w 0x1a3c22e8b350496 0x962125c6950c8a 0x92c16986871016 0x1914347867108ba) (w 0x964343424b8d2a 0x184c14c44d98ce2 0x19c4017803d0fba 0x21cc414829710ba)) (q (w 0x13644b4843d0a9a 0x92c670864508ba 0x10f42a68b2c852f 0x202c169896909b3) (w 0x1a3c22e824b052e 0x1362125c6950c8a 0x1fba14bc64508ba 0xbac1da44d989aa))))))) (q (q (q (q (q (q (w 0xa6444487bb0a4e 0x195c439803d0d12 0x217467082970d22 0x115a14bc297018a) (w 0x92c14b83b58702 0x1a3c49d89528497 0xa6214bc6950c8a 0x184e199867104b2)) (q (w 0x2174347c36f0589 0x184e24f86130fdf 0x20ea3f7c49f0fdd 0x158430987ef111a) (w 0x92c66382970d22 0x95424f845d0c8a 0x141c0a342978c8a 0x6e42b085270b66))) (q (q (w 0x14e424f8297125e 0x117434986950d22 0xa5c5478872852f 0x2a3a14bc64508ba) (w 0x1a56322861388ba 0xa641268cbb04b1 0x331c33881550d12 0x1fbe322845d0496)) (q (w 0x162a407c2d50d19 0x171444f88b50e02 0x331c3f786df101e 0x10f4294852b0496) (w 0x2d1422e8645052e 0x2c3f7400d801a 0x10f42a7800d019e 0x191422e82970d2a)))) (q (q (q (w 0x136418f87f88fdf 0x1a4c29c89a50d1a 0x33c10b88730dbe 0x1a4421e854f001a) (w 0x92c66382970d2a 0xb543f7864508ba 0x92e3d387ec801b 0xa5c34a800d1659)) (q (w 0xb141b78ce0801b 0x12bc41e4297807a 0x184c32386490dc2 0xb444238246863f) (w 0x192449a889b0c56 0x177a257c31f0c26 0x136640a888903ca 0x18a4348c9610809))) (q (q (w 0x184c32386490dc2 0x25742ad4695895e 0x12444018d368ab7 0x1423d3c6e1080a) (w 0x12b437287ef818a 0x156c681800b1006 0x180c3d388ff0a16 0x3422e84af0d2a)) (q (w 0x1924370854d0e76 0x12b618f86130c8e 0x142c68187ef0859 0x12be2a6873b08f2) (w 0x31441d855f1029 0x1c0418f800b095e 0x1c1c12344af8bfe 0x91e18f85ff095e))))) (q (q (q (q (w 0x195c44480670bbd 0x1b940e983d3102a 0x314007805103a2 0x10142858d03019a) (w 0x1cec00682470c0a 0x192c32386610a9a 0x14625687010c26 0x27da033c9cd1a6d)) (q (w 0x222443e81e50e7e 0x20ec40a86570fda 0x19c028860d018a 0x198c33084ad0e02) (w 0x14605c831f0c26 0x1b7c3fc801f11d5 0x24ec663895304e2 0x15842d4843b1226))) (q (q (w 0xc1447f892f0d5a 0x14439d800d08ba 0x1fe40138aa480cf 0xcac2e286df004f) (w 0x244c1e8856105f2 0x117435085a9125e 0x1452123c73b00a2 0x14ac45a85b30e02)) (q (w 0x1b7c2b080cf0a4e 0x198422e82550b8a 0x287402882170686 0x1714013873b048e) (w 0x21a2013c0510dbe 0x33e40a888911f6 0x91c35682a7004e 0x144439800d0cae)))) (q (q (q (w 0x1f8a013c0670e76 0x162a033c96309e2 0x10f42958529113e 0x23dc4338b45088e) (w 0x3422e86610b8a 0x168c42242478c52 0x16fc17c8561070e 0x18a435682a7048e)) (q (w 0x1cec006845d08f2 0x32d4434424780a2 0x188c32b831f9112 0x1444398247004e) (w 0x9c32b83ba804f 0x9c30a886880a3 0x73c00d88ea848f 0x1cec1828631041a))) (q (q (w 0x1c1460e8ae88687 0x2dcc083883b194e 0x205401c84dd1662 0x2a5c252887d0d7e) (w 0x3284434854f0f0a 0xd0c37785390fda 0x19c0288ce1048e 0x146013800d093e)) (q (w 0x14e40a1829b01d9 0xf5c0908b451242 0x7745a2884d0bae 0x16e44bd80190c72) (w 0x21a421e87bb06fe 0x195c3f68ca11112 0x21cc2a68a7108ba 0x254a028c02700a2)))))) (q (q (q (q (w 0xbe449d81438c62 0x117418289270876 0x22cc444424790e2 0x9c32b8ca10537) (w 0x144123881510e2 0x2134661883a8687 0xd0c293809d06ff 0x1441378247102a)) (q (w 0x2052028c0270e76 0x91e32b809d8536 0x117412386630879 0x153400688ff004e) (w 0x19d443942478db2 0x217a1a1c5390a9a 0x2ac21ddc5810dfa 0x1de43a3822d091a))) (q (q (w 0xb0433e81f10f9e 0xfec37c897b0382 0xeec43e84e510d6 0x1c7c20385b90dd2) (w 0x2e3c32b8869102a 0x331c31c86490c8a 0x15343dd888908ba 0x160437e8732845b)) (q (w 0x177c2078a248583 0x8742b2825f1162 0x22cc37d868b0e66 0xb0443e86eb09ca) (w 0x2224324864503ca 0x33fc434843d0f76 0x117432b854d045a 0xf645cb422d971e)))) (q (q (q (w 0x2224439861b09e2 0x14e4116848d90d2 0xdc41a1422d8cae 0x21a4650882b0a9e) (w 0xd0e1168ce1001a 0x8b4650854d10e5 0x14ac1608146895b 0x12b41a18b8f0a72)) (q (w 0x8b4330845d087a 0xd0e22e8772845b 0x272256c39f1349 0x8b432b86290c6a) (w 0x2760e486630686 0x25c2d9850b1659 0x2e3c40a821b0b0a 0x8e440a409788f2))) (q (q (w 0x2e3c3568409012e 0x205204bc22d08f2 0x25e5c780970e3e 0x198c44481e504b9) (w 0x1bec301821d027e 0x2e3c35682d70c8e 0x25c14d822d08f2 0x211433186490cae)) (w 0x2e3c0e4809d0d5a 0x25e1a1822d08f2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69825498636343),(3,220454363217924),(6,1076490617901981792),(9,4685909876874986889241),(10,30226724546072329909936153),(11,172883881101906699988429178998710203547673),(12,3726571090403085459461),(14,8560190076241860485289),(19,8744752092570995966048),(20,108312969625746),(23,5704785945),(24,604183956225429970747971141660),(29,31133566489232894696235053),(30,125358553686081),(31,100616656592982),(32,106115154387097),(35,8449545644995675234437),(37,905329640255725705),(40,71637009173873398717079648),(42,65289373713512167852105872),(44,4685738737339830870029),(45,4990047234985534171455083749498965),(46,30528955973949992600969245),(47,116560312934465),(48,79724055724060),(49,1787984580960362514),(50,507614962566603453970093580332),(51,954873082366599253),(52,39549320097733549837842482221934747745),(53,918813498284212253),(54,571990141984677923),(55,918811848412078109),(56,574473397570472579474476269700),(57,2361403943108284235792),(63,436900847076179985),(64,468396903785332753),(65,1744467986620241946654752729407504),(67,8449599694789079015577),(68,257520848017082000808675057681),(71,941364485729394785),(73,1044928033423917201),(75,71939831019176753001119840),(77,77380034168492422027870305),(80,38386973706857394091696156),(83,382836206641291283),(84,972865490711109768),(85,31435871735624143372337174),(86,3984960646213118894125),(87,10268860444),(90,12147908636),(91,14295392284),(93,10268745756),(94,815235649556160557),(95,125906363687075),(99,12147793948),(100,14295277596),(101,14295670812),(103,8412616109903254822957),(104,65289927228433716745543816),(105,954862086848020509),(107,8560081976654650449964),(109,396364598112100371),(111,4362510361),(113,423386749323370515),(114,47832447205407),(115,16321753078515690612342788),(117,160630559239929295286596889360792488656900),(118,32989308600346),(120,9076622334267246190724),(126,1108003168359596184),(129,12482682925),(134,12215132311),(135,6493974569610130817120),(136,64987179260187996836380725),(137,604186074354943536047022768328),(138,9445633791780254515337),(140,38085258972453684080091166),(141,905316444572622988),(142,1053963823471042656),(144,32039338390617948640468996),(145,1044961022799683789),(147,257522056869060610790890029060),(148,1031441426146467884),(149,454916894584643661),(150,30240126869509),(151,120406926319644),(152,120409073868828),(153,986391685037711405),(154,9224353924940186279980),(155,117651435364375),(156,864795044786577437),(157,116561655931021),(160,2213811968422510280721),(161,8449424034059894685849),(162,8117522257818525302825),(163,14362050645),(164,88521089064988),(165,463903200232415267),(166,9445777926760680521824),(167,50583642505301),(168,14228324417),(169,7822257244754672328745),(170,12953510014),(171,5192831711502435547876374994485293),(172,14832607260),(173,66497856775236931906011164),(174,77379370009135226016702560),(175,396364599655669791),(176,70124412945220525681082471),(177,3320801258230648078359),(178,4685909894469521956895),(180,8449514115398290841644),(181,9445602263833278357649),(182,1062952877159620652),(184,9224362949183414722711),(185,32439284441117),(186,31133566489232894897692717),(188,31435797948646748888342569),(191,396347005858979865),(192,14361993284),(193,12913288357932669026327),(194,572010482681241625),(196,217894071341500222646603808772),(199,905323042246434860),(201,1153052361860161737),(203,3984965149814424313933),(205,12147392540),(206,3800322043399536713764),(207,106113677910044),(208,77379443800615671177150492),(209,1108014716318695526),(210,88521357598816),(211,106113677910112),(212,100616656568422),(213,106113677860892),(214,88520954478620),(215,106113677795356),(216,106115556130860),(217,106113677393948),(219,88520954880096),(220,106113677860960),(221,106113677795424),(222,7084274890716094791709),(225,20273120517575859696745923714935496739),(226,584360897698986167643012915244),(227,73753145997634154232348774),(230,973056538174952677442903711782),(231,1031423832282701960),(234,463901001209159705),(241,31435871604997762268340260),(250,12281954362),(251,819703516531785753),(252,92919806844972),(255,1031441426146566246),(256,125905155678252),(258,99517145063468),(259,3837125451857222901777),(260,135805055344684),(263,1062975419631083653),(264,1099004214502015020),(265,3984965149811873849389),(266,125905155432492),(268,6641584561993418833965),(269,9445804936813304160414),(277,3800277004653141557252),(278,1067474621144481888),(279,5637570588),(280,8191322758109136601190),(281,3726571092053426774041),(283,92919941062758),(284,905332388095271008),(285,96218610196582),(286,100616656707686),(287,8449581680390435315910),(288,96218475946086),(289,100616522457190),(290,100617059360870),(291,71637009232424592725155936),(292,2576106197865068673442598728384516),(293,12886147157),(294,819750800901554279),(296,8560226109437931724809),(298,128657692295196),(299,9224480056518695936215),(300,100066833317991),(301,4706034071859358017217975279681561),(306,117654254428189),(307,527423212010277161708670885932),(310,7416352316139158839398),(311,1153027620029767833),(314,4685936897922592776233),(315,4501492001575671291949),(316,27203635112165480195047428),(318,454916894383218724),(319,1153047412648255532),(320,96218744381484),(321,56826413392393993112879148),(322,12214304821),(323,102815814148140),(324,12215287868),(325,129205167022124),(326,8449509606301105332326),(327,837765199679471661),(328,41542817240925223814482966378243792924),(329,1053944579064422445),(331,1067469668442710045),(332,16040050790),(336,12482682909),(337,106115557187628),(339,12953460780),(340,10872889372),(341,611611296406903128170872504416),(342,7121258457454271889452),(343,8707709976289287110700),(344,8707655929794820931628),(345,8707709976289286914092),(346,6752269528935523483692),(347,8707709976288884260908),(348,24483552076573310716084228),(351,4686004452467564494895),(352,9445858996502446194784),(353,77379222417164391754899552),(354,116556755902524),(355,591806673962089726149930041440),(357,71939794175218854493814921),(366,9445804952206466400352),(369,9003042542248374116454),(370,1062977070777671843),(371,1807988108998335512592),(372,14610042008051426533401),(373,9445732875369163464800),(374,106114751643692),(375,11879702572),(376,633897239908271909052827811943),(379,106114751733804),(380,130307430506541),(381,11879653420),(382,8707894633220998979628),(383,16624242787835279992553476),(384,60480052568134),(387,905329640658624681),(391,32988905938979),(392,31435797930625203016474660),(394,977391626501193813),(396,982954919263027582836742004761),(397,1360467971391342600104274465262375585578090500),(399,125357748224085),(403,837725059585220637),(407,73753182891128349166551142),(410,3837386676579804274711),(411,3691298838),(414,2393470426779775550215495604109316),(415,1107988324952621200),(416,35893070859242278319694540760618033202),(418,4077195181225872177491008421552213),(419,74355689883053414450143249),(420,38386973823950984403197977),(421,1062960025931423840),(424,1071974371340607590),(425,12684025909),(426,21103887903510808137557659233869291524),(427,990902431893364832),(428,396364600662482969),(429,9445602263832808595484),(431,905316444841123884),(432,55529297059885),(437,4362575925),(438,13422501913),(442,328789163828871193),(443,1153027620096893088),(445,8560320691627042742316),(446,106115557187612),(447,837769594772709417),(448,106115557138476),(449,1126002722118926364),(450,15906480172),(451,106115557138460),(452,106115556016156),(453,102266795630643),(454,1076429586952806473),(455,851282596234371101),(459,12953542782),(462,436899197540278340),(463,12953444478),(464,12953313406),(465,74357940975869036800016547),(466,70125556787483128968052839),(467,12550856830),(468,9445804932963335544934),(469,1130529414847176891),(470,12282355838),(471,12282224766),(472,869295336953585705),(473,70122383470058760701403161),(474,869295345543938092),(475,837769597927276671),(477,968391031161602144),(481,35737148039185),(487,11073396786),(497,32039855012065095822385156),(498,3136212235147154759699),(499,1053962173867958469),(506,4624931672357409889326385618821216),(507,8449514108801690968217),(513,118210990497894),(515,13423403111),(516,14362927207),(520,90713736273973),(522,968384431072108646),(523,73753182891143743537193004),(525,8117526769666704064608),(527,32988905971717),(528,8560320691627378516131),(531,117110606307497),(532,9445795942808189149329),(536,9003074083389556687011),(537,98960409075741),(538,222658218901580),(543,3800358068347996520473),(545,35737685008413),(547,574473396648049796948838629472),(551,77380255538428507475165389),(552,1153052361323290800),(553,1153052362061488304),(555,106115490046048),(557,70123933149690484916396069),(565,70125888882923499357519968),(568,77379333097628834548940896),(569,69825297080375),(570,14027432032),(571,1153052360249057324),(572,14027399264),(573,106115154321504),(575,14026940512),(576,941364485729419361),(582,1026937276695674972),(583,14647120165776485146642),(586,129204898570342),(589,8707908144020015472736),(590,9003042542797995417702),(593,9445831974905622143078),(596,3837377681477190623237),(598,106113677639776),(604,9003002018649834406021),(606,571990141984759850),(607,14831771733),(608,262470491963635310554046103580),(610,1031430430090764457),(613,999917878962077846),(615,9076770979995400216723),(616,125907236102188),(619,968384432145981542),(620,8412471961729561559085),(623,609136625364764877852272533606),(625,4685909894469454635033),(629,69826370822199),(631,30528955996465789567008793),(633,414377899861417989),(636,8117540287063797440674),(638,40134926139417),(639,119311441764448),(642,119311441666144),(643,119311441272928),(645,119311307448416),(646,119311307055200),(648,119310501748832),(649,9445723876415306342496),(651,977397680794959969),(653,65289373713512167852130448),(655,16442490932),(656,7895891080516546781208),(658,409875950307074077),(662,968384433085505638),(663,1108019663920160987),(665,69827176546398),(666,981896881502994476),(669,954846689859543064),(670,4685909893919765954589),(676,4058765636908144353325),(678,121510733455456),(679,121510732496924),(680,121510733455388),(681,121510330736736),(682,1099007517064077481),(683,100061397032985),(684,572011034249224245),(686,121510262743069),(688,995415378645057565),(689,1099004218328064201),(691,69826908004443),(694,468429892825489444),(695,5192886188118604524571224812871777),(696,1153050712592744550),(698,74356834072130580024467608),(699,9003074083387744747622),(700,311990209745625224853730820119),(701,122610245099616),(702,122610244370528),(703,122610244640864),(704,122609975935072),(705,122609976205408),(706,122606217838688),(707,122610245099646),(710,99516675203204),(711,1004420375252033633),(712,1004422578033639551),(713,141300130111585),(719,122610379268192),(720,122610110832736),(722,4787230567197184505073083910135904),(723,141302076940384),(725,9445732885817342951520),(726,4706086069572359507212711395901536),(727,9445732885817342558304),(728,9445732885816805687392),(729,9445732883617782431840),(730,9445723876418527690848),(735,8412683682045311631456),(736,125905424130092),(737,269902968419188923580549472274),(738,15369789542),(739,7969961829223414095968),(741,15772442726),(742,15235047526),(743,959382731389051049),(744,77379369995612334050246752),(750,9445795944457456451686),(752,19608181976366408559500213861252014084),(756,8707894634869057962028),(759,1062977070777794724),(760,1017922379719188582),(761,16577388646),(762,91817744228407),(763,124804368728166),(766,131407277252710),(768,9076870068534930620518),(769,9076870068534930358374),(770,1071984267951915110),(771,9076843043636752203878),(772,3691421718),(773,9076870065234516426854),(776,486445391383535689),(780,3800358072196287201305),(783,1026937268172398633),(785,15638241382),(786,9224389968582357196902),(787,128108473950310),(788,15638012006),(789,15637749862),(790,1044961020786016300),(795,1049464070926041191),(798,8449455549359735218220),(799,1044961022799421484),(800,9003042552144851132460),(801,69822679621663),(809,7933005281335362920544),(814,3837377679278167326725),(817,15906725932),(818,2109588498291613503518512035078148),(820,68916704772859192939429984),(821,584378427639960483573290598444),(822,8560320691627646812204),(823,9076622335366153789543),(827,9445602263833748250784),(829,4990005136562566303965972349493277),(831,16040943718),(832,16040943742),(833,77379960377012525682901136),(834,436895898468065305),(835,16040452198),(836,16040452222),(837,5192915902912079095493477020778592),(838,1076488965479981159),(839,954832944353353757),(840,75566866754952920877817958),(843,591805766677361621685525856352),(844,572013783833829449),(846,3726656682439398301769),(849,119307280056406),(856,8523726942),(857,761192458591453228),(858,5963320608758734235036160794886178),(859,53330005188633),(860,8052418699641302172941567645597700),(874,8560320671284265689221),(876,125908377215072),(881,6494015112453010104359),(882,7969898771128894931040),(888,572010484829167686),(889,9076798001594171465878),(890,16577388670),(891,38385571713769896350449668),(892,495452590436966473),(893,16576921702),(894,16577650814),(895,16846250110),(896,16577650790),(897,963870936511217766),(899,127556637810790),(903,70126147164367078200615076),(904,106115490078816),(905,16846119038),(906,17248559230),(907,486445941273698309),(908,1153027620029071404),(910,9445804951657180807212),(911,633900866759486182592355287136),(915,8449599698088016650441),(916,905329638778912864),(918,7933005275836261277832),(919,360328107062009881),(920,16040845438),(921,9445859000902036996222),(922,9003002018100078477408),(923,141300197212256),(924,1004398384079945824),(925,17248559200),(926,454899300183744557),(927,486445941139071012),(928,213862125879372),(929,216056316706820),(930,27202085455049552476389380),(931,218255339962372),(932,217706389553168),(933,220459195646028),(934,224852409729028),(935,4021858630813608386568),(937,869298093518168160),(938,532378599608658535335627849753),(939,74357498213433237096063031),(940,9445723876418057928800),(941,215507366297616),(942,14757800630218742456338),(943,56628808704041),(944,27204004159657835187290116),(945,19608344260406572436241149817239355408),(947,3252503),(948,61026586763311),(949,4501537032622733484087),(950,468429892020183076),(952,9224480048271284674723),(954,9076897086833690108051),(955,328785315336847385),(958,1031441426146467993),(959,69218419336068383220621337),(960,4501537032622934777875),(961,125906699100212),(962,50583441154067),(964,752166012648103955),(965,7896026217644439642164),(966,116012168577221),(967,7933045818124619472919),(968,999917329072070758),(970,3252551),(971,968391027940376672),(972,179772432990212),(973,584362711161498060632718368812),(974,4095654622005155168302),(975,217710416576588),(976,3911128627875431415836),(977,463922444504809545),(978,224307486343244),(981,9445795941159391469737),(982,240188176162224694735036194841),(983,63778142467346908655870007),(984,216061149134924),(985,9445602263833278357532),(986,606660744880379228239820537911),(988,824255500174557286),(989,15906586668),(992,100067035111527),(993,986391133604241540),(995,490950639540076588),(996,1103509465343508582),(997,8707894651364685422636),(998,60480052191273),(1000,9445795925763610640428),(1001,1031442525658071142),(1002,1031441426146426982),(1003,1416263397510015110796392331549878651709440004),(1004,218256615301124),(1005,1031445266718949448),(1011,1031441426146468003),(1012,116558433886297),(1013,9445795941158921568352),(1016,134701919838310),(1017,9445732875368223940704),(1018,125906699329700),(1019,13422633001),(1020,1099004216314462310),(1021,477901376799903096890481385476),(1022,40878588658308655252281199112474664996),(1023,954878033189175392),(1024,1842025578270933025),(1025,9224480056517621735526),(1026,1031444725486919776),(1029,586854309341925790151735582886),(1030,574473094970082798742581878982),(1031,131407344033895),(1033,1071984266945257574),(1035,1765464384605634593),(1036,31435797948646749223886889),(1037,97318120980524),(1038,1098981125563645996),(1041,756640475553046560),(1046,31133566484728744641896473),(1047,9003074083389892231270),(1048,10779734354278186541230661527931663916847421603844),(1050,1099007517063979172),(1051,869294244623024172),(1055,35737148137501),(1056,2089338282383681990406944527196185),(1057,16845996158),(1058,12953460862),(1060,1099008066819752038),(1061,35736879603729),(1063,1769974583719051309),(1064,3800484190580187258921),(1065,1099007517265797284),(1066,1108014716520022118),(1067,125348016988201),(1068,756637726304256045),(1069,609131789255712062669834346549),(1071,9076798001594171441248),(1072,869295345543938076),(1073,69218936178212807294337126),(1074,31435797948640151952490501),(1075,8781695138458540515430),(1077,463926292795432998),(1078,609136625364764847611272683573),(1079,4787228078621724427730910991917100),(1080,869294244153262124),(1082,58337570342590426596450308),(1083,572022027553480751),(1084,70126146939164004134969480),(1085,8449509609049883983916),(1087,3726679198787327926313),(1088,609140252437497739804618801284),(1089,7674714822310257369228),(1090,8117522257819062239384),(1091,8191327264457341788313),(1093,5192876284598032018641036549873760),(1095,7416383839136856023180),(1096,2109588501919055090187249205354521),(1097,117657945514073),(1098,423386749323370518),(1099,7121258456904314716204),(1100,125906228920364),(1101,1108014714238320742),(1102,99517145063570),(1103,9224403476630446973030),(1104,842266049990410284),(1105,11878801468),(1106,3911115109376611991556),(1107,70125113921492577663877265),(1108,69218419556781605782618156),(1109,4026982453),(1110,32989308690468),(1111,1697253593662491852804),(1112,3984965149814423920681),(1113,486445391383207977),(1115,53330676514845),(1116,1031441426145919020),(1117,66801121445988543566651488),(1118,125358554218623),(1119,4027015221),(1120,454896551270432809),(1121,1044928033423827089),(1122,8449401512213265662054),(1123,125905423892524),(1124,11879563308),(1125,56628540227625),(1126,77379960187837152077578284),(1127,454892702778368029),(1128,56826413396897592673140780),(1129,270245118056177705),(1130,9224444015624162623584),(1131,70125409069397757016703121),(1132,1785030322391126892282810053296132),(1133,617041529609068566),(1134,12953510032),(1135,824255500174786662),(1136,1108011414159958118),(1137,117661167190105),(1138,824251651145662566),(1139,9445804952204318916652),(1140,486445941138989091),(1142,1004372544080232558),(1143,8560307181928007909478),(1144,14832812117),(1145,71335294371918992561193056),(1146,125907034873900),(1147,1053954471447281760),(1148,968391031162069145),(1149,3984951630217771065385),(1150,3911115109377417396240),(1151,1071967225186164832),(1152,69218825407669225529745510),(1153,16443154516),(1154,14295441436),(1155,8781713156154108223584),(1156,53332018757661),(1157,117108861247620),(1158,56631627382820),(1159,100616253915238),(1160,1044961020786155564),(1162,792726454291079301),(1163,1022416631484268646),(1164,47834460618777),(1165,5839167556),(1166,1031449123533037700),(1167,490950639540117548),(1168,102258675392541),(1169,1098981675319500963),(1170,106114751733918),(1171,547235391348447955114158923872),(1172,1107986124452839568),(1173,12953190526),(1174,12953542800),(1175,9445602259984987193372),(1176,3691421734),(1177,3691421732),(1178,1108014716520284262),(1179,5192901043400146058468975651069996),(1180,73752592536779440232890396),(1182,8781681621609257156710),(1183,38387896309796549945917471),(1184,465518653779889573236220641324),(1185,3959857197),(1186,29140078370845),(1187,69827176439895),(1188,8671001142324062609452),(1189,98960409075757),(1190,102258943828009),(1191,1044931881915932808),(1192,105557210341421),(1194,1022374296796299300),(1195,1098981675319451692),(1196,16845856894),(1197,9445602263833748176940),(1199,9224480051571094888658),(1200,9224471039423098298470),(1202,4848075321335953589904890414702695),(1203,1044931882318635144),(1204,869294245562548268),(1205,69822948237334),(1206,1031423831812890668),(1207,571990141984718890),(1208,396364597642289160),(1209,499958389490360388),(1211,1153027620096893081),(1212,25993897523213369436422148),(1213,59380540940324),(1214,35738087759908),(1215,12953460894),(1216,1099007517265797316),(1217,11879653534),(1218,6752301057427691470873),(1219,74357498213481072429416550),(1220,2576118577265461549768844085764100),(1221,8560320698775009304709),(1222,591806674035692040015498543148),(1223,8449581680390569566304),(1224,7933059333877948137574),(1226,1031430430090764452),(1227,31133566426180300218638372),(1228,3837386668332997222436),(1229,3800484172986323378212),(1230,8191327264458147430550),(1231,1071965574308085862),(1232,9445795929614049419308),(1233,118209782268057),(1234,106114550341728),(1235,117110606307372),(1236,32439150157865),(1237,9445804952206936621100),(1238,40134926082070),(1239,128655344099495),(1240,531457195314110505),(1241,98960140623917),(1242,65289373781070560779034777),(1243,12214247475),(1244,905329640255856742),(1245,9261328500421825994916),(1247,382846103252631577),(1248,3579051196402905620505),(1249,454914145805574217),(1250,65289927305007551975219255),(1251,454916894853079113),(1252,3837377679278167588900),(1253,454916894383218717),(1254,869294245227552870),(1255,609137531025688538342926655524),(1257,486445941273698372),(1258,35738154672153),(1259,35738087563289),(1260,118209782268051),(1261,31435318265738591692202009),(1262,1031448573777617060),(1263,9003042556543501631629),(1264,125906699329705),(1265,50583441170517),(1266,436884902009765917),(1267,4026966035),(1268,292758717542432797),(1269,7121267464099274096665),(1270,436889298781052953),(1271,348489689643574917922082691921805425844232),(1272,1153051260939010159),(1274,14295441460),(1275,47832447205401),(1276,1967594299905833852116760302698521),(1277,1115663763749165848855449471942660),(1278,499958389288804420),(1279,414379549934395428),(1280,77380034168477575533035564),(1281,55529028624425),(1282,16624427273292065200537604),(1283,67626139844693),(1284,905320293467455641),(1285,968391031363125350),(1286,454911946580967497),(1287,55531176370249),(1289,31435650374687562276347921),(1290,30240126844950),(1292,3394597273062567419933),(1293,7859155248047731818540),(1295,396347005456244744),(1296,633895425929192633554361434208),(1299,213857293451268),(1300,7895963138110584709160),(1301,9445795925764081000544),(1302,9445732885817342435424),(1303,9076897086833690296507),(1304,1099004214166470700),(1305,8560320698775345209508),(1306,9224471039423098273975),(1307,69822948237350),(1308,1062975420436652134),(1309,4353827965997123420182),(1310,9445732883618118344800),(1311,62870636635070971071570060),(1313,117660227665975),(1315,270246217769132073),(1317,8560284664479895593158),(1318,8449478081104519176294),(1320,131400163344502),(1321,131407546130650),(1322,9445777922363506688176),(1323,91817140215858),(1325,454896551404675113),(1327,35665341045682191739256836),(1328,47832447107097),(1329,46731391868936),(1330,56628540252201),(1331,74356354366712671028715683),(1332,454896551404675117),(1333,77379443782593027605930080),(1334,1098995419684708396),(1335,9224480056517621768355),(1336,121510329843740),(1337,1071986469458567338),(1338,8191327264457341984921),(1339,414377898519330841),(1341,273617432624395847706492991010643787833429),(1342,6678410460957692829769),(1343,83021651206199),(1344,8449509606301105283174),(1345,468429891147571241),(1346,65289890285401574774874257),(1347,7933005281335362920566),(1348,9445723876418326364256),(1349,4685909893919564849181),(1350,4353823444802960932889),(1351,1053963823135424608),(1352,106114214731830),(1353,9445858986051112845408),(1354,9445732883614561083488),(1355,6174728277),(1356,109961364119641),(1359,68914970206884335848955940),(1360,77379370009135229238321248),(1361,531454995149824019),(1362,604184865318429938479321612420),(1363,12215287927),(1365,869298094457823328),(1367,16624242828369326241873924),(1369,3136275280045185146885),(1370,38385571736285695195611140),(1371,53330676391965),(1372,572013784035156041),(1373,30528623955072464741277704),(1374,819710661545599021),(1375,35737148039193),(1376,103915996004396),(1377,17247764544),(1378,3959857181),(1379,436897545118228497),(1380,38387305919409498479771664),(1381,5638727773255976118991888419274760),(1382,549471593823551514),(1384,4353895527687310065702),(1385,463926291654434857),(1386,117659959025761),(1387,1837526928593756245),(1388,463926292661215268),(1389,35893375125102029574022451082675167268),(1390,69825498636347),(1391,77379222417164391754752096),(1392,99516675145756),(1393,436895898602283033),(1394,3837377679278167367685),(1395,2150175606163313090140031286509584),(1396,609121811521973575024938000392),(1397,481942341511651364),(1398,3911115112128210075664),(1399,486445391383273513),(1400,761200156045508710),(1401,32988905971753),(1402,125906699329689),(1403,436896998315237401),(1405,4021845121112090124306),(1406,75322452344857),(1408,53332421574741),(1410,125909316288644),(1411,9445602263833278357600),(1412,633896635408437080145481965664),(1414,8449626716386238996644),(1415,3726688208735562776580),(1417,572022030372134943),(1419,14499672296931058720772),(1420,3800484189480675549225),(1421,135803109433446),(1422,25692736069540179337207812),(1423,9445723874768790487136),(1424,237712598388855278441920086020),(1425,12080128059),(1426,55531511914569),(1430,14228652184),(1431,105784551419032553904578590),(1432,382846103252623385),(1434,95668317397088),(1435,531457195313979417),(1436,4095654622005155168305),(1437,4021858630813608386630),(1438,125906229436460),(1439,48384216547405),(1440,499956736397221924),(1441,38883833847283970555225795140625956908),(1442,106115422920800),(1443,89070710702164),(1444,4501537032622934810643),(1445,9076897086833690296378),(1446,125908377051301),(1449,4686026990258857091100),(1455,53330676506653),(1456,481942341511651369),(1460,48384216432659),(1465,396339309143334929),(1469,974901),(1471,3837377657284981891077),(1472,1785062510947989906970636508667913),(1473,47832715681817),(1474,38387896309802048309469220),(1475,12147957788),(1477,436897544312922134),(1479,17248010336),(1480,50583374045209),(1483,32644834507276465109377092),(1485,1076460377775333538),(1488,255037713018363356992864854041),(1489,572024230268117079),(1491,216057726263300),(1497,396339309344661509),(1500,4990007617582793082266803685818393),(1502,179777265418316),(1503,3246847655897093898265),(1505,12483289211),(1506,55528894382085),(1508,257522661147534504764931063812),(1509,8560081976654180712580),(1513,9445602263832808652945),(1514,4685909894469522219088),(1521,4686026979260921790480),(1523,4353854988144777797702),(1525,100066162573463),(1526,74356907868128918665347224),(1531,1031449121452834983),(1534,3800421132487614578713),(1536,16624242828372074685399044),(1546,1044941227764793508),(1550,4353900032388126613551),(1551,454910296508039221),(1553,436895897126084637),(1556,468429892288585764),(1559,544517586435451098012144985773925164531730),(1560,454893802491322397),(1561,3984965149813753159748),(1562,55528894308371),(1564,4501271293853956284442),(1565,125906699329699),(1567,215511124738119),(1568,16845996219),(1570,125905424130194),(1571,105557210341405),(1572,972865490711134341),(1576,396356901530705925),(1577,905319193955827870),(1581,117110136389764),(1588,116561924391109),(1590,10268082204),(1591,32040260867454665727688722),(1592,31435650374687562141933576),(1598,70125076996477583451422852),(1599,8560194579840548241553),(1600,1031441426146566313),(1601,3837377684774920298501),(1603,3800421132487614603289),(1604,436896996301971481),(1605,55529364168745),(1608,12147957844),(1609,1126029664987136175),(1610,135805525647535),(1613,463901001746030614),(1615,4501537032623069241394),(1616,15906676954),(1617,1783486482649661516),(1623,3579064689608527888401),(1626,59380406591561),(1627,486445941139087396),(1628,71335072952453208495915140),(1629,1031430429688012966),(1630,47832447229977),(1632,100062336557097),(1635,1067481769849749549),(1636,14610109570293113913372),(1637,1107986124788408467),(1638,100067035119783),(1639,130299040931876),(1640,117112149655684),(1643,3246955758782972633110),(1645,30240126902301),(1647,129205166456876),(1648,15906676780),(1651,1031445275377049801),(1658,454910297112125465),(1660,819750800968704165),(1668,9224480056518695903379),(1679,7711207445555250233352),(1685,8781713156152967176329),(1686,117108861247634),(1687,5354813653491273922465216791248900),(1688,40878142403238244656550305591467475097),(1692,14295670946),(1694,292766414929240105),(1701,8560113505701406736547),(1702,905324141758152862),(1703,12482781237),(1705,100615448084504),(1707,436884901003075613),(1711,12148031516),(1720,99516675203218),(1721,12148031641),(1726,572010484829167638),(1728,35737685041193),(1732,53332153114653),(1734,1769979528433811460),(1738,968374536876777616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153443e84bf10e5 0x210c1604097812e 0x25e5c7845d012e 0x278c43e409d94a6) (w 0x16cc26a88730a72 0x11e442e84ad08e2 0x8b404e85270a9a 0x15341758151171e)) (q (w 0x25c344809d0a4e 0x51a04bcb8f045a 0x11e404ec9a508e2 0x2f2209fc2d50a72) (w 0x5f408584a504a6 0x25ec2388ae503b2 0x18a43178889028e 0x205423c840b0c1a))) (q (q (w 0xbd404e41c989ea 0x4fc47f81c90d5a 0x1fb423c86570a72 0x2762a688730496) (w 0x12344158a1919c1 0x21cc033824b00a2 0x25c32b8539013a 0x20aa04ec54f0a9a)) (q (w 0x25c29c80511432 0x2174670886909e2 0x14e42468ce10d1e 0x153c2a680970cae) (w 0x4fc0dc87f2827f 0xa5c293887310ba 0x27404b854d0a9e 0x15342a782971586)))) (q (q (q (w 0xe4441d409d812e 0x72652d8327027f 0x20ac028883f10b9 0x205445886c1119e) (w 0x21a430d87bb012e 0x32842468a711112 0x94e29c8657013a 0x18ac4cf8b1b10a9)) (q (w 0x20ac0e88d388537 0xa6c4bd81d3015a 0x6243f6429b90d2 0x124451a80c51076) (w 0x21f4206840f0cf2 0x21ac56885f90bae 0x1b84373861b0b72 0xb6c321875a8313))) (q (q (w 0x7341df83c10786 0x7740c441cd86de 0x2b44bd87171056 0x8740e6883b092a) (w 0x186c373885d0536 0xdc410940ad90d2 0x94c05680511056 0x21a4246861b14e2)) (q (w 0x1eec04b86570a72 0x19143248ca11112 0x27421e864b0c8e 0xc94415405188ba) (w 0x195c459873f004e 0x23fc40a81e50c3a 0x117421e864500a2 0x2743dd8ca11112))))) (q (q (q (q (w 0x20ac39e883a804f 0x6260628495015b 0xf4c0c4860f13a5 0x117421e804f085e) (w 0x205431a850b08f2 0x217401e8a71107e 0x1eec6508889004e 0x14432b8097013a)) (q (w 0x1444ea87ec80a3 0x217401e8a7106de 0x27465087bb004e 0x169c3544027812e) (w 0x18ac45180270d4e 0x154c2a6843d0cfe 0x2764fa87ec80a3 0xb7c1e3818b0886))) (q (q (w 0x1465388051102a 0x31441d8a471055 0x7244fa41898be6 0x21a41ba81c98fda) (w 0x1cbc0e441cd83ca 0x30020e4c86907f2 0x25c408483dd02be 0x38401c87770832)) (q (w 0x20ec43e87ed11c6 0x21a42f987010312 0x2132084c1e50c3a 0x291c51b882b04de) (w 0x62646e883a82bf 0x8743bb87ed02be 0x11fc0e481091136 0xb5c17086ab08ca)))) (q (q (q (w 0x21a453881e5039a 0x14442e873b05ba 0x154c2a6843d0cfe 0x18ac4834109804e) (w 0x14442e8109102a 0x153421e867f004e 0x2d1442e40518aa6 0xdc4490836f1056)) (q (w 0x1aaa028ca7100a2 0xe9c14741098586 0x19546498ccd0396 0x1bfc38f82dd0d16) (w 0x172c0288b8f0df6 0x154c2a6843d0cfe 0x2c944344051804e 0x14e45c7815f85ba))) (q (q (w 0x7260288873004e 0xf442e873b02bd 0x174c01385390392 0x51a0afc05110e6) (w 0x217459288690b7e 0x21cc0af8299007a 0x1462e9853900a2 0xe4445285251099)) (q (w 0x266c12e883b0442 0x1e1440786ab05ae 0x243432c865b07c2 0xf442e860f1166) (w 0x20540f285d3093e 0x25fc338845082bf 0x194c56f843d04b2 0x1fb443e81b908e2)))))) (q (q (q (q (q (w 0x57c26a84f509b6 0xf442e873b0696 0x1442e980270a72 0x57e12a849f08f2) (w 0xbac34482c90d55 0x136c3f6887d0b02 0x7265c7847909ea 0x196c110814f1149)) (q (w 0x22cc2548b6104ba 0x18d416b881503ca 0x2e3c23c86a50d56 0x724028860f0f0a) (w 0x53e29c802702be 0x21720e4ca4b1019 0x79456d82df02aa 0x72431a881504b2))) (q (q (w 0x19c418083f9062a 0x174c29c815f029e 0x11e402885b90c1e 0xe44426414f893e) (w 0x21841d8882a82bf 0x96401e885d039b 0x20542e986710d02 0x11e416f8ada8427)) (q (w 0xb5c4cc425383ca 0x84c0e686ab1076 0x20540f2849f0c1e 0x94c42e81cd8e76) (w 0x205423c85b90c1e 0x16042d942138c6a 0x2cb401e81ad171e 0x10240e6825390ba)))) (q (q (q (w 0x11e42e986350426 0xd2c0e64213893e 0x84c0e4840904a6 0x11e402885d3004e) (w 0x53c21c843b0ac2 0x53e29c8315093e 0x16cc12c839b0b21 0x1aac58486710d02)) (q (w 0x183c0138adb05ae 0x10f428584790b72 0x53c43985530a9a 0x102439d881503ca) (w 0x73643481c980a2 0x21a2109c9451029 0x29c4439861f029e 0x84e40a85d30426))) (q (q (w 0x11e40e4850b0211 0x21a2084c73b004e 0x96433881090c32 0x14440a81e51076) (w 0x126c22b42538fda 0x2c644398253051f 0x174c01388690c6e 0x28d214dc051102a)) (q (w 0x1934109882b1206 0x94c084843d0c9e 0x21cc24885530a9a 0x42614d814f0392) (w 0x194c4bf89f104b1 0x11e428881cd15be 0x42439d80270816 0x3cc4ce41c980a2))))) (q (q (q (q (w 0x1a9c248859f12fe 0x2144338887d0d4a 0x1cec013883b04b2 0x174c31b8869102a) (w 0x126c4bb41cd8a1a 0x18dc58c8873039a 0x9c02881c910d2 0x42440a873b0ba6)) (q (w 0x17f44d186968213 0x22ec24d84510c6e 0x1cec01389b512fe 0x283c43e41c98372) (w 0x3142948873133a 0x11d40ac838f124e 0x5ec1ca81770b66 0x1d4c013834b10d2))) (q (q (w 0x84e0dc873b0212 0x20ac0628b2510e5 0x2224434835d14d2 0x20ac20882b084a7) (w 0x94c1c4887100d6 0xd7429c8631122a 0xb34168847507a2 0x11fc03d82d50d4e)) (q (w 0x25fc013873b0372 0x146c02a80fe84a7 0xccc0dc847f04a6 0x149c2c8873080ab) (w 0x3fe01385b30d56 0x11d402a88bb1075 0x6e439d897f01fe 0x10e4346862280ab)))) (q (q (q (w 0x22ec0aa849b0d56 0x724168897f08fe 0x3d44d189b50a36 0x1cec013804112ee) (w 0x188c44441c98372 0x1c640ab82590212 0x19c416a807b076e 0x16cc35786ab0b02)) (q (w 0x25fc0dc873b004e 0x20ec53f851a82af 0x24b4426892b0372 0x94e0e4815708fe) (w 0x9540fd838f03f1 0x3c3688c9503a2 0x132c24180ef0992 0x18ac2dc84070d8a))) (q (q (w 0x1a9c48a83130e1a 0xb5416882cd109a 0x11fc03d892b125a 0x9c1a581570b3e) (w 0x1bb439d83050ea6 0x3be44480411076 0x21c4248849901a5 0x84c624899d0712)) (q (w 0xd2c077817b02ee 0x22240dc8753004e 0xc4c191882a81a7 0xe54109884d10e2) (w 0x9c1a580d300aa 0x10441d875306ba 0x1a7443e40d39112 0x1354286850710e6))))))) (q (q (q (q (q (q (w 0xd2c434853901a6 0x1792069c889004e 0x3be36e84b7123a 0x17bc268820d071d) (w 0x24b40ac80ef0ffe 0x1eac318847f0daa 0x9c182875301a6 0x12dc63440d38e76)) (q (w 0x34c129805481df 0xd741b5878280ab 0x3140abc03d058a 0x84e06287ec82ef) (w 0x7ec6a542538316 0x32c12983c083f7 0xa6e1ae842684a7 0xf02129c03d04a6))) (q (q (w 0x62c065429b8536 0x269a14dc29b0fda 0x62c27e42c39582 0x102456d42c98196) (w 0x27a416142db8b72 0x1fb4065818b13ae 0x5dc1298815007a 0x31416487ec82ef)) (q (w 0x21dc39e82e684a7 0x1ee441d830b01ca 0xf041df82d7010a 0x21f4027836b0dce) (w 0x1fb430d88690222 0x205430783b901be 0x320a072c82b0c3a 0x1243dc41118d82)))) (q (q (q (w 0xefc16b823d067e 0x322a161c5f306d6 0x15cc17342f586d6 0x2d1a18ac03b0d32) (w 0xc440e981ef04ce 0x16e460e831510d2 0xefc04280b30586 0x1b9c591884d0782)) (q (w 0x127c17a8815007e 0xdac07288ab1076 0x222441580df0fda 0x2132042c03d02ee) (w 0x396186830b027e 0x4fe042885d0646 0x16e42fd800307f9 0x314c6a6823b1076))) (q (q (w 0x20ea0bbc21d10d2 0x8740bb839b1262 0x21a45bd863504d2 0x5de0f782f703a6) (w 0x20ea11dc0611259 0x109a133c0411266 0x2b140af42c386f2 0xcfe1b3815e862b)) (q (w 0x10440a89a913e9 0x180416084048687 0xc061fe83008787 0x21a202ec46700b9) (w 0x21f450584011426 0x3541138b170f26 0x20b44c843c781c2 0x21f424880d510d2))))) (q (q (q (q (w 0x2194600440d81c2 0x374070825f0106 0x32a041c03901b2 0x2abc1308bbf031a) (w 0x20c0f481eb1056 0x37640a840d0072 0x103631783eb1221 0x2e1a064c0c9001d)) (q (w 0x2bec65a440f916e 0x14fc4e484a70912 0x13c459283d90c36 0x28240a188691112) (w 0x22740628873170e 0x121435141438162 0xf6429c84a70b5e 0x2a92208c4f1164a))) (q (q (w 0x222428f8b050c62 0x69417588690822 0x50c4c182f30b0a 0x21cc060831d171e) (w 0x696058889d018a 0xbce2838585110d 0x1a3c05e840f0349 0x20ea05ecb87018a)) (q (w 0x69637586ed007e 0x2f442e83050285 0x248413d834c817b 0x1e1436188a5109a) (w 0xf6c58084a5140e 0x80c4ca890907aa 0x304058800f037e 0x13b46ab885d0a86)))) (q (q (q (w 0x2f440a80c510e6 0x188440c4143970e 0xd340a18888869b 0x13b405e881510d2) (w 0x1aaa0a1c0c510e6 0x13845ea440f88fa 0x6e439d85b28823 0x11460dd8bd2885f)) (q (w 0x11764ad81af11b9 0xa64356847f1255 0x11f63768a8c88cf 0xa62246c6290f69) (w 0x1ca24cc6710f9a 0x3004130807390ee 0x12b639885b084c3 0xe1c0d5884507a1))) (q (q (w 0x3fc2da44af8e2a 0x5ae4bf816a81ff 0x24b2075c0eb0461 0x24b2098c13102b6) (w 0x21b2098c131035e 0x56e20187010d96 0x1d1c0be81530f09 0x75c5c0874914c6)) (q (w 0x13ec0808ac703ce 0xdac4554153893e 0xf441d082ec896f 0x119e39b8466897f) (w 0x29d2265c3050c56 0x161417544dd8b02 0xbbe17788c909c3 0x153e38a83a91255)))))) (q (q (q (q (q (w 0x21ca23bc4770879 0xdac0f48905153e 0x20aa2adc88910ba 0x156c636455f8196) (w 0x273c21e455b902a 0x2a242c0857d080a 0x15ce37d8b8f0b5e 0x97410e89550c15)) (q (w 0xa642b98507080a 0x2c641ec80510df6 0x15ce0f2861d10d2 0x144423c814f0b69) (w 0x21ca2b9cb8f0ae6 0x23a42f0458b920a 0x168e375861d12f6 0x169e41580df0fd9))) (q (q (w 0x217412588730196 0xb5c3fe424b8ab6 0x37c017822e8ab7 0x14443ac422f8fda) (w 0x1e603c84e08b53 0x10f2270c6d70581 0x1bfc1d789ab070a 0x11da2d9c8d50e26)) (q (w 0x1a0416044778e3a 0x28b40de45df8dfe 0x1c4c2a681710b5e 0x13fc51e85df087a) (w 0x17862c087970922 0x10f41f3838508c5 0x15f404684770d02 0x2c7c23c816f037a)))) (q (q (q (w 0xb7422c8cc682df 0xa6431486e510aa 0x15f42d541bd8df6 0x118e04b87bb08b3) (w 0x136c37586890689 0x17ee23189aa868b 0x6f601582db0379 0xb7c12e8263043a)) (q (w 0x1e41a285fb03ca 0x283c434851108f2 0xb6e444861d10fa 0x19c414c83a704b1) (w 0x28021a2c9590582 0x13343dd843d01e6 0x1bf416086d70e26 0x3ce2ef85070b02))) (q (q (w 0x96453a82eb080d 0x160433886890532 0x3d408642eb8a0e 0x1b5c16f8573099a) (w 0x141c17582c101e6 0x222416d86fd0b02 0x1fb45c7887310ba 0x43642e8873005e)) (q (w 0xb064448a5b1055 0x20ec1d388ad1099 0x20ac21981e90582 0x314444885d0496) (w 0x4740b742c1821a 0x15f42d9411d8afa 0xebc03d847f08ee 0x2a3c2d5416f875a))))) (q (q (q (q (w 0x142c23c811d147a 0x269c1ae83c0823b 0x1ff216dc7ed0316 0x1bec16e86290cae) (w 0x12641198869033a 0xb7c0f2861d1076 0xb6c5c788890fda 0x2174160810d0b4e)) (q (w 0x21a20b7c16f0496 0x5bc340838d023a 0x43412585e110fa 0x4765c788890582) (w 0x142c23c81bd04c5 0x8cc12e8869043a 0x79430e87ed0bc2 0x4745c782df1112))) (q (q (w 0x92c42e810d0582 0x8f44cf410d902a 0x24d4229843c823b 0x5be37d862b0532) (w 0x11e414c80790435 0x6f60f78932833b 0x144423c84631455 0x283c434424b85f6)) (q (w 0xfa131c87d0496 0x21ca160cb3514f6 0x21cc01787ed04c6 0x6dc54a4263971e) (w 0x1ec20382f2836f 0x3cc0db86890532 0x2e3c28385810496 0x2224086885d04c6)))) (q (q (q (w 0x2174439802f0fda 0x6765c7819c81e7 0x92e415894b14d1 0x472056c0bd0159) (w 0x102c56c838d080a 0x1e420488e4823b 0x474434804f0472 0x21f441581ef171e)) (q (w 0x332c48b85f0823b 0xf642028175047a 0xb0443441758816 0x1bd408e83ad02ea) (w 0x69443e84db015a 0x476444885d021a 0x47425d803f0159 0x21cc42e810d1112))) (q (q (w 0x21cc01787ed01e6 0xfec1ac40ad90ba 0x5ba079c4e71436 0x12dc415411d9526) (w 0x314056416f90ba 0x6961d38d4e82eb 0x5d40b7882b1076 0xd84426416f90ba)) (q (w 0x5be0b787ec82eb 0x86c01385850b55 0x11e45c7829905ba 0x21f40798a428437) (w 0x32c4348b8f0bc2 0x3ce08080df1056 0x2e3c23c84630fa1 0x2b408680f30a16)))))))) (q (q (q (q (q (q (q (w 0x157a079c85d02de 0x2174056816f01be 0xb5c01d811c84c7 0x290c4ac83bd171e) (w 0x21f40808869080a 0x102446d842c8077 0x142c31a84790436 0x21f427480e10076)) (q (w 0xdbc0c58b8f0bc2 0x2b408680f304c6 0x21740b781011112 0x3ce37a85748077) (w 0xad4026836d0209 0x171c6ca8d3901aa 0x404079879709fe 0x4e2026c3ad0b9e))) (q (q (w 0x32c0c5804d074e 0xec415883b084e 0x2174086816f01be 0xa9c1e8403b815a) (w 0x6dc2c080fe809b 0x1cdc1d0892b08fe 0x154c54440ad8372 0x1cdc0dc84be821b)) (q (w 0x280c415411d8702 0x20543f6811d02df 0x2b208ec03b1112 0x23ea056c3a112fe) (w 0x1aac43488730cae 0x25fc23f83570a1a 0x24ac0848499015a 0xec39b88890742)))) (q (q (q (w 0x2b63f68815023a 0xec08ec1551075 0x29ac1b640ad815a 0x141453541b789aa) (w 0x183430784668437 0x13a4070889484c7 0x20ec2b2858110fa 0x3543cb8872856b)) (q (w 0x297c19d81eb0cba 0x6dc18989f710fa 0xe5c495884d00fa 0xad4376861d0e6e) (w 0x2054444803b1076 0x2b601d8155015a 0x176c4278c6f187d 0x89c35f848b1162))) (q (q (w 0x298426384c3043e 0x2d840f280e101c6 0x38e30e86eb09d2 0x1ba0f5c68911fd) (w 0x249451f802108c2 0x141c0ac81a0843f 0xe24534882a82b3 0xe84492883b125e)) (q (w 0x1cdc495845106ba 0x11441ae82888343 0xec05687371256 0x168410f86aa8513) (w 0x24ac0dd87370e62 0x87e1c083a1124a 0x16c4010845f00dd 0x87c23f81bb1106))))) (q (q (q (q (w 0x21f44fb87ed150a 0xe5c42683130376 0x11441c081a11076 0xd02010c7371256) (w 0x20ec37680490a0e 0xc7c57d8c28843f 0xad6439888910d2 0x1e5c43985250436)) (q (w 0x6dc19d80d501b2 0x842c0821f0fda 0x98c0d082890702 0x213449284510626) (w 0x1cdc1cb83a11256 0xec056883b0dda 0x8601d81551112 0x8401dc05f10b9))) (q (q (w 0x25641c18d5e815b 0x23a41ef82b88343 0x2e9c46541b7972e 0x1aa423786290f52) (w 0x21a40db8657088a 0x212c1e282d7138e 0x150c25487850322 0x150c0c8859d08ca)) (q (w 0x13b441d84990342 0x646444861d0042 0x6444268b5f170d 0x15e46c641918042) (w 0x61c400881715ae 0x88c16f86ed078a 0x7945b0825d15ca 0x13b430e819105be)))) (q (q (q (w 0x21cc0108b2d1076 0x2b442e88151112 0x646030888e815b 0x2e1c1d38b5f1099) (w 0x2174010805f165a 0xbd441540ad815a 0x2b43f680c51112 0x2cb2056c81510ba)) (q (w 0x37c41581010196 0x2b020d0c0ad10ba 0x217459689a716be 0x37c41580210202) (w 0x355c0d080ad10ba 0x2054010885d0342 0x13b42a189fe815b 0x2c045758ae68343))) (q (q (w 0x150c4e0818d16e6 0x13ec0f289c907be 0x272c43441b78c3a 0x21cc02f8b87031e) (w 0x1fb442e80211112 0x12dc4fa421b815a 0x1acc078421f8fda 0x1bd414c8351047a)) (q (w 0xb9a078c03f0976 0xefc15e8199030e 0x61e2dc86f90782 0x21a418881d306bd) (w 0xdac078860f030e 0x20ec01f80c51056 0x1fb410d849f043e 0x2b412780211112)))))) (q (q (q (q (q (w 0x275c560403f90ba 0x21cc41580cb084e 0x217401f80df005e 0xf7c5cb403f815a) (w 0xc2c1148338815b 0xf840f9890c81e3 0x20ec4be81f4830f 0x2e1c41581ef0496)) (q (w 0x8bc444803f10ba 0x1adc46c419990ba 0x5820f7ca0509f6 0x2adc0cc41f592ce) (w 0xfe42e8021007e 0x74c3448ccf0d4d 0x1c5431a8a0902c2 0xfc0278041060a))) (q (q (w 0x103a0ccc8151112 0x86e1d0892b12fe 0x5ae1d0816b1255 0x126445986570435) (w 0x22240cc811d0e2a 0xd7455e4199807e 0x20ea10dc04106b6 0x10438a821b1862)) (q (w 0x47210dc8151056 0x794434890d132e 0x66401f88890436 0x21a44e58c908437) (w 0x86c0cc8021095e 0x21320ccc03f1112 0x20ac1b0821b872e 0x24aa10fc03f1112)))) (q (q (q (w 0xe1c0d7c3d1035e 0x1a2457e81608453 0x8aa0b0c6350d4e 0xc0c495422f8626) (w 0x9c2114c8150452 0x24aa125c63515fa 0x8ba131c22f00fa 0x92c434810b006a)) (q (w 0x6344bd81d303e2 0x98a117c4fb060a 0x195c0b088690032 0xc140c68333045e) (w 0x8a43f684fb102a 0x34e443941618e2a 0x20ec0b0821a8453 0x66401f802102aa))) (q (q (w 0x21320b0c889043e 0x196408c8397166e 0x183c3f688b304ba 0x89c3e681e50dd2) (w 0x6640b081551076 0x21a208cc03f1112 0xa641d0897f0a9e 0x21a4182854e82c3)) (q (w 0x3a0ccc299102a 0x1014105832d1a12 0x24d42e583d104e2 0x24ac4218099012a) (w 0x1a9c22986ad198e 0xa6431583050a9e 0x46437d8715139a 0x26640a821f007e))))) (q (q (q (q (w 0x82e314855b0a9d 0x79412786fb019e 0xa6401f88890c3a 0x3244067c0990232) (w 0x10a4495422f843e 0x50c12ec7150c52 0x87c010822f0cae 0x21a20a1c119007e)) (q (w 0x33c32b825d09de 0x1fb444481e50042 0x26408c803f0286 0x187437d820a819f) (w 0xb8452f420b8532 0x1bb426c823307ba 0x1cfc12781551076 0x1fb410588690c3a))) (q (q (w 0x222404c81e50286 0xcea105c119007e 0xc4c11982e101ba 0x93c0aa883b0dda) (w 0x97443484fb0c3a 0x33c439820b0cae 0xe5c42681430fda 0x26408c803f0042)) (q (w 0xbdc3d940999112 0xe2422e40cf8712 0xa64153854e8233 0x205417b81ae8287) (w 0x1f64664420b8712 0xc941f0821f861a 0x682117ca830652 0xc5441d425d83d2)))) (q (q (q (w 0xfc04c820a84c7 0x82c38a803e8417 0x20ec38a81188417 0x26401f820b02de) (w 0xe5c150416f9112 0x5be0b7882b007e 0x244156864b1685 0xe5c495816d011a)) (q (w 0x81417b838107a2 0x5bc01f88150e2a 0xe040b5408d8132 0x1632048c7150fda) (w 0x82e060838112ae 0xfc04c809102dd 0x31c4502833c8123 0x13bc01c81d9143e))) (q (q (w 0x9c657289b107b2 0x21a44fb882d0285 0x1bb427d861d04e2 0x213441d819b0626) (w 0x21040a14289872e 0x50e4e08af710d2 0x93c56380dd0209 0xa2206ec4fb0c3a)) (q (w 0x37443942898666 0x474144818d0286 0x22240b7808d0122 0x8604c803f0042) (w 0xe2438a82a7035d 0x23638a816a807f 0x246010808510b9 0x222204cc0411029))))))) (q (q (q (q (q (q (w 0xe440ba40dd837a 0x222406e80911076 0xc2c0968a5e81bb 0x394192411d8dce) (w 0x21341be87108287 0x19cc180416b9352 0x1e043a188a50f26 0x150432d80ac82df)) (q (w 0x37606e882a815b 0x65401a846d0115 0x4e00987ec806b 0x1b143ae80a50209) (w 0x16e43cf874b0632 0x5d633985488117 0x123c47e811f0281 0x1e7c18c86c5057e))) (q (q (w 0xda4010870d1112 0x47e55c805d02ea 0x2b4c1fe8b011779 0x1e720a0c4ed15b2) (w 0x5d64d884eb0ace 0x65606a8d7d1aa5 0x6be3f68b8701b9 0x29c3c0870d0249)) (q (w 0x19743a588a50ede 0x84373888915d6 0x25ac13c8354837b 0x9e638683131692) (w 0x22943b78125014d 0x1ebc3c741258e96 0x22ba144c47312d6 0x52c58981e31692)))) (q (q (q (w 0x6140de41e38e1a 0x222427d8021015a 0x81c0f1815e837b 0x1b9c49181e3902a) (w 0x1b1c53381e2855b 0x21a40de883b055a 0x16e41c3865d15b2 0x1b9c27d860f1602)) (q (w 0x357c0df88890042 0x1f40f741bd81ba 0x1c2413b892d0c22 0x9e442681250cb2) (w 0x16e427d80ad030a 0x222430780210dce 0x122457d41e3837e 0x299c4348611141a))) (q (q (w 0xcc436381e31076 0x74c0f281f1102a 0xe1c6af8b01037a 0x6bc27d80dd0122) (w 0x1e2441d41bd9112 0x1bc443e852d11de 0x1ec4452879307fe 0xf7c3148b0116c2)) (q (w 0xd344e4886907c2 0x173440a81e50c3a 0x3746af81bf139a 0x6bc27d86e71112) (w 0x66c0108091037a 0x100c144419b81ba 0x150c27687ac835f 0x127c45e41bd831a))))) (q (q (q (q (w 0x253c2c641e38042 0x272c4348635009e 0x7be44483050182 0x11434d85f710cd) (w 0x2134215842504de 0x5d428484150806 0xc0a0887d0c52 0x11601086e71112)) (q (w 0x1c9403f870b15d9 0x2a1c43e85690822 0x12ac1e980451076 0x187443480ad16c2) (w 0x7bc40a89cb03ca 0x84373888901ba 0x78c0cd854309da 0x93c0de40458fda))) (q (q (w 0x1fc0db881480ff 0x116444819b008a 0x374022821310e5 0x20543af884c80ff) (w 0x1daa0a0c379015b 0x17404541758e1a 0x92c13488690c56 0x87413d80b9113a)) (q (w 0x21343868a37097a 0x14f443982c31242 0x8437388890006 0x22e182818d09f6) (w 0xc1431a81fb18b5 0x47c43441b7819a 0xb0c4268b13036e 0x16e429e88731076)))) (q (q (q (w 0x13ec01086e71112 0x8a2045c08b031a 0x66c048808b139a 0x22e03f80dd008a) (w 0x243432d89ed07c5 0x47e30e8b611166 0x36c2a283e3024d 0x2b2435840db89c6)) (q (w 0x8cc02e82d91672 0x14f45d9811e80bb 0x7940c684fb0042 0x36c43e411f9112) (w 0x18745d9840b0eaa 0x840c688890a7a 0x17443440db89f6 0x81c5b0853d01b6))) (q (q (w 0x20540f2811f0c3a 0x13ec0c6808b10e6 0x66c010888900fe 0x29cc6984045808a) (w 0x243432b81d3192a 0xb3416a83d90c22 0x10f42c1807b05a2 0x16d454485af08fe)) (q (w 0xc140dc850702ba 0xd5c20388690e76 0x327c43e405d81a6 0x20ec18985b900ba) (w 0x1cec137884d0082 0x1744e68d7280bb 0x213438686e71112 0x176010873b04de)))))) (q (q (q (q (q (w 0x5e203fc5130a35 0xf6427888150c3a 0x4241ab888910d2 0x3743f6888900ba) (w 0x84022808510ba 0x17606e87ed1922 0x141433888ed0b55 0xad423c88ff029e)) (q (w 0x21f41f286c5090e 0x1cec373831313ee 0x16e424f80210e1a 0x115a045c8890c1e) (w 0x48407640db860e 0x196c32c81dd053a 0x183c2dc85d7121a 0x6444483d91112))) (q (q (w 0x22c41d80db10d2 0x2d1442689211112 0x1cec182892f00ba 0x84042885d01ba) (w 0x5ec1db408b808a 0x26e400686870b62 0x11e439488ff0696 0x12f2006cb450e76)) (q (w 0x844e4831f053a 0x21a41ec861b09ea 0x3dc28a40db9112 0x202c44e80271512) (w 0x6a446f83cb0936 0x20ec22b823d092a 0x22c315800d01b6 0x213402e8101093e)))) (q (q (q (w 0x1cec182892f1242 0x84042885d168a 0x1642045c04501ba 0x16ac1f381a70e6a) (w 0x142c17c8645163e 0x11e447f834b048e 0x11439d80dd0042 0x3b606c876081b7)) (q (w 0x25ac0368c390a46 0x1b9c18989f702ea 0xe8c21e40f78e1a 0x2274007810d046a) (w 0x237405c857b0376 0x1cec27f870510be 0xbc208fc5cf019a 0x8421d82f90d1a))) (q (q (w 0x164425985b0824f 0xe6423f80ff024e 0xc1401088dd0736 0x47c23d80450e76) (w 0x101c00c80f71076 0x248442688890b72 0x2d1439d8305125e 0x21cc06d886900ba)) (q (w 0x217406e808b1206 0x660228021010a 0x21f427f849109f1 0x174189805113ee) (w 0x22c4398b45109a 0x217400c89cd1112 0x3740228021010a 0x115c19588de80a3))))) (q (q (q (q (w 0xc1400c80511076 0x84042885d01ba 0x2d244524019808a 0x213438681c30a4a) (w 0x20ec32d839110c2 0x3742dc81d512f6 0x2b940f2808510ba 0x843738b6109ea)) (q (w 0x2054444861d00ba 0xa3a028c0450032 0x38c2d1883b0cae 0x11ac43e8565090a) (w 0x102c23c85bf0c52 0x794042885d0212 0x205430e802115ca 0x13d444480450032))) (q (q (w 0x21a2028c05100ba 0x17427a8051069a 0x1464448019102a 0x1f343388ccf0d55) (w 0x20ea045c88903ca 0x26944bf808b0732 0x1cec23c8b1f034e 0x6440a88890212)) (q (w 0x21442e805110e6 0x21f2045c0450042 0x1a9c39a86710df2 0x8cc32b83d305ae) (w 0x21a431b897b121a 0x42439d85b90116 0x6440a81e500ba 0x14443989031112)))) (q (q (q (w 0x114010808510ba 0x20c083408b81ba 0x8cc170803903ca 0x3f2041c8890c3a) (w 0x115c2f983cb13de 0x97c10e80831076 0x106c1b688690072 0x14448188730116)) (q (w 0x42440a81e50c3a 0x1cec02e81010032 0x114042885d01ba 0x24ba00cc0211112) (w 0x2c7a022c73b060a 0x14639d81b314e2 0x1a3202ec4f50765 0x31fc46e4083859e))) (q (q (w 0x36e45e80208117 0x13c31a845b04cd 0xf406d888910d2 0x5c0b740dd8042) (w 0xc940958b0103be 0x16e43f683490646 0x845e280030dce 0x38e185888909da)) (q (w 0x1e1c2dd878100c5 0x77c1b98125002e 0x24cc0958b010512 0xd2419181850806) (w 0x38c3f6887d10d2 0x6401e86e701ba 0x13b40108bc50006 0x2b32031c30b1112))))))))) (q (q (q (q (q (q (q (q (w 0x24b40b1884d0e1a 0xabc03082730c12 0x6442e8389056e 0xf641ce89cb0006) (w 0x13b4010827d03a6 0x222206ec1011112 0x1d1456640e3996a 0x307c0c2801706e6)) (q (w 0x1d1c13987870fda 0x217406e8389055e 0x74c0ef80e30cae 0x272c13e839d16d2) (w 0xc2c5e2806307b2 0xf440d84ed1112 0x2172031c0190042 0x1c3426040dd9522))) (q (q (w 0x3de00c80210e12 0x77c0bb84890f31 0x3dc10f83250d8a 0x61c2dc860f027e) (w 0x20ec4f5812b1602 0x37442e87ed037a 0xf427686e71112 0x42603180190042)) (q (w 0x19cc26485650a65 0x21f420385c30e0a 0x30a409580f70906 0x307c67a8919130a) (w 0x145c41d87ed01c6 0x272c1ce8b6901ba 0x424205861b07b2 0xf400c881b00c6)))) (q (q (q (w 0x205427680211112 0x21a40c7882a80c7 0x357c1c1884c81bb 0x6401081bd146e) (w 0x87419886c90312 0xe041028c1518fe 0x1fb4434882b0c6a 0x37600c80dd10ba)) (q (w 0x4264448a7d1055 0x72c0308053112d 0x357c06382b7055e 0x272c1c082050cae) (w 0x42442e882b01c6 0x222440d80dd0816 0xf403188150032 0x269a031c8730042))) (q (q (w 0xa841c440c78702 0x31c4158aab0722 0x32f443e40dd8032 0x9c3dd85ab0af6) (w 0x1cec23c850b0696 0x20ec00c80c71056 0x21d415040e381ba 0x4261858889178a)) (q (w 0x16bc2da82ab17d9 0x42453881b3021a 0x124427f84070e76 0x47e4fb887c8213) (w 0x1fb441d830b0212 0xfd421e41099056 0x154c23a8a20824b 0x1eec47941278e76))))) (q (q (q (q (w 0x13fc09383f5024a 0x42408f862b0032 0x37441d830b01c6 0x64063882b0fda) (w 0x9a434f82b081bb 0x1ac059800f03f2 0x1ec16882cd122a 0x16bc2da817b08fe)) (q (w 0x6e406980cf021a 0xa9c39d80dd0a1a 0x84042885d102a 0x19fc473406b8032) (w 0xb544d540cf8cc6 0x840bd859f076e 0x2dc06440dd8032 0xaec3ec82e8816f))) (q (q (w 0xdd43bb84fd1906 0x18740f486c10032 0x22240f483251112 0x3263f6806b10d2) (w 0x38e4448cc100d5 0x1ac0718391064d 0x14606480511112 0x31a064c06111b9)) (q (w 0x31c41540e38032 0x14600c8051018f 0xe44d680d904c1 0x1b9c00c807316fe) (w 0x1ce444861d0042 0x16d42a681cd0a69 0x93c444892d08fe 0x6e4286810d00d6)))) (q (q (q (w 0xc9c00c873b00a2 0x1ac02889f51112 0x26d402a85d08213 0x1434035824f0212) (w 0x15639d80510372 0x177433888bb04b1 0x1534013843d0d56 0x43402a835708f2)) (q (w 0x93c00c82a70e76 0x1440dc850d00d6 0x154482805080ab 0x15606d80518122) (w 0xbdc49686e31261 0x74c426881500d7 0x20ec455893306ce 0x20ac00c80550132))) (q (q (w 0x30a41ab88688133 0x187402a81e901b7 0x194c43e41099112 0x21a454b88571076) (w 0x7a40848c290a72 0x26430e80551056 0x19c44d540999112 0x6443880988213)) (q (w 0x2cbc395409980aa 0x1d1c0bf89fd0f7e 0x1aec244883b114a 0x129c55581f303be) (w 0x2054614835d141e 0x21a460f861b07b2 0x222429f85471056 0x13d402a80210dce)))))) (q (q (q (q (q (w 0x21a2086c0990fda 0x13d4444810d1386 0x2292086c0990fda 0x175405386c50e12) (w 0x22ac619813d0942 0x222465b81f303be 0x14fc27a80210dce 0x47a053c30b0a8e)) (q (w 0xc2c053860f0b7e 0x1fb44448aab1076 0x11e44d086570132 0x29e02a873b0032) (w 0x20540538ac50361 0x6402a810d1056 0x1eec5508146814f 0x11e440a89a1004e))) (q (q (w 0x6408680a70e76 0x280c13140a780aa 0x29c44480551056 0x195c0b68836814f) (w 0x186c61481d3063e 0x29c1c0888910d2 0x23fa086c0550032 0x43440a896905aa)) (q (w 0x47e02a8019014e 0x962092c4f51385 0x1abc35586290ce2 0x38418b82fe824f) (w 0x2a8443e40e193ee 0x49c3dd80e1004e 0xed423c883b02fe 0x2dcc08682a70e76)))) (q (q (q (w 0x643f684f515ca 0x93c053809900aa 0x266444811f0c3a 0x264053c05110e5) (w 0x26402288148133 0x84028803d10ba 0x121c2448b20808b 0x30a425381df03e6)) (q (w 0xd2c434861b07b2 0xeda070c6570896 0x16c416a87bb0afe 0x21a423c88ff0696) (w 0x222429c80e1196a 0x13d40d986770042 0x1cec1538b070fda 0x43600c80990712))) (q (q (w 0x18d42da847114a9 0x21f4434850508f2 0x46a08fcb91024a 0x32d4496886900c2) (w 0x13d408f80e1021a 0x1cec40a8b070fda 0x114444882b054e 0x2640d980190712)) (q (w 0x84028803d10ba 0x187400c822e808b 0x21a2070c88903d2 0x1e4c01984011576) (w 0x2c5c55a8b830cd2 0xddc41d837f1486 0x641c4884d0e76 0x1b9c57280990366))))) (q (q (q (q (w 0x1fb427a80510042 0xce44480450c3a 0x4364a082871abd 0x20ec03e8a5f0d82) (w 0xe4411d882b125a 0x2b9401980e1054e 0x14401e87ed09ea 0x11430e80210dce)) (q (w 0x26400c83891112 0x14661488688067 0x20ac0f4861d01b5 0x114019801910e2) (w 0x11e402840db9112 0x9c06e85a5085e 0x20ac0f480db04aa 0xa9c39d88710232))) (q (q (w 0x187412780990032 0x1c440198889008a 0x15404c80190712 0x14b43814033814e) (w 0x1463398762808b 0x156444825d0065 0x22240198a0300c5 0x1fb4636849f1076)) (q (w 0x2f8c2db87808133 0x8741118c0111de 0x2a8c587810c814f 0x20b44348629014e) (w 0x4ac5808ac700e6 0xc43e83890476 0x18745728019054e 0x13b4070882b030a)))) (q (q (q (w 0xcc03186e71112 0x1ce010849f007a 0xdfc13881af10d1 0x21f404c8073109a) (w 0x1b9c44484ed0c3a 0x18c010883b0006 0x1d92039c033093e 0xcdc0748339174e)) (q (w 0x2134496807d1802 0xc57287850492 0x1b9c276854302ca 0x127c031861d0042) (w 0x94204cc8890066 0x242423284030c52 0x1a1442088690216 0x21f404c89c1031a))) (q (q (w 0x84276883b0006 0x2224019806300e6 0x21fc6364073893e 0x2374030888f10d2) (w 0xcc24f80630356 0x6415380731112 0x8456e80328133 0x1160228d5e814f)) (q (w 0x26b450681d91639 0xccc022886909de 0x2134589861d15ca 0x1fb4070882b0722) (w 0x18c0398099007a 0x222401984ed093e 0xca022c0210dce 0x1e9206dc021128e))))))) (q (q (q (q (q (q (w 0x2c0456389ad00a2 0x1d3406d89790256 0x1142dc81c31692 0xe44426870d1626) (w 0x187404c87ed15ca 0xcc276849f00c6 0xccc01086e71112 0x25cc48f404580e6)) (q (w 0xfe41ec8cb50826 0x159454384d310d2 0x29c391872510fa 0xe44426870d1516) (w 0x65410586c70d9a 0x1b9c27680190fda 0x11402a882b0042 0xcc24f80630c3a))) (q (q (w 0x3aa028c0731112 0x21f42b2856b01aa 0x21a42cc81050906 0x27040c68ae309c6) (w 0x1e14039833300a2 0x18740228ae50a86 0xcc276849f00c6 0x217444480210dce)) (q (w 0xf6010849f007a 0x21ca022c7ed0b16 0x228405b4051807a 0x328a02ac019102a) (w 0xfe42ec86b91676 0x134c30d85bd0382 0x3642b288691312 0x6bc2b3876901aa)))) (q (q (q (w 0x13ac51b896b08e6 0x1c0402a884d0e1a 0x124427d86e7007a 0xc2c5e2800310fa) (w 0x38c41580210066 0x11444480511076 0x8ec46880b680ab 0x18e00c82f70712)) (q (w 0x5d4078856701d9 0xf4019802112d6 0x2132039c8890b72 0x205402a807300c6) (w 0xc2c5e280030dce 0x38c41580210066 0x11444480511076 0x32bc1e3808080ab))) (q (q (w 0x15430e81e9023a 0x38c415830b178a 0x1b9c27d80511076 0x11401980211112) (w 0xcc2b3802080ab 0xcc27d89ea80c7 0x2060888bc480e7 0x6000802d1595)) (q (w 0x1c8a016c44b032d 0xb43d080998ce6 0x16e430785590a3a 0x213438686e700e6) (w 0x20ac01088150722 0x15401e88730196 0x335a016c0451112 0x15642eb86b5014a))))) (q (q (q (q (w 0xc942dc860f02ee 0x197c3eb8005130a 0x1f143bd87950e4a 0xccc3a084350f3e) (w 0xc345e2870d05ee 0x18c4448391109a 0xf443980cb1056 0xcc02284fb102a)) (q (w 0x6402a80210dce 0x186c4dc8868800b 0x32415b40638c1e 0x112448681d3014b) (w 0xbdc44483890cae 0x3e46a640a78032 0x165c43485650de6 0x175c0e9844107ae))) (q (q (w 0x1c1400280a712f6 0x21cc016894710fa 0x213438684fb007a 0xcc01080630722) (w 0x15440a80730b72 0x1cc04c8889008a 0x20541c8884d0e1a 0x8402280550dce)) (q (w 0x165400086b8800b 0x18ec2998ba30ad6 0x16ec38487670bb2 0xf42a587a10f6e) (w 0x18742b68c3509f6 0x2224010803303d2 0x11437383330ace 0x20ac00280210066)))) (q (q (q (w 0x15401e88730196 0x23f45a087228003 0x8404486e7127e 0xcc444861d09f6) (w 0x1af407b88c0805b 0x2e1401640559112 0x437383b900aa 0x32c415802103d2)) (q (w 0x1874022803d10e6 0x1062016c889000a 0x1e44434803907ae 0x165c208856510fa) (w 0xcc27d80210eda 0x222430e803d10e6 0x18c2b3802c80c7 0x840f480010dce))) (q (q (w 0xf443980cb1056 0xcc4448005008a 0x1d240408746805b 0x2e8c11282210ec6) (w 0x24fc3e386730bf2 0xcc00c802100aa 0x222457785b9186a 0x2bbc48684490ace)) (q (w 0x7a40008089005a 0x32c41580050c3a 0x222437384fb10e6 0xee401e80330042) (w 0x1062000c091008a 0xb6589800593f2 0x6443980c710b9 0x2efc3bb4045807a)))))) (q (q (q (q (q (w 0x112c2ce4055887e 0x14f400c87c7123e 0x13ec000818d0042 0x115404740638066) (w 0xe044818a6c80e7 0x20601e80191056 0x15142eb84410b39 0x874498406380c6)) (q (w 0x226015862b04d6 0x1b14617870900c5 0x1b9c04485b90c1e 0x74c0858a03102a) (w 0x14f464487610e8e 0xc940ef8007007a 0x364444830b178a 0x63427d8021020a))) (q (q (w 0x205417b80010066 0x222400c883b1406 0x4a003c0450fda 0x84003803d988e) (w 0x1e02280010066 0x84019833f0025 0x84003803d0002 0x1e02280010066)) (q (w 0x74c035403393ea 0x4fc1b38267109a 0x205400c80210002 0x215c01980071076) (w 0x6642e883b0066 0x3d4059890f1a59 0xe4419388148067 0x20402088890002)))) (q (q (q (w 0x14404880070032 0x404280208003 0x28ca003c5d30003 0xea467c84050b0e) (w 0x180439980770612 0x1c5449588430c06 0x188c09186fb0532 0x1a9a00cc0010b8a)) (q (w 0x188c67082a7058e 0x23da010c0010e76 0x17143118123126a 0x213201ec0010df6) (w 0x188c09187571882 0x3bc27c40458c4a 0xfbc38782370962 0x8342f587d518fa))) (q (q (w 0x171436e86271316 0x1c0402240518002 0x20ec2e2800310fa 0x188c42940458002) (w 0x347c51040638002 0x17ac01383d3096a 0x1b74311873b1092 0x1fdc00080390b8a)) (q (w 0x7fc434836d102a 0x40808051008a 0x1145a68000808b 0x20ac08080510032) (w 0x14644c8000808b 0x14442e8abf0195 0x2022c82b008a 0xe5c1c7406b9172))))) (q (q (q (q (w 0x1a43014081811a 0x338414c8a310246 0x1bec2e286dd0c46 0x2bd400040698002) (w 0x2263ab884c810b 0xb8a022c0450139 0x28ba047c0011372 0x436e80918926)) (q (w 0x1014059832e8133 0x436e88b919c2 0x29e3438292813b 0x2063c6dd0001) (w 0xfac00040c98c66 0x36e1f4800081b3 0x206ec6df0001 0x18c400040e1841a))) (q (q (w 0x3a6670800081c7 0x2075c63f0001 0x17bc00040ed8b92 0x3c62f6800081df) (w 0x207bc5e70001 0xfc400040f98bca 0x4361f780008217 0x2088c6670001)) (q (w 0x18bc000411987da 0x47e2f18000823b 0x2092c2030001 0x7f40004127842e) (w 0x4f62f580008257 0x209fc6610001 0x231c00041479152 0x58e4dd8000829f)))) (q (q (q (w 0x20b2c98b0001 0x257c000416d93c2 0x5d6316800082df 0x20bbc77f0001) (w 0x24dc00041798ac6 0x61e622800082ff 0x2023c0470001 0x277c00041899876)) (q (w 0x6564a48000831f 0x20cbcca10001 0x32ec000419b9972 0x6a64628000834f) (w 0x20d7cce70001 0x8fc00041b7954a 0x70617280008377 0x20e1c63d0001))) (q (q (w 0x320400041138226 0x4a609480008397 0x20e6c4d10001 0x64c00041d98862) (w 0x776003851e8327 0x20efc27f0001 0xeac00041cf839e 0x796107800083c7)) (q (w 0x20f4c8490001 0x190400041ef90f6 0x7ce311800083e3 0x20fcc7d30001) (w 0x1f5400041fb90c6 0x1e003801483fb 0x200ac82f0001 0x171400041ff8fea)))))))) (q (q (q (q (q (w 0x8162bb80008407 0x2103c93d0001 0x2774000420d949a 0x84e5408000841f) (w 0x210bc9810001 0x1b54000421f8efa 0x88e4b680008443 0x2114c9010001)) (q (w 0x21c00041c7838e 0x8be2aa8000810f 0x2119c5710001 0x2c3400042359466) (w 0x91e4028000847f 0x2124c44f0001 0x28e400040318062 0x9461fb80008497))) (q (q (w 0x212ac7e70001 0x2fc000425d8ff2 0x8461088000817f 0x212fc49d0001) (w 0x23d4000426185c6 0x9be3ed800084cf 0x2100c2010001 0x128c00042718cda)) (q (w 0x9de3e5800084e7 0x213cc7eb0001 0x17a400042098412 0x9fe59e800084fb) (w 0x20b4c1690001 0x170400042878e4e 0x85610a80008513 0x2147c8790001)))) (q (q (q (w 0x534000429d8ee2 0xa861bd8000829b 0x2155c8e10001 0x131400042ad9462) (w 0xae641a8000856b 0x215dc7ab0001 0x108400042bd85fa 0xb062238000857f)) (q (w 0x2146c28d0001 0x105c00041a38346 0xb1e2d680008587 0x2166c6d90001) (w 0x48c00042d1931e 0xb5e44f80008247 0x216dc40d0001 0x2c14000407180e2))) (q (q (w 0x65fb800085c3 0x31c15f825f18b5 0x27644c342bf83e6 0x43a171c5f30406) (w 0x9144d288dd0612 0x3c02b806f05c6 0x49c09e424583e6 0x29a171c0c70216)) (q (w 0x90c40981d100c6 0x27b45a28245024a 0x99c10682030fda 0xb8c062886903e6) (w 0x31c0f98123057e 0x83440a80cb0406 0xa4a053c0451056 0x18c11a86870122))))) (q (q (q (q (w 0x494121881303a2 0x7cc2f98203018e 0x31044a6406380a2 0x984668881505ae) (w 0x48c15f806305c6 0x80c06381f300a2 0x11441580a710ba 0xe40c28004808b)) (q (w 0x21a440a836d0c42 0x841e9883b0fda 0xab410880f903a6 0x31c0f9806b01d2) (w 0x4ca002c3b90406 0x78c36d406386fa 0x28443e884d0e02 0x11410180c70006))) (q (q (w 0xdc419140918926 0x21346208960814f 0xc43e87010eae 0x7cc1018123018e) (w 0x78e388884c830b 0x614142835d06ca 0x1602280051076 0x59413482371215)) (q (w 0x596182820303e6 0x101403d82410c09 0xaf444041858afe 0x7cc09180e919be) (w 0x2134106c203018e 0x30c380806b138a 0xc43e85030922 0x234c0b288148007)))) (q (q (w 0x8d409e809106e2 0x1141858203018e 0xdc4482409183e6 0x74c001830b0642) (w 0xe02280030122 0x2d1a048c83b0042 0x16bc23f8693030a 0x9c51080b302ba)) (w 0x7cc39d81e9046a 0x143410180c7093e 0xb2c1fd0372 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,124806784991399),(1,64382421026812024261976119),(2,7859182270194111209574),(3,3579055706600542281753),(6,60755643694092017726177376),(9,5608382208890720657437),(10,1099008064940703846),(11,172883881101906699988429178998710203547673),(12,7859182270195184943206),(14,8560190076241860485289),(16,959372830347886636),(19,15906611296),(20,108312969625746),(22,95043462200150741267244620136197515905134533793751048),(23,5704785945),(24,73750525987951456603668508),(25,968391030155190374),(26,3578997139462407987212),(29,116561118920801),(30,959375580737618016),(31,106111328157724),(32,106115154387097),(34,14295023668),(35,936859236700594309),(37,905329640255725705),(38,1153027620096704556),(40,12147540012),(42,31133086810818989466583065),(44,4685738737339830870029),(45,4990047234985534171455083749498965),(46,70122383470058210811371545),(47,116560312934465),(48,79724055724060),(49,8080543201827068682268),(50,507614962566603453970093580332),(51,954873082366599253),(52,527422909741924245409515708460),(53,117111478075436),(54,571990141984677923),(55,918811848412078109),(56,70126036420842893163659396),(57,114912388030561),(60,9445638276685834993760),(63,5192841617441486909363619796009056),(64,7121253944505909223453),(65,1076488965278654567),(66,12617949337),(67,990909030104375449),(68,74357498213465674367156279),(69,8560194579841487806628),(70,106115489800318),(71,1098984424232788070),(72,64382421157430708784644140),(73,1044928033423917201),(75,130306959982688),(76,1108009767845667003),(77,77380034168492422027870305),(78,7896165830883900440620),(80,38386973706857394091696156),(82,584366036150295922824695873564),(83,29140413947933),(84,972865490711109768),(85,31435871735624143372337174),(86,102265856516151),(87,10268860444),(90,12147908636),(91,14295515164),(93,10268745756),(94,99517144965165),(95,12282306723),(99,2007253),(100,15638012073),(101,14295670812),(103,1153050708565344300),(104,65289927228433716745543816),(105,995401631863611488),(107,8560081976654650449964),(108,14295834821),(109,13758963909),(110,2007221),(111,4362510361),(112,12148088997),(113,1908905),(114,12952444979),(115,16321753078515690612342788),(116,1941548),(117,127558516908076),(118,1859747),(119,129757942939812),(120,1099008066618687652),(121,64685390486616310069526654),(123,1099008067021586596),(124,1099008067021586628),(126,1108003168359596184),(127,633890590004517199761728847968),(129,12482682925),(132,9445795929611163263020),(133,14295801989),(134,14295867589),(135,6493974569610130817120),(136,1941709),(137,73753182904654543158083784),(138,9445633791780254515337),(140,13490495621),(141,905316444572622988),(142,1908937),(143,16443580581),(144,32039338390617948640468996),(145,127558517170381),(146,12148056227),(147,12148056197),(148,117111478624300),(149,11342749859),(150,30240126869509),(151,120406926319644),(152,66499000622006984117682204),(153,986391685037711405),(154,9224353924940186279980),(155,117651435364375),(156,864795044786577437),(157,116561655931021),(158,1099005867595432100),(159,1941739),(160,7121294492298537394231),(161,12952444964),(162,8117522257818525302825),(163,7416383844085530689580),(164,88521089064988),(165,463903200232415267),(166,1153049061714428000),(167,11342512172),(168,14228324417),(169,3772768372338461291498327674961945),(170,12953510014),(171,116558501240897),(172,633892403430054540360008073244),(173,606660744880379228238746411061),(174,77379370009135226016702560),(175,12953509946),(176,106111328632904),(177,1130533262332338340),(178,7859182260298573463648),(180,905329639316201516),(181,7120875587156192862236),(182,12617949353),(183,1126035162545168594),(184,9224362949183414722711),(185,32439284441117),(186,127556503502892),(187,7416163130862968692761),(188,134155586871497),(191,633899053149418373406682259500),(192,14361993284),(193,12913288357932669026327),(195,11342749842),(196,12617949347),(199,1099002567651000461),(200,60755016410209124541104156),(201,140753461944521),(202,1058449278337572908),(203,1941722),(204,869264004160749608),(205,8707849607119121973380),(206,7416352310089361440864),(207,106113677910044),(208,436895896656183325),(209,135255702159462),(210,100613770190901),(211,106115020169382),(212,792726454291021926),(213,106113677860892),(214,88520954478620),(215,120960709206217),(216,106115556130860),(217,106113677393948),(219,73753035303672658330419332),(220,106113677860960),(221,972894631460675782),(222,436895895783710745),(224,129757942816931),(225,846763600760578092),(226,584360897698986167643012915244),(227,9003069556699111424102),(228,547234787291398049216582590560),(229,117111478722729),(230,13154721836),(231,99517614858376),(234,463901001209159705),(236,1099008064605159587),(238,2007092),(239,140751448383532),(241,106115489333306),(242,129755862343813),(244,134156257624166),(245,7416460408577932116064),(247,900823290909343788),(248,1098998169000501292),(249,1908838),(250,8560109002101779136615),(251,819703516531785753),(252,118210990227558),(253,7933005275287042408550),(254,117111478583398),(255,12617949348),(256,11074297900),(257,1859686),(258,1099008062793220198),(259,1071974920156921958),(260,16577273900),(261,1098984424098439212),(262,74356797088572635792326700),(263,124259109773476),(264,134151760822316),(265,900820542130643046),(266,11074052140),(267,134156191072452),(268,6641584561993418833965),(269,12953043002),(271,117111478624409),(272,1044931881915850885),(273,99517145047084),(276,7822234731705277816934),(277,3800277004653141557252),(278,1067474621144481888),(279,134156190654633),(280,8191322758109136601190),(281,140753260642406),(282,1044959372995371172),(283,92919941062758),(284,905332388095271008),(285,869297541882413084),(286,100616656707686),(287,1017930627264356516),(289,100616522457190),(291,120410819076192),(292,9445831974905823641805),(293,129756667912294),(294,819750800901554279),(296,905323042716328089),(297,959366231331708969),(298,117111478624419),(299,9224480056518695936215),(300,100066833317991),(301,4706034071859358017217975279681561),(302,134153573269606),(303,1098988822144786534),(304,1098988272523485286),(305,106106496393245),(306,117654254428189),(307,12953493548),(310,7416352316139158839398),(311,120952051105864),(312,1044952225296973868),(313,1153055660999024742),(314,4685936897922592776233),(315,1062973771168653356),(316,1153051260469248096),(318,1062957275541192748),(319,12148056108),(320,96218744381484),(321,56826413392393993112879148),(322,12214304821),(323,990912329042010313),(324,11342749740),(325,129205167022124),(326,900820542130692198),(327,8560081979954259320968),(328,41542817240925223814482966378243792924),(329,1053944579064422445),(331,1067469668442710045),(332,16040050790),(333,959366237774872641),(334,1126035160867184803),(336,1044952224692903980),(337,106115557187628),(339,12953460780),(340,10872889372),(341,135251675652198),(342,134151425277996),(343,8707709976289287110700),(344,8707655929794820931628),(345,8707709976289286914092),(346,106115422920873),(347,8707709976288884260908),(348,134156190556324),(349,1153051260939149481),(352,70125113998060367526019168),(353,9003074081740624535596),(354,116556755902524),(355,574469165407681138598492291168),(356,7859128167069359874073),(357,71939794175218854493814921),(358,14295834720),(360,972894631594926176),(365,117111478722604),(366,9445804952206466400352),(368,15234908292),(374,106114751643692),(375,77378668843675153561550892),(379,106114751733804),(381,11879653420),(391,32988905938979),(394,106115153436701),(397,1360467971391342600104274465262375585578090500),(410,3837386676579804274711),(417,7859182270743933575213),(418,9445701342474787602528),(419,74355689883053414450143249),(421,1062960025931423840),(425,12684025909),(427,990902431893364832),(437,4362575925),(438,13422501913),(446,106115557187612),(448,106115557138476),(449,1126002722118926364),(450,15906480172),(451,106115557138460),(452,106115556016156),(453,102266795630643),(459,12953542782),(463,12953444478),(466,70125556787483128968052839),(467,12550856830),(472,869295336953585705),(475,837769597927276671),(477,968391031161602144),(481,42540367076656659825509152104693678176),(487,11073396786),(513,118210990497894),(515,13423403111),(516,14362927207),(520,572010485164728400),(527,32988905971717),(535,8191327260608715497568),(537,98960409075741),(545,35737685008413),(555,106115490046048),(556,77379370009135778993520736),(572,14027399264),(574,391843407506751513),(575,14026940512),(576,941364485729419361),(582,74054639456641084067463223),(588,131400095686697),(589,8707908144020015472736),(598,77380070989909778316116064),(603,4362526773),(604,9003002018649834406021),(613,869287645271605344),(615,9076770979995400216723),(619,968384432145981542),(622,65289927250955012343316576),(623,609136625364764877852272533606),(624,9445804940662265593952),(633,414377899861417989),(638,40134926139417),(639,119311441764448),(642,119311441666144),(643,119311441272928),(648,119310501748832),(651,977397680794959969),(656,7895891080516546781208),(658,409875950307074077),(663,1108019663920160987),(669,954846689859543064),(679,8781555508725532311654),(680,121510733455388),(683,100061397032985),(686,121510262743069),(688,995415378645057565),(695,5192886188118604524571224812871777),(701,122610245099616),(702,122610244370528),(703,122610244640864),(704,122609975935072),(705,122609976205408),(707,122610245099646),(711,1004420375252033633),(713,141300130111585),(724,9445723868168969199712),(725,9445732885817342951520),(727,9445732885817342558304),(728,9445732885816805687392),(751,1153050711652548704),(761,16577388646),(762,91817744228407),(768,9076870068534930620518),(769,9076870068534930358374),(771,9076843043636752203878),(772,3691421718),(788,15638012006),(789,15637749862),(818,2109588498291613503518512035078148),(821,584378427639960483573290598444),(823,9076622335366153789543),(829,4990005136562566303965972349493277),(832,16040943742),(833,77379960377012525682901136),(836,16040452222),(838,1076488965479981159),(839,954832944353353757),(840,75566866754952920877817958),(890,16577388670),(891,38385571713769896350449668),(893,16576921702),(894,16577650814),(896,16577650790),(899,127556637810790),(905,16846119038),(906,17248559230),(916,905329638778912864),(918,7933005275836261277832),(921,9445859000902036996222),(923,141300197212256),(924,1004398384079945824),(925,17248559200),(929,216056316706820),(931,218255339962372),(932,217706389553168),(935,4021858630813608386568),(937,869298093518168160),(939,74357498213433237096063031),(943,56628808704041),(948,61026586763311),(954,9076897086833690108051),(962,50583441154067),(965,7896026217644439642164),(966,116012168577221),(973,584362711161498060632718368812),(977,463922444504809545),(989,15906586668),(992,100067035111527),(993,986391133604241540),(996,1103509465343508582),(998,60480052191273),(1012,116558433886297),(1016,134701919838310),(1019,13422633001),(1021,477901376799903096890481385476),(1023,954878033189175392),(1025,9224480056517621735526),(1031,131407344033895),(1033,1071984266945257574),(1038,1098981125563645996),(1041,756640475553046560),(1048,10779734354278186541230661527931663916847421603844),(1057,16845996158),(1058,12953460862),(1068,756637726304256045),(1069,609131789255712062669834346549),(1071,9076798001594171441248),(1072,869295345543938076),(1075,8781695138458540515430),(1079,4787228078621724427730910991917100),(1082,58337570342590426596450308),(1090,8117522257819062239384),(1093,5192876284598032018641036549873760),(1096,2109588501919055090187249205354521),(1097,117657945514073),(1107,70125113921492577663877265),(1109,4026982453),(1119,4027015221),(1121,1044928033423827089),(1125,56628540227625),(1126,77379960187837152077578284),(1128,56826413396897592673140780),(1129,270245118056177705),(1131,70125409069397757016703121),(1134,12953510032),(1137,117661167190105),(1144,14832812117),(1147,1053954471447281760),(1148,968391031162069145),(1151,1071967225186164832),(1154,14295441436),(1156,53332018757661),(1164,47834460618777),(1165,5839167556),(1168,102258675392541),(1172,1107986124452839568),(1173,12953190526),(1174,12953542800),(1176,3691421734),(1177,3691421732),(1180,73752592536779440232890396),(1185,3959857197),(1186,29140078370845),(1189,98960409075757),(1192,105557210341421),(1202,4848075321335953589904890414702695),(1207,571990141984718890),(1212,25993897523213369436422148),(1215,12953460894),(1217,11879653534),(1222,591806674035692040015498543148),(1230,8191327264458147430550),(1234,106114550341728),(1236,32439150157865),(1238,40134926082070),(1239,128655344099495),(1240,531457195314110505),(1241,98960140623917),(1243,12214247475),(1244,905329640255856742),(1247,382846103252631577),(1248,3579051196402905620505),(1250,65289927305007551975219255),(1260,118209782268051),(1261,31435318265738591692202009),(1266,436884902009765917),(1267,4026966035),(1270,436889298781052953),(1275,47832447205401),(1277,1115663763749165848855449471942660),(1282,16624427273292065200537604),(1290,30240126844950),(1296,633895425929192633554361434208),(1299,213857293451268),(1300,7895963138110584709160),(1309,4353827965997123420182),(1315,270246217769132073),(1317,8560284664479895593158),(1320,131400163344502),(1323,91817140215858),(1327,35665341045682191739256836),(1330,56628540252201),(1333,77379443782593027605930080),(1335,9224480056517621768355),(1336,121510329843740),(1339,414377898519330841),(1347,7933005281335362920566),(1355,6174728277),(1356,109961364119641),(1360,77379370009135229238321248),(1363,12215287927),(1365,869298094457823328),(1369,3136275280045185146885),(1371,53330676391965),(1372,572013784035156041),(1378,3959857181),(1379,436897545118228497),(1386,117659959025761),(1391,77379222417164391754752096),(1392,99516675145756),(1393,436895898602283033),(1396,609121811521973575024938000392),(1400,761200156045508710),(1401,32988905971753),(1403,436896998315237401),(1406,75322452344857),(1408,53332421574741),(1417,572022030372134943),(1422,25692736069540179337207812),(1430,14228652184),(1432,382846103252623385),(1439,48384216547405),(1442,106115422920800),(1443,89070710702164),(1445,9076897086833690296378),(1449,4686026990258857091100),(1465,396339309143334929),(1469,974901),(1475,12147957788),(1477,436897544312922134),(1479,17248010336),(1480,50583374045209),(1485,1076460377775333538),(1488,255037713018363356992864854041),(1497,396339309344661509),(1500,4990007617582793082266803685818393),(1505,12483289211),(1508,257522661147534504764931063812),(1509,8560081976654180712580),(1523,4353854988144777797702),(1525,100066162573463),(1534,3800421132487614578713),(1553,436895897126084637),(1576,396356901530705925),(1599,8560194579840548241553),(1603,3800421132487614603289),(1613,463901001746030614),(1638,100067035119783),(1640,117112149655684),(1645,30240126902301),(1685,8781713156152967176329),(1687,5354813653491273922465216791248900),(1692,14295670946),(1694,292766414929240105),(1707,436884901003075613),(1711,12148031516),(1720,99516675203218),(1721,12148031641),(1728,35737685041193),(1732,53332153114653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xdc45a3812b10b1 0x2440b289050166 0x1441d830b0006 0x2172001c045093e) (w 0xc3f6800581be 0x12dc42e4091808a 0xe02280031076 0xf447b85df0809)) (q (w 0xf61018123171e 0x1f820b2c62113b5 0x58442e41858a42 0x58620587ed01be) (w 0x18040cb85870809 0x9cc421809b0e66 0x80c38a829903e6 0x31c0b0809b8df6))) (q (q (w 0x11406f885d0122 0x132c00c41618fda 0x11406f885d02c2 0x217200cc0910fda) (w 0x2640cb40919372 0x80c40a89a9109a 0x92c06f80910be6 0x2463f6801900d6)) (q (w 0x74c42683d30059 0x7cc156820d01f2 0x9dc3108039018e 0x205454c85f30406) (w 0x21a40638019011e 0x37c0488b7b01d2 0x71c21e402d808a 0x7cc09180990123)))) (q (q (q (w 0x20540b0c9a9109a 0x31c101808f005a 0x11418e80190be6 0x1fb402280df10ba) (w 0x5961fc8164805b 0x37c016802110b9 0x80c0b04021808a 0x23c40a831d0be6)) (q (w 0x8406380df10ba 0x863f680450032 0x217401081550031 0x663f6804501be) (w 0x8600c80330139 0xd0c0af402d8006 0xc2407f40338032 0xb2047c73b08fe))) (q (q (w 0x23a019c0030066 0x87c146407580ea 0x90c0d1408f8032 0x14bc11a843d0432) (w 0x3d424884cd0186 0x23c2f98019018e 0x2760f982030246 0x80c0f981230121)) (q (w 0x34f44268099018e 0xc74047885d102a 0x17cc019802d008a 0x1802001c2030006) (w 0xb610186071736 0x31c108806b00d1 0xf60f9803c8067 0xf2019c0030065))))) (q (q (q (q (w 0xce001803300d6 0xc7400c80811209 0xf60198003008a 0x48c30088430d21) (w 0x31c101829903e6 0x360440a821f0df6 0x6401e804510ba 0x862019c0330006)) (q (w 0x840194025804a 0x64281809c8043 0x101401281fc8033 0x7cc40986010032) (w 0x23c37d82030532 0xcc0108045063a 0x28a440440038006 0x207c4e288208033))) (q (q (w 0x96401802c8043 0x52016c2890409 0x80c314840309be 0x7cc08940338e02) (w 0x1161018003007b 0x80c01ec0330079 0x1a60168003086e 0x1dd4035c38b0649)) (q (w 0x3e40e982010052 0x2061018629002a 0x1f0c29b83950b1d 0x74c100806b0da6) (w 0x11416180150102 0x10dc10180690f16 0xa2463f892c802b 0xe2400981dc80d7)))) (q (q (q (w 0x1ac4d7408f86ba 0xadc157813b03f2 0x18ac14482f704fa 0xaba035c43b0006) (w 0x7e426f8ccd054e 0x24610186290806 0x1fb440a89c110d1 0xc098809110e6)) (q (w 0xada04cc06b0d8e 0x37e0ba809d8276 0x3fe0f982a7079e 0x48e1c58003011e) (w 0x57e2c481710999 0x24428b81230041 0x1b1c03580990043 0xc00a808f0d9a))) (q (q (w 0x48e48488728133 0x26bc3e4841d028d 0xf4c09d81230262 0xbdc13e82b7055e) (w 0x10ec001862b0512 0x2e2c09b883a8247 0x333408f8602826f 0x52415b898d0566)) (q (w 0x67c176858f0a6e 0x6409b8131028a 0x23c04c81850246 0x80c00a86c70d9a) (w 0x5600187e90876 0x1a43c580810089 0x10dc00a86c90d9e 0x15945e18720802b)))))) (q (q (q (q (q (w 0x80c12b40458a6e 0x285441d40818e02 0x7e4118821d01aa 0xc101862b0226) (w 0x204298882b007a 0xc21b8203092e 0x2061c98290807b 0x202047c3710025)) (q (w 0xc415808f06fa 0x2664908012811f 0x19c4007812f0089 0x80c43381e509ae) (w 0x2132022c62b092e 0x11428b883b138a 0x1b9c047882b0132 0x2b5401e86c9092e))) (q (q (w 0xc9201ec003002a 0x2054022c30b03c2 0x20ac04cc83b011f 0xe2200ac015007a) (w 0x5201ec35d0026 0x1c6c040401581d2 0x6f41ae80890006 0x1fb441d80e50646)) (q (w 0x20ac04c824f10e6 0x5456a870103e6 0x2faa00ac0030406 0x24428b899d072a) (w 0xe24001870100d6 0xbdc11d82b68103 0x1fea06ac3890512 0x6441d89b7025a)))) (q (q (q (w 0x2040c2878b01aa 0x157429385290dce 0x8200cc003002a 0x14a4380806900d6) (w 0x6400a855d0712 0x2e4443e40198006 0xc00c818510e6 0x3a00cc0150a72)) (q (w 0x3ea010c1e509ae 0x1a628b899d072a 0x123401240818006 0x7cc04084030042) (w 0x2b5438086e7103e 0x2640108080804b 0x14a42ae8063004a 0x2b5400a85270a56))) (q (q (w 0x20ea010c0030032 0x26431580258112 0x2b5438080211056 0x1a200cc2030032) (w 0x7cc426815b00c6 0xf4c074894304ba 0x29dc255887d03a6 0x21cc3f6883b1722)) (q (w 0x14a429380191056 0x1fa400a85390aba 0x68443940158006 0xa9c06f813103a6) (w 0x1ac048800303e6 0x6641587010546 0x1c0410181f30ead 0x92010c821103e))))) (q (q (q (q (w 0x96380820303e6 0x1a6151800301fd 0x642ae83830551 0x5400180250e36) (w 0x2bc40d4401995aa 0x308a035c62b0442 0xc0c496408186e2 0x204031808f00d6)) (q (w 0xc41588731076 0x213404080a080c7 0xc01088731076 0x18e56a80630043) (w 0x18c07480150032 0xb40194015802a 0x36c145843c8033 0xa2417b827d055e))) (q (q (w 0x64364813503f6 0xc2c03440198546 0x5400c883b1056 0x543dd8ad5004a) (w 0x56c28b885a8033 0x76c10280170d9a 0x24cc580862b03a6 0x20ac04088ab0132)) (q (w 0x6443987ed1076 0x5e00187e90e02 0x24b4498821d1185 0x20ac047862b004b) (w 0x8400b80191076 0x2b5400a81970032 0x3740b68032802b 0xf4c0b28814802f)))) (q (q (q (w 0x7a407c80e109be 0x21a406e820303e6 0x12ec0038387002e 0x21cc276883b0e02) (w 0x38410240178006 0x2c4014401981ba 0x7cc0f481c101f2 0x5c3f680dd0406)) (q (w 0x125c5a54017802a 0x80c0f981970eae 0x5c41d870101ba 0xea00acad5002a) (w 0xc59640178006 0x2172014c0150043 0x54014802d82ae 0x2b1c52f40158006))) (q (q (w 0x13b418586e7025a 0xa6452b82068053 0xce553882b0616 0x1802031c24f0331) (w 0x18c20584050532 0xcc31586fb0406 0x1a9a019c83b002a 0x7cc38a80e9054e)) (q (w 0x21142a740638532 0x36c07740698532 0x18c4d4821a80d7 0xcc00a882b102a) (w 0x1a406e809a8067 0x5c00ac033002a 0x18e1e980f08067 0x8a405882371ae1))))))) (q (q (q (q (q (q (w 0xcc00a80210006 0x14602880328113 0xcc0018b871659 0x355c42e4033802a) (w 0x22400a8051102a 0x27dc3f640158066 0x9c510850510fa 0x18ac39d84790696)) (q (w 0x4ac13640338616 0x13c05480bb001e 0x20ea028c1b30a22 0x54028882b0066) (w 0x1461b582c48067 0xcc044c82b10ba 0x674010408f8006 0x8600a808f0066))) (q (q (w 0x2812019c37d03dd 0x1824391807d0ed2 0x2d4c0f681db125a 0x20ec033807d9266) (w 0x2a9c41588730fda 0x5401080330006 0xce00a837d0ea6 0x1743ab8701104d)) (q (w 0x209440f87df1042 0x7ba02ec0030406 0xd94455408f8712 0x20ec426808f0123) (w 0xcc010862b00ba 0xedc0bd815880bb 0x2f2a047c7010556 0x5ec2d780af022e)))) (q (q (q (w 0x23c2028707076e 0x1d4c18280d30442 0x1740d9862b0e76 0x22401080150066) (w 0x2e3c1e140338006 0x17637d82030532 0xa645c782491085 0x17602e86c90406)) (q (w 0x5431580210066 0xa9c07486ae8043 0xb1a019c73b08f2 0x132047c1fb0016) (w 0x2944353404d8e76 0x7cc39d82a701d2 0x26e1ed891a8133 0x1c3423f892d1099))) (q (q (w 0xa9c07480990d5e 0x2a9c00a81f30e76 0x234c4d981e28133 0x20ec40a830b06a6) (w 0x8400a882b0132 0x172010c0030112 0x172034c1f300d2 0x54034409983e6)) (q (w 0x25c16e40698042 0x1fb414c8b8f0b52 0xc439885d005e 0xbc3f681ad0132) (w 0x84034887310ba 0xca010c003002a 0x21ba017c62b19b6 0x1fc409d83f30546))))) (q (q (q (q (w 0x3a40e680cf03de 0x80c39d817f029a 0xbdc144862b0006 0xc028885d005e) (w 0x20ec42e80e5014e 0x20ac0288021002a 0xcc42e402f8006 0x1a6314800300a2)) (q (w 0x291a047c629011d 0x20ec40a806906e2 0x25e07480de80d3 0x74c00181f3054e) (w 0xd4c4a283250133 0x217440a830b00d2 0x54028802f1076 0x8641580210006))) (q (q (w 0x11e40c9823311ed 0xa640f98b8f00ba 0x8600a8021005f 0x73a02ec38702d9) (w 0x341828071003e 0x80c315813d0006 0xb12006c0dd01c2 0x93c02e885d0062)) (q (w 0xc600180dd01c2 0xc4006829710b9 0x8400a80030032 0x660f982c0801b) (w 0x357a018c38703fd 0x602018c031024a 0x1a60018873011e 0x1fdc03880110cc9)))) (q (q (q (w 0x4f41e9806910d2 0x13d441d881501ba 0x3ac3f6800310e6 0x4ca034c1f30406) (w 0x10f40bb884d06f2 0x3740bc84790466 0x7cc10180eb1076 0x1fdc448408f8e76)) (q (w 0x49c007808f10d2 0x7cc0758069024a 0x13d441d88150406 0x1fb400188730062) (w 0x1d3c234844c80d3 0x48401b83d50a8e 0x16403686f704f6 0x1c34559896f069e))) (q (q (w 0x213449084f10626 0x645a288690fee 0x20ec40a800310e6 0x1a45c380dd0416) (w 0x3ac3478b868033 0x6442e8b2d03e6 0x540018203001a 0x3600a802f0042)) (q (w 0x16c43e8a5110cd 0x17cc101884d0e1a 0x21cc31486e7001a 0x5c001800d0722) (w 0x46410a80ee802b 0x860c380928033 0x250c192835d0131 0x20ac426830d117e)))))) (q (q (q (q (q (w 0x5c00a800d0722 0x23741098020802b 0xca00bc23d0c56 0x20ac42686291286) (w 0x5600a800d0722 0x26a419283890131 0x21341868017102a 0x3400a83911056)) (q (w 0x3418a882a802b 0x3400a8154802f 0xc0444015802e 0x60c51d4017802a) (w 0x5401d802e8043 0x3f200ac0170006 0x17cc11e826103f2 0xc4596401781ba))) (q (q (w 0x2172017c0150006 0x2e1c0174037858a 0x100c12d402f802a 0x21a443e84650c52) (w 0x6344e08b910b3a 0xc43984f50a86 0xb1c478814480b3 0xc4398b450e52)) (q (w 0x37412f8629102a 0x1fb400b881500b2 0x1b4051874680b7 0x2d141ae884d0dee) (w 0x2cc4083874908ae 0x2ba41a38ab305b2 0x16c43487f70072 0x1fb440a84f500b2)))) (q (q (q (w 0x17cc001826710e6 0x5e0018b2d002e 0xc00b81551659 0x5e017800d002a) (w 0x204c0e886510525 0x2c400781250486 0x99c06082030c52 0x2141bc88dd00ee)) (q (w 0x7cc1958070805f 0xc1018085005e 0xc016402f8182 0x204c0074003805e) (w 0x304058829903e6 0x3400a80170006 0xcac03184a68007 0x324144808a801b))) (q (q (w 0x5e12a80b6802b 0x207c403875f1041 0x1140f8402d8006 0x11f41378551016e) (w 0x20ec40a830b044e 0x31c20587ed1056 0xbe001801701b2 0x2dc0768201041d)) (q (w 0xbc41588150762 0x1aa00bc0cb002e 0xbe14480c9070a 0x24b200bc01710e5) (w 0x2344141824d114e 0xc06482f70512 0x2054014803e808b 0x20ac41d823b008a))))) (q (q (q (q (w 0xe4400b837d0fda 0x24cc0f68874808b 0x20ac41d80030616 0x1161c880450fda) (w 0xa540a382cf0595 0x73407482af0f82 0x10ec00182890192 0x1ec211815e80b3)) (q (w 0x18443e8539028e 0x246425587c10502 0x58c15782b70336 0x734074820907a6) (w 0x164001800b0512 0x2e17b84ed0712 0x19443e082cb028d 0x1eec21e82af01de))) (q (q (w 0xa2401787ed0016 0xc1c480c905ee 0x2c056883a8017 0x2e0018045002e) (w 0x2c02cc1031055 0x8945e4400b808a 0x2c4c1e98153094e 0x3a408e815501de)) (q (w 0x185c27686e90816 0xc0eb81e703a6 0x2054426830d064a 0x11400b87ed1056) (w 0x162005c00b002a 0x2b82005c00b008a 0xa7200ac0b501da 0xc400540178e26)))) (q (q (q (w 0x13c18281f48017 0x2372022c003023a 0x2c0d582a70322 0x2054532883a80b3) (w 0x164031c82b00b7 0x166001800b02d2 0x1cb2034c37d0119 0x114005404b8096)) (q (w 0x1ae4658814808b 0x20ac41d830b008a 0xec440a40458006 0x114038c04100db) (w 0x2e1c00580591056 0x474019400b8016 0x16c4407857c8067 0x23fc0138197027e))) (q (q (w 0xc23c873b0696 0x50a02cc1b3008b 0x2054019807b83c2 0x166005882b00b2) (w 0x65a02ec05d1029 0x9c4bf85b10afe 0x1f3433886a50d5a 0x11e439d811d1076)) (q (w 0x218402e80030366 0x20ec0ea803280bb 0x17402c40898006 0x384045400b8016) (w 0x1b4411f40598192 0x4c1b882891772 0x12443f6818d09f6 0x1760d785390a02)))))))) (q (q (q (q (q (q (q (w 0x17437e84fb1771 0x2c3f6882b031a 0x6bc29c85010922 0x4b456389fa80bb) (w 0x96464d87691266 0xc41d84fb102a 0x1e00388728117 0x12ec41d808b00ba)) (q (w 0x17600587ed1056 0x20ac02e83150015 0x20ec0e5800680bb 0x1e25d800b00b2) (w 0x3c1708125041d 0x20ea02cc0cd0172 0x205457186c31196 0x23600188730016))) (q (q (w 0x1e1404683331061 0x21cc2a181051766 0x1c40a861700b2 0x1ba427d818d00ba) (w 0x2c20584bb0fda 0xdc409440078006 0x20ac00582631156 0x1766c4887280b3)) (q (w 0xe9202cc00b00b2 0x15a42cd8465023a 0x22a046c00301b2 0x21f44158059062a) (w 0x166003800b0fda 0x1640e58af710e5 0x2c3f6800710fa 0x2134189847c80b3)))) (q (q (q (w 0x20ec56a8227072e 0x22e001881510fa 0x21cc0c68afd0119 0x164045815515ee) (w 0x1c3f6887d1126 0x34412840078016 0xa8202cc509009e 0x3644558371023a)) (q (w 0x5a2045c83b0016 0x2c41d830b014e 0x2f24252408d9056 0x89c0d081e703ae) (w 0x150c04688150c2e 0x20ec045887309da 0xc415840b0016 0x3d40da89288117))) (q (q (w 0x12e045804b0e0a 0x16454381411075 0x1c374804b010a 0x25140f8404b8006) (w 0x21c061828719a2 0x16628780d9018e 0x21e20884650375 0xc415821f00b5)) (q (w 0x16429c808702aa 0x2c10f850f102a 0x12c43e8409000e 0x2c02e80031056) (w 0x21ca02cc04b10fa 0x12c02c80c504ca 0x24aa003c00b000e 0x1cdc282858114d6))))) (q (q (q (q (w 0x46c39c404b800e 0x2694088806f0b62 0x2c0f5834b008e 0x1c23c80330e6e) (w 0x166169868c808f 0x37411781a711fe 0x9c023405d8006 0x1582023c0070696)) (q (w 0x474525842f0a4e 0x1444005835708f2 0x1c1664087800e 0x23fc16a89a48117) (w 0x2052022c007008a 0xcc1b8804515e6 0x2e41580070016 0xce005800700b9))) (q (q (w 0x1abc0138aa1032d 0x11e42828adf12fe 0x222a022c11d0e76 0x21f448c83d3042e) (w 0x1cec08e8457008a 0x22400180dd000e 0x22c4398033102a 0x2e00587ed000e)) (q (w 0x11c40a81550111 0x2c3f6804b0812 0x1022005c003000e 0x2c0038087008a) (w 0x9aa003c08b0006 0xabc03087c100a6 0x73414482b70216 0xc14003838901d2)))) (q (q (q (w 0xd4115400b8006 0xc8c0f682a5053e 0x21a4019c0031266 0x1c4db80e30016) (w 0x2e41587ed1076 0xd9c62888751099 0x1fb4009830b031a 0x1c54c88691076)) (q (w 0x2e415800b0006 0xa2415787c104d1 0x2a009c00301d2 0xdc4142400b920a) (w 0x38c1828013006b 0xa12005c00b1056 0x2e415800b06ba 0xbdc14480e3012d))) (q (q (w 0x2e00588728027 0xa022ca651029 0x27b440a404780c6 0x21a402ec7ed0097) (w 0x2e005804680c7 0x42c029868d1a55 0x7340a780e90572 0x21e00180c70512)) (q (w 0x21c044c3910205 0x20ac0718305003a 0x21cc00580070082 0xa9c10080a4803b) (w 0x21e01e80b701d2 0x20aa045c0c71271 0x1c031800b010e 0x740364063803a)))))) (q (q (q (q (q (w 0x7641580630016 0x21a4031cab910f9 0xc003840711f2 0x21e003886880db) (w 0x21cc005806d0039 0x4e00380128017 0x20ec3f680291029 0x7624f803d0026)) (q (w 0x20ec3f689b70065 0x1c415801d10d2 0x1941f9401d8016 0x9a400f82a300a6) (w 0xa240e68013029e 0x7e00380e3060a 0x13cc54b81d712f1 0xc3429c83250f0a))) (q (q (w 0x5f41c8884d110a 0x205459889bf135a 0x127c00f80870fda 0x74199800b09da) (w 0x7441580891056 0x9a409d879a803b 0xc1414481cd01d2 0x7e001800701c6)) (q (w 0xc415849f00b6 0x6544ec800e8053 0x18433581c50386 0xe2446e83990736) (w 0xc1c882a70082 0xcc1b38c228067 0x2ae443e8391109a 0x1c014886901d2)))) (q (q (q (w 0xc005801d1056 0x11407180248053 0x20ec04080a1109a 0xa403880031056) (w 0x2e00e800b1056 0x446b401d807e 0x1a9c07b84810d12 0x38c14481df04e2)) (q (w 0xa9c02e80e9018e 0x21c00e88730e2a 0x2c0aa80070016 0xd740098814804b) (w 0x1fb441d88ab1382 0x1c00e88691056 0x2c0aa8025093e 0xe5c048884c8027))) (q (q (w 0x20ac009800b1076 0x2592009c00b02aa 0x38c182856f0d02 0x760018715000e) (w 0x9600e80690059 0x20ec4db801d00d5 0x213200ec0250006 0x7441d839702e6)) (q (w 0x4e00580131056 0x7641d8a471029 0x2e00581550025 0x15ec076812b0469) (w 0x29c425c85af0116 0x4e06384ff0922 0x119420c802b029d 0x1cec0e681df07a6))))) (q (q (q (q (w 0x960438615102a 0xa014c0030016 0x15ec21e4025804a 0x534063885f0572) (w 0x38c10482890fca 0x238c3f187dd09e2 0x1c203802906da 0xc153800b0e76)) (q (w 0x12443278a6e8053 0x9a44b2800f018e 0x1a9c11084cf003e 0x38c10482890082) (w 0xa9c0748007080e 0x1cec28388150006 0x7e005802910fa 0xdf4555807d1075))) (q (q (w 0x1fb44398943109a 0x14ea014c0030dd2 0x1c434802906da 0x222c09f849a8053) (w 0x4c014402b8006 0x20540d9873b01c6 0x4e00f800b1056 0xa639d802b1555)) (q (w 0x205400580e3006a 0x21f400f882b0026 0x10f42c186828027 0x34c0ae85af032e) (w 0x7d4024814d0a0e 0x6e418280e30082 0x21f440a80030e76 0x1f92009c00b0026)))) (q (q (q (w 0x1fb200fc36d00ce 0x38c014882b0aae 0x4e00988150016 0xc840e98a5704d1) (w 0x1041ae883b136e 0x205407183050ea6 0x4c00186e91056 0x11fc08440138016)) (q (w 0x1cec1cd88dd0e46 0x5f4026402981d2 0x1fb456284fd0362 0xe24026402b9056) (w 0x1c434802b0366 0xac0b5882a8057 0x2514415402d8016 0xae005802b005a))) (q (q (w 0x141c07a81c900fd 0xb639d81b9000e 0xa2019ca650005 0x20ec1c8884d0e1a) (w 0x1ec00186e90066 0x4e00580131056 0xaec356822d0959 0x1cdc003892b08fe)) (q (w 0xeec00f4029860a 0x7e001840711c6 0x2054019c0e30051 0x2c00981b30056) (w 0xac01a8024807b 0x1c009801f1056 0x55200fc03d0016 0xce200fc01f0026))))))) (q (q (q (q (q (q (w 0xfec27280ab066a 0x9600186150dd2 0x1322015c1b90065 0x160437e850709c2) (w 0x1f34338802510fa 0x20ec019c003044e 0x101c434802b102a 0xae0018737000e)) (q (w 0x205443e82270049 0xaa012c00310d2 0x554005801f0026 0x845f3400b8026) (w 0x7e04e80f08027 0x30417080c5036d 0x38406e800701c6 0x8600588150162))) (q (q (w 0x32c07482a7003d 0x5413f80dd000e 0xa00ac00b070e 0xa9c466401f80b2) (w 0x2c1c080e904fe 0x69c2fa884c8057 0xd60058815056a 0xc3f6818d00a9)) (q (w 0x2a641138015010e 0x5601a8003000e 0x5600a873b0055 0xd400181d50fd9) (w 0x2a00ac83b002a 0x93c0a0402b810a 0x8401580030016 0x45200ac83b002a)))) (q (q (q (w 0xf2c014402b800e 0xc1400581cf0056 0xa52014c0e30e2a 0x177c09d81d9073e) (w 0x37400384070776 0xadc00187150016 0xe0407482a7055e 0x4443c680168057)) (q (w 0x1bf407b813d032e 0x1a2443e8001049a 0xc1410e856f17fa 0x205407080e3034e) (w 0x1c04387150fda 0xc00a800b01ba 0xadc03986aa8003 0x9fc1c080e9054e))) (q (q (w 0x2e8200bc00b000e 0x213418980171362 0x1f3433886e9072e 0x1fb400180870e2a) (w 0x2052000c0150002 0x5e00a80010052 0xd140ea827f0055 0x2c0438c8710fa)) (q (w 0x1fb4001824f0e6e 0x20ec00b80150002 0x21200ac0210003 0x93c000800b0282) (w 0x641d8003002a 0x5b200ac0310015 0x2c4f68815079a 0x5e00a87ed010e))))) (q (q (q (q (w 0x6c356809500a5 0xc1407181cf003e 0x1c07082b9034e 0x12c00dc00b01ba) (w 0x5c00a80870fda 0x5e0c7806e802b 0x21ca00fcb870015 0x1c1407a88f90cf6)) (q (w 0x5404384f7003e 0xc0008007080e 0x56001808700c6 0x54010c1550001) (w 0xf241e5810e802b 0x54000845711ba 0x99c06e80168053 0x33400540178016))) (q (q (w 0xb8400b80288057 0x32c02b832b0172 0x1cec00d800108ae 0xac00380150016) (w 0x2cfc13a831a8057 0x41c5b98525163a 0xe40a58ab31662 0x213440a80670e1a)) (q (w 0x6c439808706ba 0x218422b873b168a 0x41338333000e 0xac00a87ed0016) (w 0x1d2003c0210006 0x6e446e8029022e 0xb8400b8041005a 0x5422b832b0162)))) (q (q (q (w 0x7c000800b0182 0x144154001800e 0x1dc34640058002 0x43415c86a70902) (w 0x73414482fb0252 0x38c06380e903be 0x143f640078006 0x2e000885c800b)) (q (w 0x1e0008593000d 0x1e0038ab70195 0x5643482531029 0x14005800705b6) (w 0x20546ab80ca802f 0x140058007002e 0x2c14d8004800f 0x1c166800b002a))) (q (q (w 0x1e0008b2d000a 0x1200ac0cb0009 0x88c40a401785b6 0x5c4348d390592) (w 0x2adc00bc00b000a 0x6e3f6800b002a 0x3cc0c581f710f9 0x1c0e584070776)) (q (w 0x2c00a801b000a 0xdbc0c588230006 0x160058015002e 0xb4421e884302dd) (w 0x21f400386fd0922 0x13541b684e9048e 0x163f6801b000a 0x1600281510015)))))) (q (q (q (q (q (w 0x107c69740078202 0x2fc1424015800e 0x10cc059849f168e 0x205400289050016) (w 0x110c41540179056 0x140058905002e 0x21cc00bc005018a 0x400b803a8037)) (q (w 0x8c3cd826a803f 0x1400182890086 0x1a34027828e8043 0x1421b843b07e6) (w 0x20a011c0170006 0x4ec1f982b10872 0xda014c0170006 0xbc21e819506ba))) (q (q (w 0x1aa45c780230052 0x8400787ff03be 0xa2417d81cd003e 0x400b80e901c6) (w 0x8e028882a8043 0x66074811d0031 0x3a010c021008d 0x38c17d80bf01ae)) (q (w 0x5c0114029800a 0x1428384dc8047 0xb60b380e68057 0xc3c3d18a3b13ce) (w 0x21f4278848507f6 0x20ac1b5881510d2 0x6420380230056 0xccc374800f0022)))) (q (q (q (w 0x2c0108029003e 0x46001801b000e 0x2e3c07482ef04f1 0x26c0164019800a) (w 0x1e8c51d89e70053 0x21f4278848507f6 0x64203802b10d2 0x6fc011882b06d6)) (q (w 0x1ba400f800b0022 0x6c00380210666 0x160420440118006 0x11e428882390b56) (w 0x7e0028003171e 0xf4c28c819701dd 0xa12009c0150026 0x9e200ac00112a2))) (q (q (w 0x1e400f8983004e 0x20aa00fc005171e 0x69200ac011002a 0x864a5882b058a) (w 0x5c00580150022 0x7343ff81de8023 0x1bf42674015802e 0x20ea016c0050a0e)) (q (w 0x101c00a802d004a 0x240118b8f0032 0xc005805f0022 0x1ef40094025802e) (w 0x7b451387430ea2 0xfec19081d303b6 0x21f4185861509e2 0x101c016883b10d2))))) (q (q (q (q (w 0x1ba412780e3003e 0xc00d82c5013e 0x252c415801d002e 0x2c02f8011004a) (w 0xa451d4013802e 0x12141fd87a3061e 0x2054434887d09e2 0x101c415802b06d6)) (q (w 0x8c5c78019002a 0x4404f80090dd2 0x4c199800b00be 0x5c001801b000e) (w 0x5c00580130042 0x262038002800f 0x6a008c4ab0035 0x13b400d401389e2))) (q (q (w 0x76242801a802b 0xb1200fc5430035 0x19bc0014021802e 0x3040024003800a) (w 0x9628880048047 0x12014c0b10009 0x409c402d970e 0x5e00b868e8003)) (q (w 0x12017c0bd0009 0x3400d40319ae6 0x160198004801b 0x3a00dc02d000d) (w 0x1c01482230046 0x441e981d8805b 0x5400f80dd0062 0x3a400d800704fe)))) (q (q (q (w 0x9fc06e881c8023 0x21f400e800c802b 0xac001833105c2 0x1441d80230dea) (w 0x6400488690026 0x21341b18021171e 0x37440a8011002a 0xb400d800704fe)) (q (w 0x1a001c00b01d2 0x1162006c003005e 0x943528197004e 0x465c7811d08f2) (w 0x44004800510d1 0xb7c4f28b8f0932 0x5c006881506de 0x16001801b0016))) (w 0x3c0c483a70001 0x1441d80230052 0x1c00d800b002e 0x6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h62 h64 h74 h89 h92 h95 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481076 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3975,(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2641⟩,⟨⟨(R u7 Z340 7),Z4148,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1050,(R Z2059 u103 103),(R u120 Z2834 120)⟩,⟨Z546,(R u120 Z1224 120),Z2251,(R u121 Z3039 121)⟩,⟨Z761,Z1532,Z2414,Z3547⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4018,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z921,Z1857,(R u60 Z2667 60)⟩,⟨(R u1 Z398 1),Z1089,Z2122,(R u120 Z2901 120)⟩,⟨Z609,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2291 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z788,(R u95 Z1589 95),Z2466,Z3666⟩⟩,⟨⟨⟨Z179,Z4053,Z179,Z179⟩,Z956,(R u37 Z1906 37),(R u37 Z2716 37)⟩,⟨(R u74 Z480 74),(R u7 Z1148 7),(R Z2191 u171 171),(R u57 Z2927 57)⟩,⟨(R (R Z673 u10 10) u142 142),(R (R Z1367 u31 31) u155 155),Z2340,Z3318⟩,⟨(R u1 Z814 1),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u57 Z2503 57),Z3754⟩⟩,⟨⟨⟨Z287,Z4106,Z287,Z287⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1941 101),(R u120 Z2780 120)⟩,⟨Z503,Z1194,(R u60 Z2229 60),(R u121 Z2982 121)⟩,⟨(R u7 Z714 7),Z1502,(R Z2380 u126 126),Z3388⟩,⟨Z875,Z1732,Z2573,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2645⟩,⟨⟨(R u7 Z344 7),(R (R Z4156 u62 62) u126 126),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,(R u57 Z2074 57),(R u120 Z2841 120)⟩,⟨(R (R Z571 u28 28) u140 140),(R u120 Z1228 120),Z2258,(R u57 Z3116 57)⟩,⟨Z769,Z1540,Z2421,Z3602⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,Z1867,(R u120 Z2679 120)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1119,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u120 Z2908 120)⟩,⟨Z628,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u101 Z2307 101),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z795,(R u95 Z1594 95),Z2476,Z3690⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,(R Z966 u67 67),(R u37 Z1911 37),(R u101 Z2734 101)⟩,⟨(R u74 Z484 74),(R u95 (R u71 Z1163 71) 95),Z2217,(R u121 Z2931 121)⟩,⟨Z680,Z1457,(R Z2353 u62 62),Z3323⟩,⟨(R u65 Z847 65),(R u95 Z1634 95),(R u121 Z2523 121),Z3817⟩⟩,⟨⟨⟨Z293,(R (R Z4112 u62 62) u126 126),Z293,Z293⟩,(R Z1018 u92 92),Z2024,(R u120 Z2792 120)⟩,⟨(R Z515 u3 3),(R Z1206 u56 56),(R u60 Z2233 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z728 u31 31) u143 143),Z1508,Z2388,Z3427⟩,⟨Z879,Z1750,Z2590,Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z3993,Z35,Z35⟩,Z907,Z1831,Z2650⟩,⟨(R u71 Z365 71),(R Z1072 u69 69),(R u121 Z2093 121),(R u120 Z2887 120)⟩,⟨(R u74 Z576 74),(R u57 Z1245 57),Z2267,(R u57 Z3124 57)⟩,⟨Z774,(R u95 Z1580 95),(R Z2434 u103 103),Z3635⟩⟩,⟨⟨⟨Z157,Z4035,Z157,Z157⟩,(R Z943 u3 3),(R u37 Z1876 37),(R u120 Z2686 120)⟩,⟨(R u74 Z469 74),Z1125,(R u74 Z2152 74),(R u57 Z2919 57)⟩,⟨Z635,(R (R Z1336 u89 89) u92 92),(R u101 Z2316 101),(R u95 Z3257 95)⟩,⟨Z799,(R u95 Z1600 95),Z2485,Z3703⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4067,(R Z188 u67 67),(R Z188 u67 67)⟩,Z971,(R u101 Z1933 101),(R u101 Z2742 101)⟩,⟨(R u74 Z490 74),(R u95 (R u71 Z1172 71) 95),Z2221,(R u121 Z2936 121)⟩,⟨Z688,(R (R Z1471 u31 31) u157 157),Z2362,Z3351⟩,⟨(R Z859 u89 89),(R Z1658 u92 92),(R Z2537 u97 97),Z3823⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4135,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1022 u92 92),(R (R Z2035 u39 39) u56 56),Z2806⟩,⟨Z525,Z1213,(R u60 Z2237 60),(R u57 Z3011 57)⟩,⟨(R u71 Z742 71),Z1517,Z2398,Z3449⟩,⟨Z883,Z1758,Z2594,Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4001,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z911,(R Z1844 u164 164),Z2657⟩,⟨(R u71 Z369 71),Z1078,(R u121 Z2106 121),(R u120 Z2891 120)⟩,⟨(R Z597 u92 92),(R u57 Z1253 57),Z2276,(R u121 Z3149 121)⟩,⟨Z778,(R u95 Z1584 95),(R (R Z2458 u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨Z161,Z4044,Z161,Z161⟩,Z948,(R u101 Z1892 101),Z2700⟩,⟨(R u74 Z476 74),Z1129,Z2164,(R u57 Z2923 57)⟩,⟨Z652,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2329,Z3300⟩,⟨Z803,Z1606,(R u57 Z2490 57),Z3746⟩⟩,⟨⟨⟨Z261,Z4073,Z261,Z261⟩,Z977,(R u101 Z1937 101),Z2760⟩,⟨Z496,Z1183,Z2225,(R u121 Z2942 121)⟩,⟨(R u74 Z697 74),(R u95 Z1487 95),Z2373,Z3382⟩,⟨Z868,Z1726,(R (R Z2563 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4141,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1028,(R u120 Z2054 120),Z2824⟩,⟨Z538,Z1220,Z2241,(R u57 Z3015 57)⟩,⟨(R u71 Z749 71),Z1527,(R Z2408 u39 39),Z3501⟩,⟨Z891,Z1765,(R Z2616 u179 179),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3978 u62 62) u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,Z899,Z1799,Z2642⟩,⟨⟨(R u7 Z341 7),(R (R Z4151 u62 62) u126 126),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1051,Z2064,(R u120 Z2836 120)⟩,⟨Z551,Z1225,Z2253,(R u121 Z3040 121)⟩,⟨Z764,Z1534,Z2415,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4022,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,Z1859,(R u120 Z2674 120)⟩,⟨(R u1 Z401 1),Z1091,(R (R Z2138 u58 58) u170 170),(R u120 Z2902 120)⟩,⟨(R Z621 u5 5),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u37 Z2294 37),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z790,(R u95 Z1590 95),Z2472,Z3668⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,Z958,(R u37 Z1907 37),(R Z2722 u181 181)⟩,⟨(R u74 Z481 74),(R (R Z1151 u31 31) u151 151),(R Z2193 u171 171),(R u57 Z2928 57)⟩,⟨(R (R Z677 u10 10) u142 142),(R u95 Z1384 95),Z2342,Z3319⟩,⟨(R Z833 u145 145),(R (R (R Z1630 u31 31) u64 64) u160 160),(R u57 Z2506 57),Z3756⟩⟩,⟨⟨⟨Z288,Z4107,Z288,Z288⟩,(R (R Z996 u28 28) u148 148),Z1957,(R u120 Z2783 120)⟩,⟨Z509,Z1196,Z2230,(R (R Z2998 u124 124) u126 126)⟩,⟨(R u7 Z716 7),Z1503,(R Z2381 u126 126),Z3390⟩,⟨Z876,(R Z1734 u33 33),Z2582,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z904,Z1818,Z2646⟩,⟨⟨(R Z360 u136 136),(R (R Z4160 u62 62) u126 126),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1058,(R u57 Z2076 57),Z2843⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u57 Z1239 57),Z2260,(R u57 Z3117 57)⟩,⟨Z770,Z1543,(R Z2429 u103 103),Z3604⟩⟩,⟨⟨⟨Z141,(R (R Z4032 u62 62) u126 126),Z141,Z141⟩,Z935,Z1868,(R u120 Z2680 120)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1121,(R (R (R Z2143 u10 10) u58 58) u170 170),(R u120 Z2909 120)⟩,⟨Z629,(R u74 Z1331 74),(R u101 Z2310 101),(R (R Z3237 u31 31) u191 191)⟩,⟨Z796,(R u95 Z1595 95),Z2482,Z3691⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,(R Z968 u67 67),(R u37 Z1913 37),(R u101 Z2736 101)⟩,⟨(R u74 Z485 74),(R u71 Z1167 71),Z2218,(R u121 Z2932 121)⟩,⟨(R u74 Z683 74),(R (R Z1468 u31 31) u157 157),(R Z2354 u62 62),Z3324⟩,⟨(R u65 Z849 65),(R u95 Z1635 95),(R u121 Z2525 121),Z3818⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4132,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1019,Z2026,(R u120 Z2795 120)⟩,⟨(R Z519 u3 3),Z1209,Z2234,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z736 71),Z1511,Z2392,Z3443⟩,⟨Z880,Z1752,Z2591,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3994,(R u1 Z38 1),(R u1 Z38 1)⟩,Z908,(R Z1839 u164 164),Z2651⟩,⟨(R u71 Z366 71),(R Z1073 u69 69),(R u121 Z2096 121),(R u120 Z2888 120)⟩,⟨Z581,(R u57 Z1248 57),(R Z2270 u124 124),(R u121 Z3142 121)⟩,⟨Z775,(R u95 Z1581 95),Z2435,Z3644⟩⟩,⟨⟨⟨Z158,Z4038,Z158,Z158⟩,Z944,(R u37 Z1885 37),Z2689⟩,⟨(R u74 Z470 74),Z1126,(R u74 Z2156 74),(R u57 Z2920 57)⟩,⟨Z644,Z1341,(R u101 Z2317 101),Z3258⟩,⟨Z800,(R u95 Z1603 95),Z2486,Z3706⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4070,(R Z189 u67 67),(R Z189 u67 67)⟩,Z973,(R u101 Z1934 101),(R u101 Z2746 101)⟩,⟨(R u74 Z491 74),(R u71 Z1174 71),Z2222,(R u121 Z2937 121)⟩,⟨(R u74 Z689 74),(R Z1472 u157 157),Z2366,Z3352⟩,⟨Z864,Z1712,Z2541,Z3824⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4138 u62 62) u126 126),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1023,(R u120 Z2049 120),Z2817⟩,⟨Z526,(R u120 Z1215 120),Z2238,(R u57 Z3012 57)⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z1524 u62 62),Z2401,Z3469⟩,⟨Z884,(R Z1760 u97 97),Z2606,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4002,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z915,Z1845,(R u60 Z2661 60)⟩,⟨(R u71 Z370 71),Z1082,(R u121 Z2109 121),(R u120 Z2893 120)⟩,⟨Z599,(R u57 Z1254 57),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨Z780,(R u95 Z1585 95),(R (R Z2460 u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z4048 u62 62) u126 126),(R Z162 u3 3),(R Z162 u3 3)⟩,Z950,(R u101 Z1901 101),(R u37 Z2703 37)⟩,⟨(R u74 Z477 74),(R u7 Z1135 7),Z2170,(R u57 Z2924 57)⟩,⟨Z656,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2330,(R u120 Z3310 120)⟩,⟨Z804,Z1620,(R u57 Z2493 57),Z3750⟩⟩,⟨⟨⟨Z264,Z4074,Z264,Z264⟩,Z982,(R u101 Z1938 101),Z2772⟩,⟨Z497,Z1184,(R u60 Z2226 60),(R u121 (R Z2945 u89 89) 121)⟩,⟨Z702,(R Z1498 u89 89),(R Z2376 u126 126),Z3384⟩,⟨Z869,Z1727,(R (R Z2565 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4142,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1032,Z2055,(R (R Z2829 u39 39) u56 56)⟩,⟨(R Z540 u67 67),(R u120 Z1221 120),(R u60 Z2242 60),(R u121 Z3036 121)⟩,⟨(R u95 (R u71 Z751 71) 95),Z1528,Z2409,Z3505⟩,⟨Z892,Z1773,(R Z2618 u179 179),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3979,(R u1 Z15 1),(R u1 Z15 1)⟩,Z901,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2643⟩,⟨⟨(R u7 Z342 7),Z4152,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1053,(R u57 Z2067 57),(R u120 Z2837 120)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u120 Z1226 120),Z2254,(R u121 Z3041 121)⟩,⟨Z765,Z1537,Z2418,Z3599⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4025,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z924,Z1865,Z2676⟩,⟨(R u1 Z402 1),Z1093,(R (R (R Z2140 u10 10) u58 58) u170 170),(R u120 Z2906 120)⟩,⟨(R Z623 u5 5),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2299 u173 173),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z791,(R u95 Z1591 95),Z2473,Z3670⟩⟩,⟨⟨⟨Z182,Z4057,Z182,Z182⟩,Z961,(R u37 Z1908 37),(R u101 Z2729 101)⟩,⟨(R u74 Z482 74),(R u71 Z1158 71),(R Z2194 u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z678 u10 10) u142 142),(R u95 Z1385 95),Z2344,Z3321⟩,⟨(R u65 Z840 65),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u121 Z2516 121),Z3810⟩⟩,⟨⟨⟨Z289,Z4108,Z289,Z289⟩,Z1009,Z2011,Z2786⟩,⟨Z512,Z1199,(R u60 Z2231 60),Z2999⟩,⟨(R u7 Z720 7),Z1505,Z2382,Z3424⟩,⟨Z877,(R Z1735 u33 33),Z2588,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,Z905,Z1820,Z2647⟩,⟨⟨(R u71 Z362 71),(R (R Z4167 u62 62) u126 126),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1067,(R u57 Z2080 57),(R Z2858 u103 103)⟩,⟨(R u74 Z573 74),(R u57 Z1242 57),Z2262,(R u57 Z3118 57)⟩,⟨Z771,(R Z1550 u126 126),(R Z2432 u103 103),Z3613⟩⟩,⟨⟨⟨Z155,Z4033,Z155,Z155⟩,(R Z938 u3 3),Z1869,Z2683⟩,⟨(R u65 Z431 65),Z1123,Z2148,(R u120 Z2910 120)⟩,⟨Z631,Z1332,(R u101 Z2311 101),(R u95 Z3244 95)⟩,⟨Z797,(R u95 Z1597 95),Z2483,Z3696⟩⟩,⟨⟨⟨Z186,(R (R Z4063 u62 62) u126 126),Z186,Z186⟩,(R Z969 u67 67),(R Z1931 u166 166),(R u101 Z2738 101)⟩,⟨(R u74 Z486 74),(R u95 (R u71 Z1169 71) 95),Z2219,(R u121 Z2933 121)⟩,⟨(R u74 Z685 74),(R (R Z1469 u31 31) u157 157),Z2356,Z3327⟩,⟨(R u65 Z853 65),(R u95 Z1636 95),(R u121 Z2529 121),Z3820⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4133,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1020 u92 92),Z2029,Z2798⟩,⟨Z522,Z1210,(R u60 Z2235 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1512,Z2394,Z3445⟩,⟨Z881,Z1754,Z2592,(R (R Z3958 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3997 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,Z909,(R Z1842 u164 164),(R u60 Z2655 60)⟩,⟨(R u71 Z367 71),(R Z1075 u69 69),(R u121 Z2100 121),(R u120 Z2889 120)⟩,⟨(R u74 Z583 74),(R u57 Z1250 57),(R Z2273 u124 124),(R u121 Z3143 121)⟩,⟨Z776,(R u95 Z1582 95),Z2439,Z3645⟩⟩,⟨⟨⟨Z159,Z4041,Z159,Z159⟩,Z945,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2692 120)⟩,⟨(R u74 Z472 74),Z1127,(R u74 Z2158 74),(R u57 Z2921 57)⟩,⟨(R Z647 u69 69),Z1355,(R u101 Z2320 101),(R u120 Z3298 120)⟩,⟨Z801,(R u95 Z1604 95),Z2487,Z3742⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4071,(R Z190 u67 67),(R Z190 u67 67)⟩,Z974,(R u101 Z1935 101),Z2748⟩,⟨Z493,(R u95 (R u71 Z1175 71) 95),Z2223,(R u121 Z2939 121)⟩,⟨(R u74 Z695 74),(R (R Z1473 u31 31) u157 157),Z2368,Z3353⟩,⟨Z865,Z1723,Z2551,Z3825⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4139,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1025,(R u120 Z2051 120),Z2819⟩,⟨Z529,(R u120 Z1217 120),(R u60 Z2239 60),(R u57 Z3013 57)⟩,⟨(R u71 Z746 71),(R Z1525 u62 62),(R Z2404 u39 39),Z3488⟩,⟨Z887,(R Z1761 u97 97),Z2613,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4015 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,Z1848,(R u60 Z2662 60)⟩,⟨Z386,Z1083,(R Z2112 u97 97),(R u120 Z2896 120)⟩,⟨Z602,Z1288,(R u37 Z2281 37),Z3211⟩,⟨Z785,(R u95 Z1586 95),(R (R Z2461 u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4049,(R Z163 u3 3),(R Z163 u3 3)⟩,Z952,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2712 37)⟩,⟨(R u74 Z478 74),(R u7 Z1139 7),Z2183,(R u57 Z2925 57)⟩,⟨Z662,(R (R Z1365 u28 28) u155 155),Z2333,(R (R Z3313 u124 124) u126 126)⟩,⟨Z805,(R (R (R Z1627 u28 28) u31 31) u160 160),(R u57 Z2497 57),Z3752⟩⟩,⟨⟨⟨Z267,(R (R Z4077 u62 62) u126 126),Z267,Z267⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1939 101),(R Z2776 u56 56)⟩,⟨Z499,Z1187,Z2227,(R u121 Z2980 121)⟩,⟨(R u7 Z707 7),Z1500,(R Z2378 u126 126),Z3385⟩,⟨Z871,Z1728,(R (R Z2566 u58 58) u178 178),Z3940⟩⟩,⟨⟨⟨Z334,(R (R Z4145 u62 62) u126 126),Z334,Z334⟩,Z1041,(R u120 Z2056 120),(R (R Z2830 u39 39) u56 56)⟩,⟨(R Z541 u67 67),Z1222,(R u60 Z2243 60),(R u121 Z3037 121)⟩,⟨Z758,Z1529,Z2411,Z3524⟩,⟨Z894,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2627,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3981,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z902,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2644⟩,⟨⟨(R u7 Z343 7),Z4153,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1054,(R u57 Z2070 57),(R u120 Z2839 120)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u120 Z1227 120),Z2256,Z3105⟩,⟨Z768,Z1538,Z2420,Z3601⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4026,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z926,Z1866,Z2677⟩,⟨(R (R Z410 u10 10) u137 137),Z1094,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u120 Z2907 120)⟩,⟨Z626,(R (R (R Z1313 u10 10) u58 58) u154 154),(R u101 Z2304 101),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z794,(R u95 Z1592 95),Z2475,Z3689⟩⟩,⟨⟨⟨Z183,Z4058,Z183,Z183⟩,(R Z964 u67 67),(R u37 Z1910 37),(R u101 Z2732 101)⟩,⟨(R u74 Z483 74),(R u71 Z1161 71),(R Z2195 u171 171),(R u121 Z2930 121)⟩,⟨(R u74 Z679 74),(R (R Z1391 u89 89) u92 92),Z2347,Z3322⟩,⟨(R u65 Z843 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3816⟩⟩,⟨⟨⟨Z290,Z4109,Z290,Z290⟩,(R Z1017 u92 92),Z2022,(R u120 Z2791 120)⟩,⟨(R Z514 u3 3),(R Z1205 u56 56),Z2232,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z723 7),Z1506,Z2385,Z3425⟩,⟨Z878,Z1749,Z2589,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3991,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z906,Z1822,(R u60 Z2649 60)⟩,⟨(R u71 Z364 71),(R Z1070 u69 69),(R Z2086 u33 33),(R u120 Z2886 120)⟩,⟨(R u74 Z574 74),(R u57 Z1244 57),Z2264,(R u57 Z3123 57)⟩,⟨Z772,(R Z1551 u126 126),(R Z2433 u103 103),Z3632⟩⟩,⟨⟨⟨Z156,Z4034,Z156,Z156⟩,(R Z940 u3 3),Z1870,(R u120 Z2685 120)⟩,⟨(R u74 Z467 74),Z1124,(R u74 Z2150 74),(R u120 Z2911 120)⟩,⟨Z632,(R u74 Z1334 74),(R u101 Z2313 101),(R u95 Z3246 95)⟩,⟨Z798,(R u95 Z1598 95),Z2484,Z3701⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,Z970,(R u101 Z1932 101),(R u101 Z2740 101)⟩,⟨(R u74 Z488 74),(R u71 Z1171 71),Z2220,(R u121 Z2935 121)⟩,⟨Z687,(R (R Z1470 u31 31) u157 157),Z2359,Z3328⟩,⟨(R u65 Z856 65),(R u95 Z1641 95),(R u121 Z2532 121),Z3821⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4134,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1021 u92 92),(R (R Z2034 u39 39) u56 56),(R Z2804 u126 126)⟩,⟨Z523,(R u120 Z1212 120),Z2236,(R u57 Z3010 57)⟩,⟨(R u71 Z740 71),Z1514,Z2395,Z3446⟩,⟨Z882,Z1755,Z2593,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,Z910,(R Z1843 u164 164),(R u60 Z2656 60)⟩,⟨(R u71 Z368 71),Z1076,(R u121 Z2102 121),(R u120 Z2890 120)⟩,⟨(R u74 Z587 74),(R u57 Z1251 57),(R Z2275 u124 124),(R u121 Z3144 121)⟩,⟨Z777,(R u95 Z1583 95),(R (R Z2456 u64 64) u176 176),Z3647⟩⟩,⟨⟨⟨Z160,Z4042,Z160,Z160⟩,Z947,(R u101 Z1891 101),(R Z2697 u124 124)⟩,⟨(R u74 Z473 74),Z1128,(R u74 Z2161 74),(R u57 Z2922 57)⟩,⟨(R Z651 u69 69),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2325,(R u120 Z3299 120)⟩,⟨Z802,(R u95 Z1605 95),Z2488,Z3745⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4072,(R Z191 u67 67),(R Z191 u67 67)⟩,Z976,(R u101 Z1936 101),Z2753⟩,⟨Z494,Z1182,Z2224,(R u121 Z2940 121)⟩,⟨(R u74 Z696 74),(R u95 Z1475 95),Z2370,Z3359⟩,⟨Z866,Z1724,(R (R Z2562 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1027,(R u120 Z2053 120),Z2821⟩,⟨Z535,Z1219,(R u60 Z2240 60),(R u57 Z3014 57)⟩,⟨(R u95 (R u71 Z748 71) 95),(R Z1526 u62 62),(R Z2406 u39 39),Z3500⟩,⟨Z889,(R Z1763 u97 97),(R Z2615 u179 179),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,Z919,Z1853,Z2663⟩,⟨Z387,Z1087,Z2117,(R u120 Z2897 120)⟩,⟨Z605,Z1293,(R u37 Z2285 37),Z3225⟩,⟨Z787,(R u95 Z1588 95),Z2463,Z3665⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4050,(R Z164 u3 3),(R Z164 u3 3)⟩,Z954,Z1905,(R u37 Z2714 37)⟩,⟨(R u74 Z479 74),(R u7 Z1145 7),Z2188,(R u57 Z2926 57)⟩,⟨Z668,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2336,Z3317⟩,⟨Z811,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u57 Z2499 57),Z3753⟩⟩,⟨⟨⟨Z284,Z4105,Z284,Z284⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1940 101),(R (R Z2777 u56 56) u62 62)⟩,⟨Z500,Z1193,Z2228,(R u121 Z2981 121)⟩,⟨(R u7 Z710 7),Z1501,(R Z2379 u126 126),Z3386⟩,⟨Z873,Z1729,(R (R Z2567 u58 58) u178 178),Z3942⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4147,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),(R u120 Z2057 120),(R u120 Z2833 120)⟩,⟨(R Z545 u67 67),(R u120 Z1223 120),Z2250,(R u121 Z3038 121)⟩,⟨Z759,Z1531,Z2412,Z3545⟩,⟨Z895,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2640,Z3974⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
