import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 56627600613411) (lf 15033172047) (lf 56627600613411) (lf 56627600613411)) (lf 7969930299079227113608) (lf 1941739)) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 1062944631225090188) (lf 5704933395) (lf 974931)) (node (node (lf 18143619768341) (lf 102265050841116) (lf 18143619768341) (lf 18143619768341)) (lf 12148048020) (lf 1810525) (lf 141304359002305)) (node (node (lf 53328528793625) (lf 138550545711156) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372719) (lf 9445746396616225063072) (lf 3522845))) (node (node (node (lf 78582687194285503361908741) (lf 3539287) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 8486285992611741450374) (lf 131955623329876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1925327) (lf 132507057823917)) (node (node (lf 10805715081) (lf 12214919222) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 990910679573102740) (lf 2039929)) (node (node (lf 972865490711134344) (lf 98967321215016) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228341787) (lf 123709890928845) (lf 9482770506747171700960)) (node (node (lf 106113677910169) (lf 139650191573046) (lf 106113677910169) (lf 106113677910169)) (lf 4362592305) (lf 13208400242012188368966) (lf 3309867))) (node (node (node (lf 40134925950981) (lf 3424615) (lf 40134925950981) (lf 40134925950981)) (node (lf 128104447402149) (lf 139653010145376) (lf 128104447402149) (lf 128104447402149)) (lf 15906611405) (lf 69826438324271)) (node (node (lf 29138736029701) (lf 1867911) (lf 29138736029701) (lf 29138736029701)) (lf 91882494582086001678942224) (lf 122060220711062) (lf 8523833435)) (node (node (lf 88521223397517) (lf 139649252048936) (lf 88521223397517) (lf 88521223397517)) (lf 8389091373) (lf 53332690034775) (lf 3482023)) (node (node (lf 2617548835) (lf 13893107776) (lf 2617548835) (lf 2617548835)) (lf 46734412128261) (lf 62129454243881) (lf 3522871))) (node (node (node (lf 42334217674757) (lf 3457393) (lf 42334217674757) (lf 42334217674757)) (lf 102816082649251) (lf 62128917192777) (lf 13577312605488510795824)) (node (node (lf 47830433718291) (lf 105563317338136) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607889) (lf 123709622395033) (lf 69826438225983)) (node (node (lf 2080595991) (lf 138550008840236) (lf 2080595991) (lf 2080595991)) (lf 35738356244511) (lf 9371950412022486253726) (lf 3457297)) (node (node (lf 10773096719422698307588) (lf 16107044931) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1035941177416278150) (lf 136905372803301) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 15435874383) (lf 56628540137507) (lf 56628540137507)) (lf 8560262142083443753096) (lf 1941613)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 1531274456545771588) (lf 679987)) (node (node (lf 1261025489527685140) (lf 10469629980) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11437260579116744491030) (lf 68725987057749) (lf 141304358904001)) (node (node (lf 53328528777241) (lf 12214362166) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117023) (lf 1925351) (lf 3522851))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 123159664394326) (lf 22542605918217) (lf 22542605918217)) (lf 5436448837) (lf 139104127590605)) (node (node (lf 14027071633) (lf 1105987) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 65427317907479) (lf 8121139304)) (node (node (lf 10404368998033204142098) (lf 11274838056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12752216218) (lf 123709890863261) (lf 3162371)) (node (node (lf 106113677893785) (lf 116560715481146) (lf 106113677893785) (lf 106113677893785)) (lf 106115624206496) (lf 13208400242012120989734) (lf 3309873))) (node (node (node (lf 40134926082057) (lf 3228009) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 16913301628) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 663631) (lf 140203907735783)) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 119311441764505) (lf 1711436586065690716)) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (lf 4362444829) (lf 69825498701855) (lf 3383707)) (node (node (lf 11476967587) (lf 15302393920) (lf 11476967587) (lf 11476967587)) (lf 125908377215173) (lf 66528037642313) (lf 3244349))) (node (node (node (lf 112711552966797) (lf 3359091) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 101553901283135817486237712) (lf 132507192074417)) (node (node (lf 47832446984211) (lf 117657945423896) (lf 47832446984211) (lf 47832446984211)) (lf 3959857203) (lf 8265118743802991411352) (lf 14093884496544365527102)) (node (node (lf 10805829787) (lf 105565196386356) (lf 10805829787) (lf 10805829787)) (lf 69823350956079) (lf 53332689952801) (lf 3277079)) (node (node (lf 99517413499043) (lf 13893173320) (lf 99517413499043) (lf 99517413499043)) (lf 40136939708425) (lf 136904835899561) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 16644694136) (lf 100616656707747) (lf 100616656707747)) (lf 876621) (lf 132507057873125)) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (lf 91277957943850287122169894) (lf 1531274456545656852) (lf 8121147479)) (node (node (lf 84122774184073) (lf 123155772080156) (lf 84122774184073) (lf 84122774184073)) (lf 11437512784544503480342) (lf 105181121531399715726917660) (lf 141304224751809)) (node (node (lf 53328528744465) (lf 116560447045686) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866543) (lf 15906709733) (lf 3326247))) (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 136353804124246) (lf 26940786647049) (lf 26940786647049)) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 1812127763) (lf 1695879) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 12618104422856248573974) (lf 140754200363224)) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (lf 4362559541) (lf 139103053717661) (lf 3227907)) (node (node (lf 123708011454621) (lf 126456320278586) (lf 123708011454621) (lf 123708011454621)) (lf 1153027620231053472) (lf 131407277777063) (lf 3473717))) (node (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (node (lf 58827831861283) (lf 138553901154406) (lf 58827831861283) (lf 58827831861283)) (lf 1712335) (lf 9372026984762366017742)) (node (node (lf 117110136348821) (lf 16912539772) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 119311441666201) (lf 140754468831452)) (node (node (lf 720662262378037388) (lf 13892943916) (lf 720662262378037388) (lf 720662262378037388)) (lf 8389042221) (lf 140202833862875) (lf 3326217)) (node (node (lf 1400995) (lf 138551351017536) (lf 1400995) (lf 1400995)) (lf 125358554316997) (lf 13282196222757367775272) (lf 3375425))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (lf 130304007577771) (lf 123709085524113) (lf 141303419314353)) (node (node (lf 84023517546408279781031942) (lf 131951596797976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405347) (lf 6241869851) (lf 140754603065566)) (node (node (lf 12819095707) (lf 13893009460) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 1585320401457250336) (lf 3473689)) (node (node (lf 125905692598437) (lf 15302459464) (lf 125905692598437) (lf 125905692598437)) (lf 12101532530700077023300) (lf 132506789159081) (lf 3490121)))) (node (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360931) (lf 117661971955796) (lf 100617059360931) (lf 100617059360931)) (lf 1695949) (lf 130307900350637)) (node (node (lf 82209907429036952849055752) (lf 11543830572) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040468655) (lf 990910679573102740) (lf 8523800631)) (node (node (lf 720660063086346376) (lf 136349911810076) (lf 720660063086346376) (lf 720660063086346376)) (lf 12752183446) (lf 123709890977949) (lf 141303956250849)) (node (node (lf 87046201075363972919820304) (lf 126456051843126) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7084410014100092207262) (lf 130307497435301) (lf 3457321))) (node (node (node (lf 22541129293829) (lf 3490145) (lf 22541129293829) (lf 22541129293829)) (node (lf 89464347790445215167578120) (lf 126458870415456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15906513101) (lf 69826572574823)) (node (node (lf 46732801122323) (lf 14362402902) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446957) (lf 999917878962077846) (lf 140754200363224)) (node (node (lf 51129237020685) (lf 126455112319016) (lf 51129237020685) (lf 51129237020685)) (lf 3959857197) (lf 9298167940976811344028) (lf 3350935)) (node (node (lf 8265006124671624773784) (lf 139650460008506) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 680003) (lf 1071984270166769830) (lf 3408183))) (node (node (node (lf 900812294652502150) (lf 3342703) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 102816082665643) (lf 139654083887216) (lf 102816082665643) (lf 102816082665643)) (lf 1712209) (lf 62129856716849)) (node (node (lf 116560313417877) (lf 94568200896536) (lf 116560313417877) (lf 116560313417877)) (lf 132503030833297) (lf 136903762026697) (lf 69827243663455)) (node (node (lf 990879889489035404) (lf 15302230060) (lf 990879889489035404) (lf 990879889489035404)) (lf 11658900736126092673052) (lf 140202699579551) (lf 3244303)) (node (node (lf 29140078338083) (lf 14362001475) (lf 29140078338083) (lf 29140078338083)) (lf 98531217785703672605851654) (lf 132506789404873) (lf 3506497))) (node (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (lf 792728653582860428) (lf 8855378520966094717072) (lf 9445818464107209818288)) (node (node (lf 819742003801809030) (lf 92369446043676) (lf 819742003801809030) (lf 819742003801809030)) (lf 3557072917) (lf 14967087323) (lf 140203706269886)) (node (node (lf 14966841503) (lf 15302295604) (lf 14966841503) (lf 14966841503)) (lf 106115691405495) (lf 8302034753247350751392) (lf 3244315)) (node (node (lf 1026915284316102818) (lf 138551887888456) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 12101532530700077006856) (lf 7315742763) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 15034081376) (lf 30239724216359) (lf 30239724216359)) (lf 8560226109437932765320) (lf 15906726059)) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 1062946280693858444) (lf 6107619411) (lf 974899)) (node (node (lf 13745439023113) (lf 105563585773596) (lf 13745439023113) (lf 13745439023113)) (lf 12148048020) (lf 53332555817045) (lf 141304358969585)) (node (node (lf 53330676293663) (lf 139650057355316) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372703) (lf 1892581) (lf 3359007))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 136353669906516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1925339) (lf 139104396091597)) (node (node (lf 11879456905) (lf 12483354682) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 1761367) (lf 8121139304)) (node (node (lf 972865490711117960) (lf 100066832859176) (lf 972865490711117960) (lf 972865490711117960)) (lf 94905178124557991190806554) (lf 139103322218709) (lf 9482770506747171569856)) (node (node (lf 123705863954585) (lf 105565599039546) (lf 123705863954585) (lf 123705863954585)) (lf 4362592289) (lf 13208400242012188368934) (lf 3391789))) (node (node (node (lf 22541666230281) (lf 3457383) (lf 22541666230281) (lf 22541666230281)) (node (lf 792726454291169416) (lf 15436906598) (lf 792726454291169416) (lf 792726454291169416)) (lf 14832738445) (lf 69826438291503)) (node (node (lf 46730922074117) (lf 15435874311) (lf 46730922074117) (lf 46730922074117)) (lf 97318524526761) (lf 123709622509781) (lf 8523833403)) (node (node (lf 121506840682651) (lf 98967589650476) (lf 121506840682651) (lf 121506840682651)) (lf 4362510381) (lf 69825498701915) (lf 3514795)) (node (node (lf 2885984291) (lf 116561118134336) (lf 2885984291) (lf 2885984291)) (lf 11953832472922519257092) (lf 66527500755017) (lf 3359035))) (node (node (node (lf 9887797121270329483268) (lf 3482023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167022243) (lf 53331750363153) (lf 13577312605488242360368)) (node (node (lf 30238650343447) (lf 10201096216) (lf 30238650343447) (lf 30238650343447)) (lf 8855234388183685070992) (lf 136904298930329) (lf 14093884496544902529118)) (node (node (lf 4228112407) (lf 139649520484396) (lf 4228112407) (lf 4228112407)) (lf 69823350956091) (lf 1843297) (lf 3490065)) (node (node (lf 95119098552483) (lf 16643981379) (lf 95119098552483) (lf 95119098552483)) (lf 1035945575865442438) (lf 132506789388489) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 16107044943) (lf 56628540203047) (lf 56628540203047)) (lf 647245) (lf 68727060930605)) (node (node (lf 1140957193) (lf 10200743943) (lf 1140957193) (lf 1140957193)) (lf 4228243495) (lf 1531274456545771540) (lf 1666398940255895602)) (node (node (lf 1261021641035644936) (lf 13892812828) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11437512784544503578662) (lf 53332555767837) (lf 141304358772929)) (node (node (lf 53328528777233) (lf 109963377180726) (lf 53328528777233) (lf 53328528777233)) (lf 105015911309487) (lf 1892515) (lf 3178789))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 15302574166) (lf 26940786663433) (lf 26940786663433)) (lf 6241787981) (lf 139104127590573)) (node (node (lf 14027202705) (lf 13422362631) (lf 14027202705) (lf 14027202705)) (lf 26941189365801) (lf 12618104422856248672326) (lf 8121139304)) (node (node (lf 10404369013426366930962) (lf 109962437656616) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 104466155389082) (lf 139103322218653) (lf 3187075)) (node (node (lf 123705863938201) (lf 117660227125306) (lf 123705863938201) (lf 123705863938201)) (lf 140750441922736) (lf 16040927463) (lf 3375413))) (node (node (node (lf 79791760605864921497911300) (lf 3391851) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915957384) (lf 17047519358) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 647239) (lf 140203907735727)) (node (node (lf 99516339658901) (lf 16643981319) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 123709622509769) (lf 140754468831452)) (node (node (lf 88521223348365) (lf 11543273516) (lf 88521223348365) (lf 88521223348365)) (lf 8389140525) (lf 105784551419033653416149022) (lf 3178761)) (node (node (lf 1351843) (lf 126456722931776) (lf 1351843) (lf 1351843)) (lf 125908377247941) (lf 66528037642281) (lf 3277117))) (node (node (node (lf 112160656195725) (lf 3391859) (lf 112160656195725) (lf 112160656195725)) (lf 7315267629) (lf 123709085556937) (lf 141303419363505)) (node (node (lf 47832447049751) (lf 123155503644696) (lf 47832447049751) (lf 47832447049751)) (lf 3557187619) (lf 9150562459341049888920) (lf 14093884494345342271550)) (node (node (lf 10805829783) (lf 12080144436) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 1585320401457348688) (lf 3375385)) (node (node (lf 125905692565667) (lf 116561655005256) (lf 125905692565667) (lf 125905692565667)) (lf 57729796874311) (lf 128108474212521) (lf 3408201)))) (node (node (node (node (lf 1327238) (lf 3490133) (lf 1327238) (lf 1327238)) (node (lf 127004935774371) (lf 16912449615) (lf 127004935774371) (lf 127004935774371)) (lf 745539) (lf 139104396091627)) (node (node (lf 5435957257) (lf 11274616839) (lf 5435957257) (lf 5435957257)) (lf 11879702699) (lf 121510599237829) (lf 8121147447)) (node (node (lf 119307280507029) (lf 15302098972) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 105181121517887267174711324) (lf 141304224686305)) (node (node (lf 53330676293657) (lf 117659958689846) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866527) (lf 15638241477) (lf 3375401))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 138552827412566) (lf 57727112224777) (lf 57727112224777)) (lf 100344827939109294114897932) (lf 1957999)) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 122610110881943) (lf 17181909224)) (node (node (lf 119857371906203) (lf 117659019165736) (lf 119857371906203) (lf 119857371906203)) (lf 4362559533) (lf 139103053652125) (lf 3252619)) (node (node (lf 106113677861009) (lf 131953878499386) (lf 106113677861009) (lf 106113677861009)) (lf 140750441808032) (lf 128108608413863) (lf 3506485))) (node (node (node (lf 110512261243017) (lf 3244399) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736874783114616866) (lf 139653412798566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1695943) (lf 8855513644349823500462)) (node (node (lf 98966516727957) (lf 17046757502) (lf 98966516727957) (lf 98966516727957)) (lf 132503030833321) (lf 136903762043033) (lf 16980476124)) (node (node (lf 990879889489084564) (lf 116559775957036) (lf 990879889489084564) (lf 990879889489084564)) (lf 8389042205) (lf 140202833862871) (lf 3178765)) (node (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (lf 1630279) (lf 132506789404901) (lf 3408193))) (node (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (lf 130303739125925) (lf 132505178546321) (lf 141303419117745)) (node (node (lf 100615985504407) (lf 136349643374616) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 6376087579) (lf 140754603065534)) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 1585320401323032608) (lf 3490073)) (node (node (lf 125906229469349) (lf 126457259802696) (lf 125906229469349) (lf 125906229469349)) (lf 12101424440460528091144) (lf 136904835670185) (lf 3539273)))) (node (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 123159530176596) (lf 127005875298467) (lf 127005875298467)) (lf 1794253) (lf 139104127639725)) (node (node (lf 10805715085) (lf 12080021511) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 120960776315028) (lf 7986798679)) (node (node (lf 7969714099905612644488) (lf 138548935098396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282282134) (lf 139103053766869) (lf 141303956250817)) (node (node (lf 88521357631641) (lf 131953610063926) (lf 88521357631641) (lf 88521357631641)) (lf 9371810785588751483038) (lf 1062977070777794724) (lf 3506473))) (node (node (node (lf 40133315338245) (lf 3514795) (lf 40133315338245) (lf 40133315338245)) (node (lf 10920940888539839889416) (lf 131956428636256) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 14832738501) (lf 62129856897071)) (node (node (lf 15944596496389) (lf 15033171975) (lf 15944596496389) (lf 15944596496389)) (lf 35737416572945) (lf 122060287959190) (lf 140754200363224)) (node (node (lf 6241361941) (lf 131952670539816) (lf 6241361941) (lf 6241361941)) (lf 3959857181) (lf 9298154428528259072156) (lf 3416479)) (node (node (lf 8265006124671624773776) (lf 12885450816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1613893) (lf 1908841) (lf 3424567))) (node (node (node (lf 15944059559941) (lf 3375473) (lf 15944059559941) (lf 15944059559941)) (node (lf 102815948431523) (lf 138555109113976) (lf 102815948431523) (lf 102815948431523)) (lf 53331750395977) (lf 62129722499121)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 119311307448473) (lf 69826975227999)) (node (node (lf 2214846487) (lf 126455380754476) (lf 2214846487) (lf 2214846487)) (lf 1564735) (lf 8265145767599913156766) (lf 3260687)) (node (node (lf 29140078370853) (lf 15033172035) (lf 29140078370853) (lf 29140078370853)) (lf 98531217821735768159698950) (lf 136904835915977) (lf 3522881))) (node (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (lf 1062946280693907620) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (node (lf 963857191877664902) (lf 94568469331996) (lf 963857191877664902) (lf 963857191877664902)) (lf 1387137825643986964) (lf 14832853147) (lf 141304359002361)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405487) (lf 9445746397716005191840) (lf 3277083)) (node (node (lf 1026919682362613922) (lf 139651399532616) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 128106595147913) (lf 7449960491) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 1867855) (lf 56628003282983) (lf 56628003282983)) (lf 8560262138234951729288) (lf 16040943787)) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 1744981) (lf 1007699)) (node (node (lf 18143619768329) (lf 10469531676) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 51133398294557) (lf 141304358969569)) (node (node (lf 18143888220177) (lf 102266795671606) (lf 18143888220177) (lf 18143888220177)) (lf 140200686117047) (lf 1925349) (lf 3178785))) (node (node (node (lf 73735) (lf 3277149) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 128657491869900) (lf 139104396091565)) (node (node (lf 14026940553) (lf 12885426183) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 65427317907527) (lf 8121139304)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 104466155389082) (lf 123709890928797) (lf 9482770506746634698944)) (node (node (lf 123708011454623) (lf 109963645616186) (lf 123708011454623) (lf 123708011454623)) (lf 1441187619047604256) (lf 13208400238713586106406) (lf 3457327))) (node (node (node (lf 40133852274697) (lf 3506535) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044931881915957412) (lf 16107995248) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 46732801155093) (lf 15436144742) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 119311441764553) (lf 8255266875)) (node (node (lf 86322065875085) (lf 100067101294636) (lf 86322065875085) (lf 86322065875085)) (lf 4362510365) (lf 69825498701911) (lf 3522821)) (node (node (lf 10699336765825203077155) (lf 117660629778496) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 117111747322053) (lf 66527500754985) (lf 3391803))) (node (node (node (lf 95118293082253) (lf 3506545) (lf 95118293082253) (lf 95118293082253)) (lf 1053937981860438178) (lf 62127843385361) (lf 13577312604388730732592)) (node (node (lf 47830836387863) (lf 109961363914776) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827497320592) (lf 136903761928345) (lf 14093884496544902529086)) (node (node (lf 6375596055) (lf 100067638165556) (lf 6375596055) (lf 6375596055)) (lf 35738356211743) (lf 53332690051153) (lf 3211543)) (node (node (lf 99517145063587) (lf 16912449603) (lf 99517145063587) (lf 99517145063587)) (lf 1646665) (lf 132506789388457) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3391829) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 16107823216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 630851) (lf 62129722466349)) (node (node (lf 5435957261) (lf 10201653272) (lf 5435957261) (lf 5435957261)) (lf 7449468967) (lf 1531270608053633044) (lf 8523817079)) (node (node (lf 1261025489527685128) (lf 116558702215196) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11437512784544503578646) (lf 53332555702301) (lf 141304224751857)) (node (node (lf 53330676293661) (lf 12214460470) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309471) (lf 1925283) (lf 3211559))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 126458199326806) (lf 57727649128487) (lf 57727649128487)) (lf 5436448781) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 13422878792) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 12618104422856248672278) (lf 991336)) (node (node (lf 10404369013426501148690) (lf 11274936360) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550750362) (lf 139103053717709) (lf 3195139)) (node (node (lf 106113677893777) (lf 123157785346106) (lf 106113677893777) (lf 106113677893777)) (lf 140750441922720) (lf 15638257831) (lf 3391797))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915941000) (lf 131956831289446) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 778319) (lf 140203773485287)) (node (node (lf 117108525703317) (lf 16644104312) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607919) (lf 136904298930391) (lf 17181941996)) (node (node (lf 121506840682645) (lf 109962706092076) (lf 121506840682645) (lf 121506840682645)) (lf 8389140509) (lf 105785658228184424664121374) (lf 3211529)) (node (node (lf 11476983971) (lf 131954281152576) (lf 11476983971) (lf 11476983971)) (lf 116561924391109) (lf 62129453998121) (lf 3326269))) (node (node (node (lf 112161729937549) (lf 3424627) (lf 112161729937549) (lf 112161729937549)) (lf 59926403915789) (lf 123709085556881) (lf 141303419347177)) (node (node (lf 84022336846697872777953286) (lf 15302066200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187603) (lf 1794139) (lf 141304358887615)) (node (node (lf 12819112095) (lf 109963242962996) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 1585320401457348640) (lf 3408153)) (node (node (lf 125906229436579) (lf 117661166649416) (lf 125906229436579) (lf 125906229436579)) (lf 44535120453641) (lf 136905372803273) (lf 3424585)))) (node (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 16913129596) (lf 100617059377319) (lf 100617059377319)) (lf 876635) (lf 132507057873069)) (node (node (lf 5436088337) (lf 11275395112) (lf 5436088337) (lf 5436088337)) (lf 11879702695) (lf 121510599237781) (lf 8523800679)) (node (node (lf 119307280507017) (lf 126454307012636) (lf 119307280507017) (lf 119307280507017)) (lf 104465886920854) (lf 123709890978005) (lf 141304224686273)) (node (node (lf 53330676293649) (lf 123157516910646) (lf 53330676293649) (lf 53330676293649)) (lf 140200551833775) (lf 15906676901) (lf 3408169))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 10920688686960707141640) (lf 139652339056726) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14027432133) (lf 69826572574827)) (node (node (lf 29138736029715) (lf 14228185172) (lf 29138736029715) (lf 29138736029715)) (lf 26941055115281) (lf 119311441649815) (lf 17181909208)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 4362559517) (lf 9298167940976811344076) (lf 3285391)) (node (node (lf 123708011454617) (lf 136351925076026) (lf 123708011454617) (lf 123708011454617)) (lf 565315) (lf 16040911047) (lf 3522869))) (node (node (node (lf 756688309946753158) (lf 3285391) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 10994736881380318609451) (lf 136355548954736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1827023) (lf 9372026984762365821102)) (node (node (lf 116558702772373) (lf 85772107743256) (lf 116558702772373) (lf 116558702772373)) (lf 106114751766673) (lf 123709622493385) (lf 140754468831452)) (node (node (lf 990879889489084556) (lf 117659287601196) (lf 990879889489084556) (lf 990879889489084556)) (lf 8388976669) (lf 140202833862815) (lf 3162383)) (node (node (lf 24741763391523) (lf 13422362691) (lf 24741763391523) (lf 24741763391523)) (lf 56630687899719) (lf 136904835916005) (lf 3440961))) (node (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125901) (lf 8855446076609906966728) (lf 9445818464107210014896)) (node (node (lf 118209782161559) (lf 138548666662936) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 6107586587) (lf 140754602934462)) (node (node (lf 12819095703) (lf 117659824472116) (lf 12819095703) (lf 12819095703)) (lf 69823216672815) (lf 123710025179297) (lf 3522841)) (node (node (lf 125906229502117) (lf 131954818023496) (lf 125906229502117) (lf 125906229502117)) (lf 12101532526851584983048) (lf 8855486620552901755048) (lf 3162443)))) (node (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 15302557780) (lf 127005875364007) (lf 127005875364007)) (lf 1925325) (lf 139104396091621)) (node (node (lf 11879456909) (lf 12080701492) (lf 11879456909) (lf 11879456909)) (lf 12819226795) (lf 118761551593620) (lf 7986798647)) (node (node (lf 972865490711134356) (lf 139648446742556) (lf 972865490711134356) (lf 972865490711134356)) (lf 104465886920854) (lf 121510733455517) (lf 141303956119745)) (node (node (lf 106113677910173) (lf 136351656640566) (lf 106113677910173) (lf 106113677910173)) (lf 9371810785588483047582) (lf 1892455) (lf 3522857))) (node (node (node (lf 22541666164741) (lf 3539297) (lf 22541666164741) (lf 22541666164741)) (node (lf 10920940892388331929608) (lf 136354475212896) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 15906480325) (lf 69826572574767)) (node (node (lf 29139004497941) (lf 15033491552) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 118761685827734) (lf 8523849851)) (node (node (lf 85837127537679366701088780) (lf 136350717116456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8389091381) (lf 9298167940976408625308) (lf 3424517)) (node (node (lf 8265006124671490523280) (lf 109964048269376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 46734412161093) (lf 66528037642343) (lf 3473719))) (node (node (node (lf 24740152582149) (lf 3408241) (lf 24740152582149) (lf 24740152582149)) (node (lf 129204227498147) (lf 139654620758136) (lf 129204227498147) (lf 129204227498147)) (lf 62127843418185) (lf 13577312605488510992464)) (node (node (lf 17044108140563) (lf 100065759117336) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607913) (lf 136903762026649) (lf 69826975227967)) (node (node (lf 4228128799) (lf 131952938975276) (lf 4228128799) (lf 4228128799)) (lf 35738356244535) (lf 9371954918371161129118) (lf 3293455)) (node (node (lf 24741763391493) (lf 1867843) (lf 24741763391493) (lf 24741763391493)) (lf 127008023060679) (lf 136904835915945) (lf 3547567))) (node (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 8707655931444491223180) (lf 5839167571) (lf 9445818463007429755056)) (node (node (lf 963870386419851398) (lf 98966515908636) (lf 963870386419851398) (lf 963870386419851398)) (lf 1482916) (lf 14967070875) (lf 141304359002353)) (node (node (lf 1318945) (lf 131953475846196) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 9445746397716005126304) (lf 3391773)) (node (node (lf 1368103) (lf 14228774996) (lf 1368103) (lf 1368103)) (lf 119311039013061) (lf 13355992209000642732074) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3260753) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 1867983) (lf 56628540153895) (lf 56628540153895)) (lf 8560262142083443769480) (lf 1925291)) (node (node (lf 927837191354318982) (lf 3506559) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 51132995510293) (lf 1007667)) (node (node (lf 18143619751945) (lf 109961632350236) (lf 18143619751945) (lf 18143619751945)) (lf 34638307581975) (lf 53332555767885) (lf 141304358969537)) (node (node (lf 35736342732825) (lf 105565330604086) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117039) (lf 1876131) (lf 3391779))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 139652204838996) (lf 26940786663461) (lf 26940786663461)) (lf 1679437) (lf 132507057627309)) (node (node (lf 11879587985) (lf 12886007872) (lf 11879587985) (lf 11879587985)) (lf 8781505959783715651750) (lf 52232641372183) (lf 991350)) (node (node (lf 10404224882845128286226) (lf 105564391079976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12752216234) (lf 139103322218701) (lf 9482770504547611443392)) (node (node (lf 88521223381137) (lf 13893058618) (lf 88521223381137) (lf 88521223381137)) (lf 141300197744801) (lf 108203214782563847118569510) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 3539303) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 16644866168) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8707854109071898083468) (lf 140203907735787)) (node (node (lf 46731190509573) (lf 16107044871) (lf 46731190509573) (lf 46731190509573)) (lf 132503030849709) (lf 136903762043093) (lf 2072701)) (node (node (lf 121506572230805) (lf 102266124582956) (lf 121506572230805) (lf 121506572230805)) (lf 8389140533) (lf 53332690001951) (lf 3547567)) (node (node (lf 11208532131) (lf 123158187999296) (lf 11208532131) (lf 11208532131)) (lf 125907840344261) (lf 57731273269289) (lf 3195197))) (node (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064422562) (lf 62128917192721) (lf 132507192107241)) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 9150593986187843240136) (lf 14093884496544902398014)) (node (node (lf 86441664369572614550798358) (lf 102266661453876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956087) (lf 53332690051105) (lf 3227927)) (node (node (lf 125905424130211) (lf 13422420040) (lf 125905424130211) (lf 125905424130211)) (lf 44535120453701) (lf 136904835899593) (lf 3342663)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 16643981391) (lf 96218610196643) (lf 96218610196643)) (lf 745549) (lf 13429788191944845393964)) (node (node (lf 2214731785) (lf 10469212167) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 12544200348022960848916) (lf 8121147495)) (node (node (lf 1261025489527668744) (lf 117658213859356) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11437512780695877238806) (lf 68725987057693) (lf 141304224751841)) (node (node (lf 35736342700049) (lf 13893025846) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866551) (lf 128658297356450) (lf 3309863))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 131955757547606) (lf 57727112241161) (lf 57727112241161)) (lf 6241755205) (lf 139104127393965)) (node (node (lf 1812111379) (lf 1105999) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 12618104419007622332438) (lf 141303956185305)) (node (node (lf 102815008792731) (lf 13892911144) (lf 102815008792731) (lf 102815008792731)) (lf 104466155389082) (lf 121510330736797) (lf 3219847)) (node (node (lf 123705863938193) (lf 15302344762) (lf 123705863938193) (lf 123705863938193)) (lf 1153027620231053472) (lf 131407277777095) (lf 3424565))) (node (node (node (lf 110511187435657) (lf 3162479) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (lf 909391) (lf 140203773452463)) (node (node (lf 117110136316053) (lf 16912449543) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 136903762043081) (lf 17181941980)) (node (node (lf 121506572181645) (lf 11543371820) (lf 121506572181645) (lf 121506572181645)) (lf 3557138461) (lf 123710025195735) (lf 3227913)) (node (node (lf 1368227) (lf 136352327729216) (lf 1368227) (lf 1368227)) (lf 125358017413317) (lf 66527500509225) (lf 3350935))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (lf 90673421184014633310388236) (lf 132506252353737) (lf 141303419347121)) (node (node (lf 84023517438318590189256710) (lf 126454038577176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959873587) (lf 6376104027) (lf 141304358756543)) (node (node (lf 10671579287) (lf 12080242740) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 12986944728738600452128) (lf 3424537)) (node (node (lf 99517413531813) (lf 123158724870216) (lf 99517413531813) (lf 99517413531813)) (lf 44535120437257) (lf 136905372803241) (lf 3457353)))) (node (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 17047347326) (lf 127005875314855) (lf 127005875314855)) (lf 12175328519692063703106) (lf 139104127639781)) (node (node (lf 5436219409) (lf 11543085063) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 120960776315076) (lf 8523800663)) (node (node (lf 119307817394325) (lf 131951865233436) (lf 119307817394325) (lf 119307817394325)) (lf 12752183462) (lf 139103322218715) (lf 141304224555201)) (node (node (lf 87045020344130017658339344) (lf 15302311990) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551833759) (lf 130307766132933) (lf 3424553))) (node (node (node (lf 13745036271621) (lf 3473761) (lf 13745036271621) (lf 13745036271621)) (node (lf 10920940892388331929636) (lf 15302656096) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 14832771277) (lf 62129856929839)) (node (node (lf 46730922074131) (lf 14362001415) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672361) (lf 122060287959238) (lf 16712007896)) (node (node (lf 2214830101) (lf 15302197288) (lf 2214830101) (lf 2214830101)) (lf 8389140539) (lf 8265136760400524181660) (lf 3326211)) (node (node (lf 123708011454609) (lf 138550948364346) (lf 123708011454609) (lf 123708011454609)) (lf 581699) (lf 16040911015) (lf 3359031))) (node (node (node (lf 900803498022609030) (lf 3309935) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 96218878664867) (lf 138554572243056) (lf 96218878664867) (lf 96218878664867)) (lf 1958095) (lf 1974385)) (node (node (lf 116560313385109) (lf 92369177608216) (lf 116560313385109) (lf 116560313385109)) (lf 132504104607917) (lf 136904298930389) (lf 2089087)) (node (node (lf 990878240020267148) (lf 123156845821996) (lf 990878240020267148) (lf 990878240020267148)) (lf 11658900732827557789724) (lf 140202699612375) (lf 3211535)) (node (node (lf 29139809902627) (lf 14227767363) (lf 29139809902627) (lf 29139809902627)) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3473729))) (node (node (node (lf 1187975) (lf 3416479) (lf 1187975) (lf 1187975)) (lf 130303739076749) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (node (lf 118209782210711) (lf 139648178307096) (lf 118209782210711) (lf 118209782210711)) (lf 3557187621) (lf 104576584825608357357961242) (lf 1153061708313116862)) (node (node (lf 14966579351) (lf 123157382692916) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 9445746397716005191888) (lf 3195163)) (node (node (lf 810742502202319010) (lf 136352864600136) (lf 810742502202319010) (lf 810742502202319010)) (lf 12101532530700077023240) (lf 1925227) (lf 3195211)))) (node (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 126458065109076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1794255) (lf 132507057823949)) (node (node (lf 14026940557) (lf 12214255623) (lf 14026940557) (lf 14026940557)) (lf 16040452267) (lf 120960574849172) (lf 7986667575)) (node (node (lf 972861642219094152) (lf 94569274638376) (lf 972861642219094152) (lf 972861642219094152)) (lf 1531963) (lf 139103053766813) (lf 141303419248833)) (node (node (lf 123705863954589) (lf 138550679928886) (lf 123705863954589) (lf 123705863954589)) (lf 1581121) (lf 61029808136231) (lf 3195179))) (node (node (node (lf 40133852209157) (lf 3359079) (lf 40133852209157) (lf 40133852209157)) (node (lf 10920940892388331913224) (lf 138553498501216) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 13758931085) (lf 69826438324327)) (node (node (lf 46731190542357) (lf 1867783) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446929) (lf 999917878962077846) (lf 8523833451)) (node (node (lf 88521223397525) (lf 138549740404776) (lf 88521223397525) (lf 88521223397525)) (lf 3959791645) (lf 1826911) (lf 3449251)) (node (node (lf 1335331) (lf 12885549120) (lf 1335331) (lf 1335331)) (lf 46734143692805) (lf 62129454243913) (lf 3506487))) (node (node (node (lf 42334217707533) (lf 3441009) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 139654889193596) (lf 129205167038635) (lf 129205167038635)) (lf 62128917192781) (lf 13577312605488510992432)) (node (node (lf 30238247673875) (lf 102264782405656) (lf 30238247673875) (lf 30238247673875)) (lf 132503030800529) (lf 136904298930377) (lf 69826975096895)) (node (node (lf 6375612447) (lf 136350985551916) (lf 6375612447) (lf 6375612447)) (lf 35738356244527) (lf 9371954918370892693662) (lf 3326223)) (node (node (lf 29139809902597) (lf 15435874371) (lf 29139809902597) (lf 29139809902597)) (lf 963883583378350214) (lf 128108608430249) (lf 3178821))) (node (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 1062946280693907596) (lf 6107603027) (lf 1007735)) (node (node (lf 1253401) (lf 100066027552796) (lf 1253401) (lf 1253401)) (lf 1482900) (lf 122060556427418) (lf 141304359002337)) (node (node (lf 35736342749209) (lf 136351522422836) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117051) (lf 9445746397715736690848) (lf 3440925)) (node (node (lf 30239321546787) (lf 14362992726) (lf 30239321546787) (lf 30239321546787)) (lf 8560262142083443769540) (lf 16040960235) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cbe1a28b2e963f2e442028407078e11ea0d1c03b03462c7c5a5896c963f00ec01a8ae3006222b458f88c097e71064228845317d30f4420041a381b6024c047803b002e006c01a81a3006200cc44e88ad163e2c9445a8b7f16fa138445e41a38076068c54a89f097cf29c418041a381b6024c0478089002e006c01a8be903462f9a5f8c25b065d2fbe1ee84bc97db2f4c0094beb8d221a9a0d1c1ef049a2c940d14be9965e2b8c1a4894297cf2a544bc41a3952a281c50e8b7d146e138409081a3168e021c14a824897cb2ddc5904bab97562dfa5f1c34912bd2d3e40788710efd2cbe01d8037165e23945a78be18bd623b25efc38506312d3e01b8b2f11c22d3c1678035111a2f761258b0b04992d3e01b8b2f169e0d3c46c4bdb906615c25eccbd511cd2f5e4468ae297ab136435b4bd383c60b0c1078246965f2cbc5e3c8a7152a27225e1c20f04852eae2038405078a11ea597cb2f007600d41678bab115a2f1c4fb8bc30b762f3c4c5801317a3078c1088242979f1a4c3544bc3915a0b3c5e14bcd85ce0bea5e3c03b178e2f2e2f489f0979306d42718120978f00ec45682cf006a2f0e5ab824c97572cbc09a8089006a2eac2f588c1177d2f061c286f2977f177c5e082cf177e09045e18bc58422004a5e1caaf00d52f0603f8bc1041e004a5e0c07f177f0b3c5ab8242977b021c0d08bbb87060ea25dcc41908a2114c1e88402976f2eac2dd85df14ee2eda035c27904f611140354bb792f61a3c3544b2b8bd62caa5dac37d010d2ece2728bb181b2047a5d7c97f175b23345714bab859e093412581e3175300c40094b99842a2e625d3c21106292cde17a8b36974b0a5c5d1c16d010d2e864538a94973f004c5cec21106352e6e0908013034208440438b9987020c525cbc34f12fd2e56164821504952e4e3a087b09723114422984068f031d1c3c04b2f80762cbc4a6834f166d2cbe5978b8f91322a544ac4b8d8592021a597c0db0126023c00b801b006a2cbc1a78b8992f2227454a4b2f97122cba5c5c1e505f92e2658f803115292cbe5928b2f16fa28725b2cb6509212e1e39d88330ae52e162728b838be61ada5c0c4e50d6d2dfe2038405086a0f425becb550a162d925bdc73f10692de606c811a96ef11f42464b758c420b5c237871f0cf92dce31286cc96e3160c4774b6f8b0625ea5b6c76516d721d43bb47a390ee1e8a5b4c8c900252d9e46680129663138426d84d112ee25cc4ba850b16622d962b98aef95de20325b1c1ef06010b7616e82cf05a6273216ec94905ba25725b0c89d00252d7e49b889515292d7631586cc96b707c42f5824696b322640094b5783c6004a5aac50b09211e7e43a879e96a723b44468a948d5716ec3554b3792da2cdc17e4b518c561b4a5a7c88d15c6236a35dc4e50d752d3638686ba969717ac4bc4b37966e25b25a4c70f0d752d1e5388978968b1c4435d4b4389ca136c5114b418b7a1a9259fc8b513fa021a59ec4e509b62cee3538a229673229c0094b37915a29c259ac8a300252cce0f982fc965324d45948b32965f28dc5978b3389c20482598c47d091d2cbe4e481b5146d2cb627081b502412cae2f98a469653249c0da8934964f0b741254b25819e136c08f4b2392d22604388897e964313942688a30963f17ac0f98248958f185c5634b1d8baa1ac258dc6e316332b944184b1795321e4a58ac17302652c4e21d83ce9623131c35a4b0f80262c360e582fc9617071c0094b0982121ede3db887f0ed52c1e03a84170eae2c1643a87f696070c5c18d817501f52c061dd849c95ff149424d4afd8bc21ac2543c6cd0d9e186c5434afb8a621b3a57cc5e10d652bde2ea86b295eb15b4579c7d9107320ec41c4af189ba1ada577c87710652bb632f86e315d72b9442d4ad583ea0bf2561c3a510fb2b0c43e47db8fb62b54373484190e22102574c0cf05fd1f063a387c095cf142c0c6856c95cb21fc43e4ae394e20bf2570c84110e2220a56fc32715bb07440094adb907e168a56cc16f01f12b5e09884fe95ab1d1c4444ad38a621b4a568c8830f7721c43dd4acf842e0c5c2dc8589054a1952566c4ad1597220c564c87110352b1e3148424958b160c4f94ac390fe1f42560c5290a3210923dac7470f692afe3d68abd90ee1db255dcaa50f651d2e03a804b0eaa21cc3a54ab9825e0ca255bc0d106052ad634e85a29567096c009428380ca0a0a3afc7e70e7301d439c875e956301940564aaf839a088a556c169010d06960d281b7010d2aae2458aa981660bfa553c47d0d152a963a1881295470a0c13f81c904cd2a8628a852108492a7e26e86b4953b21fc41f4a9b8fa22a6643f87b6952f27c44568a958b0e004a549c1cb0b1d2a462f786b2951f21c43ea4a8d801e01d439688750ead2a2e340848a8e63003c399873095131d1c3ed4a878a3614b42124a858c3a1b32541c87710192a0628b8527084929fe059830294fb003c20b873110de1fe253dc4230a751ebe39f87ae8e6f003c39c873694f321dc3d647a780ea0b043aa88730f4d29de0f782fc833f06bc0cf808694eb06c41d74a738c961bca538c1e5002529be0e4801294db081c2d1463b8a3e14cc212420b841618ec2d1436581d6151c1b284ad0d120c32535c45f0a1a15ca534c9990b7a266a533c3c9092d29964da8a638666257a530c6a3139d) (ReplayFast.packedGroup 6 0x1c4416783b3075606841bd80868347055c06d808f0076022400c80170036005401a81a3184e036c19084db02422e1450888cd139e004c0d080870592083c12181e3172e257a190c0db0642288c4e78b2d147a142c09e877f0e7e203c5f28bb08643036c5d941a381b600d40d189190be6307c5d9891883470d145c2897e82af036c01c8037006a068c27888f911ae13d449081570196249c0d4811882af00d401c80db09e200ec495803711ae13d449081a311f2032c3998089064224c444a812511f2235c065801309b60c0c0f4891f02ae14c41a5893e82af055c25083c500d91cce49e84e5023d046e26d811a89eb00e401b84f111ae068c47c8777124e06a45a3893d007624ac06d80350e661ecc3a1881309ea24c459e811b819a046a3bbc4f100721dda5a5c5ed0d611eb61e484a08eef22540928091011e2d2c3d6873b0fa61ddc0094b47807200dc27888d7007624ac27281a311f2225409280db0122023c01a81210352004c4938b4b0f5a1cec3e98777874a0d0c198835b123e2fc449246d58a561b3a278c03709e22f5c36a432183460244047803700de000c00084f5186a2034076873b0eca1f4c39783a50eee0c840934b2b8a122d92278c6d500762cdc06d80350daa2d1c065811f09a22c9408c81ab0076068c59584f1180722d457144f18346024c047803700de13d4406873b106613c4353869114512d1e01a803b01b6068c36a8b2b120e2c9448684f5101a1cec41987d3034600ec48380db01260244047803700de00d42788c3d186a0e9447f835b06312cae59580cb023e2cdc2728bac9657241c5c289188dab2d1c01b8b2b11b61ccc3d98743102613d447387ad0e7620cc01d88e50346024c047806f09e223ac26a86d489e3000c00084f1186e04a2278c4f309e215ba36acb47006e2cac46d87330f661d0c40984f511ce300c47081a311aa00ec4728125011201bc01a800300021b5447a8c3901da1d943978777067a049a61cc125179e16ec29281b1111a05540098bb9059e23b403683c908d6102236ac52503621c5c36a83b302aa1114167806c980700dc0928091011e2d2c3d6873b0fa60e941988c02968f2cac0d180db0126023c01d8089006a2d1c61c896912da23f459681a912ee048426d84d112e625d427a8c3f901a1cec419889d12e215c42b985450a12260c6198980977730f460d89c7132a255c50188bd03522e641678bbb010d30f64818b2d122130e60d180db0076022401a87330f661d0c40984f5179626f448389eb0352033408c4bcb967a2f2c61c4b3d89b6134459e869114312f2e08f8121019a2f2a61cc8911216240c48684db17372e6c09088ff002606845e780870b760b245dc4733834600dc0378019002e000c0008bcd05f603b41748767024e1ccc3bc4a879222246c48e88fb0dfe2a1a27ac1a3006e01bc00b801b000600045bb80ef0eca1cbc3bb812909ea13c42474b47965600ec5a38c3912d92d1e5958b4709a230e461dcbeb12e92d1e5958b470bd630e44bc4b4781b600d409081a301122e4461d889d11fa066c0098087041e09240f38b4698772cac61cc1a3006e01bc00180010662049c61bc7770e5e1d940768c358d261a9a5a2c3430662251a595c1a301b6024c047803b006e006400b801b006a2cac5a24c338e020eb4618c3870712021a5dcc24b038e09325c3c7110d652d1661388e511c2236c47985f317aa239c5c382fb0f661d0c4098bb916892e1e17382e918612d165a286b911ea1c744758509170e0bec19e82e71863237c46e8c2f86f20c625c3cb870f59309e61389f71232273c466897f035204845a18be50026204c3a187b305f60b9c174899d136a2e9e1bc8ba6984f2e1445689bd12da241c0d4812109ba134c4f589ed002611f424688130e861ecc17d82e7173a262a5e5c1a913852cae01d8b2b12da2f2c4fb4bd389ba309a5e5c037007623940d1890701b6022401a8c2f17962f4a617c0370076239400b801b09ba134c4f589ed08fa2d2c5eccabb09192f4e45689e90242066c009808717a60d0c4a64b2b806e2cac46d88f30be62f62616c6fb0d612f6601b8bd9006e005c00d8b4b0f661d0c4098bb90d6d30ae1a388f49773133c246847d11d12cae5958bb89853136c613c0cd023d2d2e0d1803700de006400b800300020bec19882e71696049a612c38f0631308e1a1834712c12ee60d180db006a307c5dc4c218a62126a60fc4db023e03345c089189773068c09280db0122023c0448017003600d45dc4c1d8b1a109260dc4e1035604825dccbb916861adc5114c1992fe30561a38a5a853b0a740434bb9982a2e440908bb90d6e2464466819b0026021c1078c1783ce092260ac4e517ca25fc406873b0fa60e94198835b065226d25dccbb902422dfc01986b7123225fc0cd8013010e2f4c609c34312bd304649e8c0f8bce24da606c5bd181724dc604c58312712d7e0f48302834700e40d18b5e980f004c5f08c058692247a5f0c1e905f91df643b877c965f1c0c35841a3807600dc0d188e517c22cba601c35b0652237a600c5bd16e32dc44764b2f806e068c59788db111a00d4538824917ff073c0094a818d9616145404bfd887a10ec3654b4989be2d225fdc61d0d952fe631586ca97ef19243794bf589c2134450d8b7714512db631286ca96972db407641a38346)) (q (ReplayFast.packedGroup 6 0x1bc49884db0e7d1cbe01c8001007624ac01b88d7127a139460886b68d8b09645d946ab963e2eaa27fc55709fd19ce32487090de5138631c865c853b182436942578e021b32107c3dd0981066e06a82fe82f70c940ce8259010d000601b800116a5052e0f780d5060505163fb841682830344610407387160c9a001c6fb0d9d00060ab80db011e00ec00b801b002a00d4000800300e6032c08c81a901db229c5714073966e2c945718891114e22d459688bd00df2d542858b4e80070004250800280d728fc1a58956800700045718891069229dc44c400182f6036c01d8089006a00044f488ad12da000c4de806b120e004c10789a50672253416781e31772090c2dd8211179e262a035c9bd115a27a419d89a5168e0d3c4a682cf064e0ca41d482591559000e1a289070662269445689e9068625340a081450231000606d8093011e022400b801b006a01ac0a5800112d2306c0d48977023604844b984d112ea30fc5bb400182f6036c00c8017003600d40008031114e06a408d8121116a134445c869116ee204c3a187b3179a22840018ab91145000e018833911320b3c355824a800300d400d801700320224047809301b605ec14e84d109c204d45e589ff006a006c00b801902f60a7427084d10112023c04980db14c204d40378003134e280c0098339000101be1a88b2b16b5000e01a801b002e00640bd829d09c2136c2688089011e024c06d819b14c204d4339833916b6004c000c2e90126023c01b807300de006400b801b006a001c001800104ae202c40688130e921cec3a1886910661ecc2b88573179a13bc28380ed0eca1cbc3fb84170d8a2ec43488aa6976325544c982cf17a12d6e26d8bf5177620543da8bcc94c31a844e289a300261a445bb8339102625243a181e30f662f344c38211049216ec530419b8352066c4e089c3138a268c0438b770672204c4a4874305861ecc5e68987042a2d6c4e44ba787220e4c04349ff9762083c4ff801316ee204c3a187b3179a2e9c4c7420f968e083a5d8c9c1138e27145bb880d1026083c39d874310661ecc2b88bcd0a8a261c1c789d28ce726dc4d689a9135630cc5bb89b9101a151439d8bda853b036c0448035024206a44e0829d12920ce459889a2828b051400944f58dfe0c862a986f482db0dbc4e9414b80d605ec06d80890032005c00d8035029605b42688c3a82db05ec03580350036005c00c808901b6052c5d884f512cd05060cd8087058609640b68141064113d644e8971166105160f1825b065a04bc0a284f5010d083e339820e976704bc0434bb182f601ac01a801b002e006404480db029622744b8833312860a76090819b05392e6e29586ff0d9d2e5e12d832c86430c840094b65819a30820a5c14b16ca13445f588b896cb047c06688b516ca00cc5bb8b85897a22e20a5cb3d02952df61c68318967b2cf45b2c8130e861ecc17d86830d4d2cf659e8257891a1a04353414b8242047c0cd80cd0296095c5988b910bd62fca598c121023e04fc0b642578662269c5a28013010e078c12b84f5858609e2035c17b01b6024c04780890032005c00d803500d613d4448890b11fa240c59889010e7e2d9440987430f662f3461788fe9663240c0bd890b1122036c0448019002e006c01a833911f60b3c5988b6510261d0c3d98bcd11fe2e645de4b6589b613444868b77121d2cc6481890b11222e6a27ac035002a006c00b8089011e024c06d815702f601ac27a8971113a25a45968bb712ee250c598873f09b613444b989750a162ddc5a7cb4f02791cfe39f812096630cfc4b344f5806a006c00b8089011e024c06d817b00d613d401888a7069e22641678b5b11812ae61bc831489eb00d400d80170112023c04980db02f601ac19d834f166213d44e08b2d14062ae426d8b7d13f913d627a81190242136c06c4b4786f62ed227ac4f512921cfe0d0808706f619ca27ac4f509c21cfc0d0808704b20dec193473f8e7e06ea598c9a71346251c59689ad1662021c0d0812109b62df44d44b3193462efc5f64ab992a227045df8b908eff1514373477795660c9a39fc16902d91cce559832c80d701ac47e890b11220cc41a1890111f613d42688beb121d13d6090816d02d20a7604380130586078c5e1416d86520cb40b6829c80d70d1444e833512ce0d244a18b31024225c400981e304b60cb4035816903470b0c043417b8076068c0bd44a181960bfa0d1cb37170a2eb20bdc0db0126023c01d80890032005c00d8035034604d427a817b12da27dc5e989eb115a27a41a38331068627e44d2894d0942138c26989ef13da11f4246880d0e7620cc2b985710a02151436786fb13f505ee01a801b002e006401d81a3026a05ec27a46738026098419344f581b6309a107cab9010d05ee0d180db006a30a401a801b002e022404780db0346083c60d8a3d12fe2334508809314460cc41a189b512be12845908be5101a1cec41985710a7e151452e84f5010e04bc0cd839302f513d612c8391064d1286090811f0336052c043801304c20b0c190c1e304f1083e2f984e5023e128460d80cd041e00c4019824b16fe101c3398b1e841f1394090819b0be62e440438013041e072c12441a3807602240d1832089e308541c58314894317cc35d432192da241c4fb8345137a22b44f4833b06a60d3c4d289f9129a) (ReplayFast.packedGroup 6 0x2b421b853509f21a9c349868f0dee26642688a02836f06dc33986a6836f06dc679846f005a1b1c242841f19ea06dc67986c7090a14e416b81ad0d8a0eca679cc35128911be0db86c7090a107c29c82d708de33dc1d586c58e1233ca339c68d0d261a3c4d08673133105ee29c841f0d8a050c0bd4cf983fa18cc2dc4cf797e233d2237c2d7035a11ba67acc3119e71a9c620c68d188133c6363848519bf06d41d44bf1986a22825bacbf100251b1653a86c5088214d2558c2e717751b1620f853914ea14d422181510d8a09fa53ac4fb0651107e20c841f0a691bde3488693132514ee4d689b90a8a26aa237c473156106de24286c70e3e11bc29d82d70e3e06dc37b81b106a60cf41d58891168e240237bc2d70e3e0eca0dbc1b7076511be2378b4f12c511be38f846f0dee19e61a988fa88df1c7c24286c70a761c7c23782d70cf21b1c24285630dae2dd419e835319be0dfc53a891299df0dfc1d74cdf95822402663c5d90c9219ea662c35311fd1bde23789511132146456086470dee254466f85e312b12b6e43f8ada8a77106420f8cc5026a14ea662c2d7121606c41d946798c8e185433c4cb78996331a5bac2d70c42178c33e8cc516ea11cc29c88bd148230c465b819d075d33b64d18ceb84be0c9a0a4c149065933a661a898699cf160c49b4ce588fa122a671c9970b062662670c8c50025337e33d867d088217fc21241b5835206d429c4cdd949a160c5224cdb8b06292a66cc58311d92fd63468bf499af160c4e44cd584c60cb2669c3830702021a663c70b0aa6331c2bf4cd183b624da667c031006616e2666c553096d332e66585cf0b8624e2665c92b0b8a27ca1cbc2db17190e561ca8397010d332665289c8998f11c461886f494f7107453d4cc588ae114433d4cc38d1e3292660c47d095d32fe18c8cbd805e004a65dc583132d2f760268bdc9973172c3524cb7810e192c33a86790bc610dc23b453d8b0628e229cc53d083614e265ac0f3063132ce51c8cb18b0628da657c0f5195b085c18d4cab81b612ea654c5831499329e4518086994b160c4e54ca381b614fc25d4ca183c6096c13c4483890615042554c9f8d7a1b9a64ec065034e056264dc8730e52003a3f0c86f0fc13266142830a8e9f21bc3a74c9789ca17cc0298408992b039c0c484ad16f715b440dcb7b1035324e529869d1341324651a869f1341323e16783aa991b1edc0864c8b9576122a5a6c5ef169932261a389d28ffb1ff420b4c878d6e321635a85ed0e49320e1a189629903292c2c18a5298ff118c1fb4ba386360c641508ba298fb085418b4b99906a15ca3b9c2151732036c08487730d5a20ec2dd87b317da091263dc4e50be6014c2024c798a12122a63bc5ed09be1ae2634c03518d131d6342848a98e7038c06f8a8c98e30bec344848a972714fc260479997261e62637c71d18db133435a4c6b8e362a42634c1fd0479319e1088b0298cb039c34f830c864b04bc1924c6387aa1692630c3a918bf0b5416280868edf1dbc438883518851dd6438876e8e8f1d1c3ba47578eae01d262ec0d105fd316e03482808e831d043cc4c59842e0c5a62bc6910d5131560be835b07591e5e438879698a707d41814c51817e309a627caf30ae51d0e0fe8773047a1d0c3cd4c4d8e1a2a42625c70f1481312611f8c47874a2a3e5478796988b2a3c3f64c4388c215ca620c69313411fe63fc8416987f0af4024823f021e2af63cc88630ee1203655e880c987b03d425e4c3b8ace042261cc1fd046d30de0c981089867134c35b4c2989a61ad2613c1891835307e2f386b0983701240874c1189c61ad2603c7110da12fd63478a5297e703d418c4bed83a60bea5f2c0c509191fee10883168e6b105c39a87fa97b7036c5f7436d84060db41854bd190761dca5e7ca8f0edd2f2e2698b1c9787097c1404bbf8b9a11841fb4bbd81ea0c6a5ddc69d040e0c2a5dbc02700520c3a5dac2070b8e08ea5d9c5e117631c6c359481790fe205a5d5c37906512d6e27d813296ab029c0434b5383d6004a37bcb1f0712155437b4b4f8d1a1a9a59ec0f3010d2cde1658086965322445944b318b16004a596c9131657160c48a4b29952a244a592c38517ed2c7e17082cd010d2ab61c386f2954f184c530c6230849280e1ee84b693ff1a3435247f5814e0a64043472b8e561fd420b49e98c721514374486990ea1cb2407c2bf08ce19920dec6990c72170453641b9837201e40de473f8122023c1d2417382e613f42ae46eb88fa12b2374c6eb0cfe1ba20abc6830d0e1b9a08dc6a70d1a292a037c5cf0d5900ee1518299049500de438880e802f1a641b7830c802b0d3447c40018072000408d803711ae128408d8039006e000446b803b1256055c06d808f002e006c00a803511f21cfc1cf8b29164a01ba39fc039000223e439f892680df01bc498474983ea24da39fc03900022254603811b8072000444a892f0112248408d893f068e249c0098351067a247c4928b470e5f096c193411b8e5e000401c8921006e235c01d892b02ae036c049808f0112006400b801b002a00d408d473b80e6021c12cc12f071a0ca208dc895125e1cec47c8c1b126a096449381a902360484619893109a22504499854516ee2bbc2b84259912a24bc1988925167a2cc2039c25900e51cee44a892f068a0cec4938b29124a))) (q (q (ReplayFast.packedGroup 6 0x21cc42747dd90e6209a0e2c7dd038900863ee80208f3b1f743ce468b90e21a2a39ec8710e791fb643887ec8ec321dc3b045fd90ee17f227bc87709ed1d7643b875c8f8b21dc3e2475990761d623d2c83b103d1e2641d87f08523218c148409990c602623c3c86310c11e0e43188428ec7218c3f7416790fe059a345c86d0d151d86435868a8bfb212c2fe44f7904613da219c7ff08650a463d28290838b1e240e2475d8f0e07120b3c78302cd02663b080988eb31d8c04c40758eba01d23aac75500e91d163ac807480431d14010473d8e7a00825e1c02718e52e962e68c3e86cb1a7c1b241b5889e06d23a5c0250e95082e34e820a96af133c5f74b058c362f0a00bc2ef002d0836014820c88d3112423443c3876a0f0a322c44f0c89152e226854a8a9b11342a6404b804a012a1edc02b07b50f6601583d887af00ac1eb40f1804e03c2077c02701dd2b661c786f88feb1c6463b447988ae1fd202ac02d00a9015e016805688a3114423c447788a211da23dc45108f511d6228847481f700bc07d40fd805e03f207cc02f01f12abe14d8aae844300c4110465388ae194a10fc031043d088e01882228abb11542ae465188ae194232ac4570ca9158622a85608ab711542ad455f88aa157a02cc02d00b12b060a38b5a82e711540b94869805e2b62414c70b0aa615ea3fbc47d01ce12b23adc75b00e9003e00788690ec9035e06b8cd2882f105c58288288e5b1cb400747c3840e08ea3c5c5cb14891dce29f86f88e530cf44d7471f90fe1f0a33cc509191518660538ba481af019406b45398aa21bd20f0c00f03c21ca4439878a81af035c0ac42c785b20b1c0434535914e1dda14ac62d0c3210920dac4170c8a1fdc43a885082a31b9431c8cc882930d440a88149129219e44a888990a720cf44a38ac10a7206d424286c7067a251c53a8317064e14d414a81cd083a09920dac1b50a0214e44a8889918fa23640628cdf05ee0cf44a38a750ee6247c5ab870b0e3e258c539895c994f14fc25b4773875205f40d6819d0ee6021a63ec53919e106d629c81b512a2226419e894714ea2d5c560cac1064e098c0094b578a02236466f895903a612143638535087611042cd85bb0d5906d629c84850d8e06d41d6453986f214e20a4c149088520fe07b831888870d4c594441f89f21bd20dbc441088609fa0a6c87f107e16820a4c151029a052419e81b705ae0b3c16282d5194e107c22b8c7d0e161bca20fc1b1036e0b5c16782c505aa329c20f83ad0e1632e403e8cfb16ad32e66808086994f0de41c1833d134e329a0dbc1b1036e0ea263eca0d142e29cc4974b5793722494539c68d1971107e67a89b2836f0cf41bc8385169e26e20a4c14d13822b040db8149052e054420f82d905a2273449385cb15660e3c4ff89d2883f229c4e08151010e0e3455942dd96ae09ea0dbc33d19d905260a689c115820b744e08149156505360a881b714e6053463e82cf1a120b543638485083e1cea0a6c1b702a2053463ecd03157300c40178ab8829b29cc0db86c7090a107c0a8814d1a0a0ea40d6819d010e31f4684c33d124a341e2e586ac998b086c0094a73836e05446628d0314e60b5c6834d03867a228a539c151036e33146828b4f0d8e121420f8d09035a067468180871a0e1c245394d09875e340c3848d07867a26ca682c3850d4e1a34681c33d137133161bc8cc51a0300bc674c0310629337e0628c8a998b1b1c242841f029a0b5439d414d8d8e12141bc814d0751322e35386830d02322c17d4b758d1e2d020dbc1b7169e274a0dbc8a702a206dc559c33d13451c86310859a836f0e3c3bb415186a206dc33c8351036e25440a88ac10b0a256229cc33d128d06de0a881b7186a14e4390487b8b921a8a29cccc5131e228429c898f1582052430c899690270dfc193453985aa0b140438b4716e90526560825f029209fa0dbc15113820d4c4818ac1067a268c12f8149036e0a0416ec619139106de4538b53139105461a8815119e505ee29f86330df105360d6814d02f5054635386930d1e26644ca81b713163104340867f19d20d4428086c705ba31e406288dd0e420dfc0a842dd902620ec43d86ad00de1b242dd85c9124618244cd82dd0e12192433a41519142121429c841f036a337c53a85350882110c0a8812f132e2d4c62f8ab287cf15ac1f384aa99ff160c462419780ea065c3aa88730f092ace559827a99fb27245dd8ca4996f07c42cd41b799d206dc3538693196e0d4c0d888fe99f70b541628087168e04bc195825f158132de34986f7188222844c78cb699ef18e42d34cf599d62b0225fc3dd097d19ce33989b0836f33a40db86c7090a140435386830cfe1a043498c4111ba0314245833d1026261441d837f10f61ecc35686c905f616ec4cb860903a6166c21d8a750a6906de1a881b719e5337e0a3832897e3160c4ad46c592b611be2c18958836f1b1c2428ce9083e14e41a881b708de1b145f882c50d4e1a4c4508721010e2dd60978b7497e30d4467481b70d8e12142378cde8eb721543ad4721867a2612362c46f0d8e12140da82d5075111be3638485036a11bc36282cf0e4200bc01688c9112a04842e584d118ae22e2390c6c7090a107c67a46c588de2fc43638485036a107c3508c310e420eca339c583135d11be36384850a7206d416a804f00ca) (ReplayFast.packedGroup 6 0xfe2002c005136e260468fc7e9066625825edc0350b062dfa5dbc5db1417133c3584a019776215e52885fb8b062922144c6c30dca0c8c14485fb00ea215c32248bb9776294458e8a489057178452447e997c2218a19fc7630ee1001619f8bdb000a0fe64d488df0d9e1c3c37d870d135a26e44d981930d320d9c15e83a50fa21f543ec8a99153a2b943ba87ed107206f469589b1134a34d40ab853f0a7602be2678a02800b001469288da808317342308041077e0fe2002c6cf0e1a1c3c1ae8005037e064c27982bd074a1f4454c81bf03260d7427982bd074a02bc1778c650faa1f643ba87ed107213cc69587e9099e25d45f0884a8fd325b43f3cbe1104d13ce4be845d97c22da20dfc977020f2f8443540af92e62f8442740058e1a1bec38782690fd20d743dc87bd0f7e2a643dd87c515061d043b18bd10f4a1f444418a01000a29046968a58800b0d7417781350d321b0c37286e7089e00140c985490a860e9415d82ad057a231c03a875b0f421dec05783230bf6094c0df8b68815f04a405780df0211001622786c30d320d7445d89db14760af431e86390c6a0e940bf818f0eaa01d43ad87390fbe1e8441587e7000a152c3fe847d01ce12bc1ec80490b9a0ef422e83f8800b0bbc20784ef09e60c8c129800503fe070c11a8049020e0f0c2484a01943634b451047e98df61fa43f5c6d30c56292a3f4c35d05de2eec632870d0e1e1a64361801706162edc06d80e30406347c6a087e903260e9415d82bd045a08ac6768a0b13c228bc5268d0f16ae030c4fa810f077e1dc43b183f48fd30bbc1ae86990616080c00b80e301b62edc3618bbb18ca276c5008a29147228ec5ab82bd13de0e9402485cd031e0404693875b19da0efc41583f50fd21fac5728a830dce1244277854a9a831f4457286e70a7e1b4c31584bb145534fe22f8b069a3f286c5108a19143e064c15e8b57074a27ac3e887d500922b943f686e7177e14fc1e984b897b7347c19f48a38fda20e4695433f867e228c5ed89471352237c69f8367000626e269fc2b30d9e1c3c37d870d135a26e44d981930d320e943e887d50fb22a6454e8ae50eea1fb441c81bd1a5626c44d284cf1a6a14ec0ab4bdb97b60ccc46c4bdb97b6228a699c70d1a53175c3594bdb86ba0bbc367870f0df61c3469787d10faa1f6454c87750fda20e46328bdb1a660ccc4a68d2912ae257469bc1931a552f6e5138a351482296426781931a5627ea451cd3717b6226419988a29a7b074c17e4d3791b20ccc46f4bdb8d9e1c3c37d870d17b634da69dc333128534e65ab896c9a6f251c4d489ad137226cc15981930d320d9c1d287d10faa1f6454c8a9d15ca1dd43f68839037a26c469589a51a6a055c29f8a030a7534d6632830d18fa26aa695c0490b9a118460d83f9090f121c2b94bdb860a0bbc1ae8d2f0fa21f5454c877518ca2eec6958d33146a2904529819307ba2f6c059815310d205cc25c4d3386ba0bbc5dd8c65002e036c199895516ae256a695c35d1a5e1f5c3c387d1153234ac4b18a4113f6296436982b308c21734698c6090cc934be199895712ba34b60c982bd074934ae1ae82ef002e319406d8d2b06662552695c4bd07c2162c4034d298666254a53fc1d314fd325638886fb13a61a64688850b19f6133c64a476f8312142c3b78c509a4f0dbc34c82ef002e343c1854d2597c22182691c4cf13f1347e68f89671a432f8459a4d1f866a23f468ecbe11091346e4bf8d1997c22d9a5edcbdb02112a2e05f810f021200f40218d190a1615cc2488449076a343c545830a9a33276c5008a411a1e31da68bcca30ad934560248bbe9a27322c4704d0f8406343a64ac9c508fa151464a4d058092342a19fccdf067e3412688c7110e1e271a682c95f12c2322c4a4433f9a0a26d419f89189a0b340c19f8d049a1b342c68680e7138910264058831092215cc1dd84590811343e0ff8bc29a1b0dbc1778d0b021e036c3b58a9917762d5c4e54d0b82161edc00b4d09877e1242682c9031916246a681c9a3191626da67dc0bf0e221c3c38689bd138e273428581890ede309a5ccc775173133d615b866499e301243c987e903aa0fdc1fc83b708960efc5e18203055608f20eac1ff03aa08ea676c44b0ebe0f6a66fccdf11f60ccc4804cdf866a0d244a34cb98e1a32d62eb86b099171c443674c7d81b62d5a63bc699061531ce4968929151930fe0b780fc905f1ce44174aaf83c6084418d831701e60e2c043804d05a2090a543c379075232d462f48b5871e0cba448c131175521fe220843d093d0cae097838d065521de1c78326858b0b1416a8b47064b0c94043487589f60cb2439c2e7061921c6173830a8c2b09fc30a842490df096c59c486d92162a1a3fbc69f0fed21ae45e801290c723440094861911a004a42ac8a10025213e45a8012909722e400948499122004a421c8c1002520ee4698012905b22540094827915a004a411c8b10849207e0118012900f00cc00947cf9152004a229c031155d0f8e22983e287bf114c1ef43e188a60f821edc44b07b50f6622583d887af112c1eb43db876e0f6a1ecc3b707b10f5e1db83d68f9b1f3c3e647918f9e1e423a8c7cf0ea101d641680748fff215440347f190de21223b3c86f0ecd1f9643787e4828b21d40a2472d90ea1cb23e3c8750f8d1d5643987548fdf)) (q (ReplayFast.packedGroup 6 0x188615e86fb130618844bd467d857a1bec4f989fb0c431a5431c86c306c61b9443e81be8acf0af4387856703a619f43bf864b013e18823bfc6fb037e0d8c17e89828cfb074c17e89768c971f6441c87d50fda1dd469b462183a60bf44b645678b0615342b3457d85fe02cc61b4567813e27c22a6c2bd0df61c3c02485cd047e1e6c3a08bd10f1220e43eb81bf06c634dc52041bf8e1a1c3c69783a5032606fa23bc2bd0df61c3c4ca89a103261b0c1b183a50fa22b9402e8ce287fb02bc4c9429d8a06141c3fe426d84da1b3a13ec53f08b215f2136c8df0e221bec47088f70d860d8c388870d0df62dc447088f1057a23dc31c85c100ba22143c3829d0cbd066631a8144815f1a5c3bf409f899e017e2ed86b680bb1a5431c86e4800b00140578a2513a223d44db8a5b05de017413680c500be297c04f8a3f0f9228cc34f80e7067629240cc830f040e099e2c18a508333039c23e87b90f7e2a0c5e887a50916042c08487f709de010c0af81990a9a1f743c241058e8a1f941ec409f91ea289406289b705de158c0828a57013e0bec2b384331465027e0e981db12c2292416b86210bc219d433e859b0d62191c3258587086a0ff41338477013e09f22b3c0c505de0bec3d887410ace27e4306c5ed1415159e0248bb510ad041647a8a2505de04142b38a330d3e039c187857b840e215a219c0e708fa1eac3d9881717a22a9421945678af60d6c2b381db12c2234450a83af18be156437a45678946233c2b389f9099e307c5244567818a0bec3d8874100922ed42b3457b820a28022b3c0c505f61ecc3d88bd10f121d0403080490b9a306c11d8bbf0302080c6764105818a1ee43de87bf14f22a0c3a08bd10f4a0bec0eb81df14920414519847d01ce10ce3fb8c3b091504160308a1313ca160c5288105009227e41fcc4cf183d04162e08207021608f41578bc280bf031417786d70d320dbc0828a3f00be295c50086c30f76220c19c86e512c218cc16b8a490c42178433a410586de1b0c34c82ef020a15ec29f86e711121f0445d426d9302094e5868862820b133426f8a3313f2039c682405d94b62744383871d0e3628fc52b805d00bf297c50989e5119e041419c805e820b0dbc1778a0080bf0314177836f0d860fe434c87b90f7e2a643dd8a790f8a2a0c5e8826d11060bec03086e70dca075c0ef85490a8618d408282530ace0d6202eca5b16462aa44e882ef0e0e297c1b7871b14ae1b0c1fc871d147e1a6450989e5119e10cc3e38c651776005c1858a3314a2036c06f81ff16ae27e42e68461192a2b9437386e50a8618d402f805d0c1a0f0264ac76b00c233c23e3c2b71426279446787bd0f7e1eec3c38bd11106018437386e50a8a18d451983c10c1a117c33285bb0b9a348c35b443393a21c7451f870714be0dbc38d8a5705de284c4f288cf14020bbc1b786c307f21a643df8a990f762f44136888300c21b9c2a487c6815f00140578d03136902be00280af139e10cc1b78a5d0e021b3a219c4330d9d31f65278a638b06291a129c0750eb61e843bd825302520c8a39ecb51148d10ce4e7870114ba1c545318a548783150c2a48b0680c3010c0c8810e80bf005c06f805d1a4e0774030405d856e010c0c88467021e1dc404c805f00ba29f2030c01701c6349c39c803d0ffa117c283806107821cf42194a6385de1b0c5238a6311121f045dd8828951701242e6823e94c71a6437286391053160c527426d8a1606241fc86990ed6202c418826d14d615b42b987bb0a86220c37286350a92119c583416d96be2d9a082c10f0212010c5e140af800a344c082816d015d1f26266882888132544530895c84db158c0c48a8a815f1b3c17787111a221c340a889c3139a1a6436183f904da26f40578c651776005c4e28c7d139502be06289bf137622943dc87bb015e29e454188830302064417d86e70eae075c0ef85670e5a0d66240848a84db0bbc36183f9018a1a640248d0b01c6039c67e8049114a1ef43dd80af0ec6220c0c88bbf0dca18e46764105820a05b61b786cf02a31c4437d89d2820b05b436782ef0e22344437d870d138622944dd89bf129227344e982b70d321b0c1fc8105015e31945dd8017061627144e580db01be07fc5ab89bd00921734230840902a21d043c38099047e09b4332415188c220dc3b888850ae6306c37285030a0e030c31a8a7c815f1ef43df87bb0ec62f4441c88831a561b9c37289bd0a7e151431c89c5015e272a082c2ef0d860fe434c82b7137e26ec4528181032205446328bbb002e349c4e28ced1396036c08281dd16ae26f42e68bbf047e1e743f941518f76220c0a8416d8d9e0d6438886fb02d90d6613486cf0e220d644e144098092005c0718d2719da030c6a0435985de1c4437d89d30e1a273436183f90d3234444df89bb114a298c3e4835919f602fc64a850b1a1a00d401e80431a4e2a643dd84091106176c372863913951f2617786c307f21a644df89bb114a1f243e587e51a6a31945dd8017061627141ed89cb01b6037c0ff873116ae00f406189bd1a83043c19f8bbe9a6b1efc3dd883911061b9c37285490a8618d43ad873508ce34b6283857294c706240c081910f8f0d643e3875687f31a64101863d06162b443724005800a26d41988005136a298c68d8005800a0fe419889b69a4b133435843f98662) (q (ReplayFast.packedGroup 6 0x5942b64dad85ae0eca0dac28703690db6177836c9b57364c4894637855e18da6d4c6470de1369e4478905160d0c1e183823c9b4b26bc2c38b349b031a3c6c04da3866e0cf44b44da19b2628726cbcd97146d367e6c98a449b3b364c51b4d9b8c821b926ccc58716d1365e2c3886a907f0ea441f8c5e9b2b160c5fa4d9385fa36460fa81ed16b1363e1dc83b509112c8e5918d57160d363650289dd117e2c1a002c0050fd62494356893f0d9e24fc6c689270e2a363a6c6c93f1b1a363e606893a9b1b0ccc689891e9b170bf441681ed126d3626199891e9aa30ecc6a883ac9b0f0c2c687830c99f733ec0864d85847e070411e46378c6e197a67dccfb04791fae3f58d4a942b28542124d83943a36062c18a1e93fb27f421247eb8fd61b3a6bfcb6f12f129866bd8a609afb325431189cc830b010c0c2810e941b18943178a0c9af718743148a0d941a1092530ca45140e29826aec6251ab935e64ae861d12b135de1ad86f29ae70adc15e89488fd700143f58d729aeb0ddc1ba8756820707fc178830f020608f26b9cb4f13721bf468389b29ae304d406a41998cca0664233875688ff11fc2458511885e14426b7c237003208f26b6c72d0e621d5c31b87f89ad72d7c5b44d698a0615b26b3c027004a04326b2c61d0c4a25626b1c4690ae51fae0028b4f0fd53586224844f0cc5357e215842909211fae3f58d0706661b4c27786fd12ba35763158a44900b15c423488051ab71f841e147eb9a0e1faa39ac449089a15c2246c45f0a0e15aa217c48b085e1232288c735104a1442144cbbb0511356623f854a9aaf0ee41da848c8fd71fac4e986fd13991fae380871514b113be3f5896288ff11fc277848a801f11f4240800f01e135563aa87570fbe1cb4240848b091a10bc1e1415f82ba057c37343738d8615241b941998cca197c22f819886e31b0c1b8863d0dc90016002893f1aaa24f2497c92f0849355649286cf0e22249c1998d4f923e351e5a889368d17005c3db8c3687ff1a2c4414055880a0ffc05280548fb71a6407385450fb51ec619981bf923e2f8441640d786c61ec2002c005037e267c4db8a5b01ae295c6a789811a8e354e5d98a489aa30e0c58f4d4f94ae318438d8d2e81af094c06b4d4d85520eca6a5ca491a93161c4314d479a3e27426a2c4df00bd350e17e896103d2218a6a0c1c710c5035e4cf89b71302035c6978c609a6f137c60f4d3583fa0c5a697c8d1142a0ce467e896081af26044db80d714be1c1c63040d7930226dc06b8c618662274206bc9b71302267c4688a1518c20aa415b896106760ea406b891a98c31c7451f899f136e1b0c4c082e9144a234450a8a49067225842c18a510b8218e434a8d350f621b8c1ad8d2f18c134d644088850f0e198c23089f90f0a28cc23e87609a5f151441f8a32837f06fc6864d2b8c721a543714d238ae219643744d1788fe140c24545698cc615a4374437386e61b9a576c5c10c722bb2689c6250da5344634b8a309a1b28045234d0b95d6197a682c6170da528062c38b66837f00140df89a9132228044b986cf0e220cc44e14d038b062872500c9a911ce1b3c388870f0df61c344e18a1b144e28840c98363057a0e943e887d515ca1dd43cb887d0f62286450f809f13d601242e687e6837f28040df4cfd87660eb41c18c5e896b12d418d4cfb83fa33c606d831c992b27042124c3b83b62562591c027004a042a500c6cf0e22280459189a281ef03dc25e4b238e222c8c4e44b719a2e0422591c71106722d444a44a0186622802547c7d115ca1ba2500cb4516a226ba4d2c54901e1263e1b4836b0e8922ee234872b100106fe0df86ce914718a430b886490fb1b0c1b180ae90cb25c421247e7847e08f40e981fd06020c6c05980db02151f762ff86528c970c5c18d817501f515363f3894c8a77064c0c3891089e7263c212426d857a064c32583a4837f09b4388870f0df61c340df89b3139a296451d86c306c614ec51780af11122a24279453b939a29641b1853b13ea1e14522453b9476064c4be82ff0166306c5e887d909e713cc69741bf8df61c3c388800504da06fc4c289a312ce26b44dc82bd0a9a26ac29d8697135e160c4d885c103260bf417f81d301661f6c06d831906360d6c0fe83a5151e08da3edc47d186e12b440b876a8a9b1c444d1870f135a064c15e86fb137215344d885c10c7218844d28785135d1f2618c831b05421f1e0e382208c431184331886710be21943a388a28a9b268c4d68193057a027c4d2864b074a0d6c18b821b166906fe00281bf16461c442a689c881ef03dc2ae84b68a9b1c442a682fc8acf20e4432454d83da2ce223bc0bf0a16122a0dfc26d057a11dc2a685670c4234f40df457d854208820dfc2bd0ace1bec38781bf06b60d8c18c83171482294c06d81fd0b8215f20dfc2bd0df61c3c0df87c70fa217045728a39145a294c33ec6c3015d18862a686fb0b061f24310457d846e1e6c5e8857c8c430af437d870f037e1f445728a2b14961b0c0578a368acf1bec3878977130625d436183630d2e15143ed81be8a9b159c310854d0cfa133c3c286b71a7a16ec37d87c70f930d8c52547c78c420af437d870f037e1f443ea8ae50eea1e5c11b81fd0636036c3e387b10afa29023e3c57d147115363108d3d0a991ec6361805c8f0b179c3bfc4cf0d6d) (ReplayFast.packedGroup 6 0x184c366416b870a0eb41d5816b08f1389627c841f1c4a1bc2758c68f0b8a1a92757c68718c93ab6230874a9d57131c35b4ea9898e126a753c71d0d712a3610181ff15193a96114810a9bb71a7407383d51d4a12bc344830f1bb61692752c69d1cff39fc40e4e9f8bae3a7a751c05d15c32b840de4e9b840e3a6c02e4ea1832602bc086874711113a7e3248bf70b72162c150821e9d3b1b9c58c856c9ca3131c7284e9b95a20c4274cc69d01ce0f546604e97847a2c5c1884e95816e030c39643078e8e1e74183810c9d27034457f4d0b80ba18e46854e91819a1262747c7030d653a363818a909d1717a435b4e898bba1ada743c5d50d6d3a1627187050d693a0e3838a9e9d032a742d34e7f8f061692732ce650ad515062a38541160d39f61c28bc10b620c5a73dc4d9169539e63348bc082d705ac18c443b835a0674669843a97332e640874e778bd21aca73ac6f509660c62739c36906d62c1a738c5f317a939be31e8635160d39b623e80c518f1138623085bf09c139ae2ee85b89c5738ac4194e69899e2e0a733cae10b4d0f9e41c83e70911399640d84aa9cc7175c35b4e6189761bbc18c4e5f883613e46ec4d3586b634d411e4e5d8bda1ada72dc7070d69396610d831c8877317c1d543cd879a18a421d86d29caf11842b84b09961221ca728c4bd1ca212da72ac62f0da5394e725883495d71ba45758e309ca305dc07c4e4f8c721682726c6591a7e1afc37244318faa20d442f8883074a1ba40578183032a18f431a86c1160e066469f84310ad538e63df87bb0f4a220c71c4e4b8f2e1dd40878e4985f208fa566c31706360d6c06d8acd0dd1121e1d28de50cc10fce0c98461057e01141d287d50fb21dd43f68839021e121c1f94dc386d218f41588dc30dd12bbe57784889c831afc7204e4788fa12aa722c36905620e92721c63900ba1ba435f83c09c831b045834e3f8a36126a71ec6c10dc534fe2338d3e9c77039c6328689095938e62568685015d38de34486811b0d38d62ee86b29c671bc4379853f06b615c4579caf3074938c623085cd0cc538be28d86ce901b203461b4e2d88821b3a715ca83091538a60c983a49c4f38846724e25870e194a711c7110d99388628086ce9b63168442288410f4a220c25586851b9d2e3670f8db119a606745c683aa9c3f06b416d83b29c3b131c6104e1b82fa0eb270cc30f0f6e042a70bc50b1c2b11f424584ab15062062709c51f0849384607380490215383e26b86b09c1b2a943df4e0b8c361092704c6010c61381e2458e05901a0422701c4d70d69159e2858461031a159a700c1ed05f937fe0c982bd009211842e6810f0ee21dd43c387d5106a198c1d286e10ae137f63878d248417082c5e14dfb831204226e9c3d51ba537e65dd8a9b074937de3d288449beb148c38786ce9be717fc36645678ae6159c3324df18df61ad26f7c763106d37b615e8a8a96272c4c24d4bfd97fa0f3a6f5ca9d0b49166624f85990da537a61a3833712cd348619b8d209bcf048408f81a701b137963c387d69a3f347c19889809b47268c6d183411b7336e44a44de3898e12da6eec70518d933de14d8cf697b303045ec810f0eda29e454182fb003e2f925ecc01900362f626a6c72f10c534be6328dc50fed33de0e68264966f0b7c59b4ba58e321ac42eb85ed07c109f613e893f0bd229223f9c2e706ce0c32282c4cd199909f66ee827d0e3a2744282834513011416242813501fe066a13ecddd0b76234452485d50bce29444fc83e10a0a2f443c48aa50f4a012405f8c1b021605f406d827d1466133425e427d8d3611f41ea8ce507ee12ac280827c8a0b29242f389f900921754528882b14ae377405f85bb174a0d144e885051836042c0be80db18de28cc073899f1a5e30bc4db450594262794467850518de28ca282c76d15061d1c05f869b19ca14143f94ba59492179c4fc882b14ae02fc4c08cf713a2061c69e8ba499ef26044228a490bce27e42ea8a511056295c6ee85bb18da28cc34d83d51a9a1dac40b8cc101b6039c67b899e9a9b28cc3cd8a490bce27e405f85bb1a9933de18c831b070a07f467b8a5e9a9b012460d810b02fa353407387e7133d2f665ec82fa9bc30d144e84ddf8fca1fe23afc5a30b4208143af4ddd9bba29225b8cbd110722dc26eeca3f0bc2179c2f48a5713f21dbc49f475f8ebe0f5a6edc7830f7937661e78496817700f405d810e9baf1a1c3724b3d99a60c5c18c821d1679038607280e11519375617882f30e59374e2e3869d040e169442388450f821e945dd8689095535b65bd87f68cbb1b8c575865c8fe70f5402487f31042211c1fa83f7198216942d083bf077a119407080e5040235b26e8c775106934861a3834b12ce34844a34dcf8d2e15143714235821a043c06d80b306360c040fe81d3046937362488d17077a2c1a6e5c80d021537260fa87209b8f179c26f86b69b8b1e943df4dc395d6198a58dcb1b0ad5370651c8c6f145936fe3828d369b7b0dbc177867d15a231926ddc7070d6536e617e81e9167136de1c28707075936c666983ac9b5b25b42ed897a8ce71ab42e28673000a1ab46d885cb0b8a33746db8dad1b720d045f84db78b8a172c6db8cdc9b730d044ac4db79b6a1c2408d4db1800a1ab42e28db09b6b160c6d9c58719c136c619b8cc89b5f0f6c1fb415b82b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d260c8804302193d1e1d983ad05c230c2726c4c71ca239ec7264f458b7619d27a1ca8318e13d060e8885483ef166c0e581f69e7f072442a4f3d82620ca279dc603064d3ce628f86ce9e6f1b3c79ac6cd1d6a147c30984f29e671d6c3b480f09e63292c56ec367132d0cbe25e8de3005e05cc56e832e988f143c0c685451d391f8e7838b308ee717b45ea46118e3a380a2bdc1df03ae1cc210fc5b90b162f04556821e860f187c3088a14820327e41838a3f14ae173415e80491426233c4f2899f0ee6297c1b386990fc605fc0c78187020215ec6234daf8f6e0c32623c699047a1e4c3ca8a9915ca2a0c18586870d12055c372863508fd040605b80c302023cc23f1c5cd057a01241d28c470faa081c10181ff0eea1fb4087810d01863a540738bc30fc611946d74773933e1c145248af718da29443bf8a32860f295c2e682bd0092064c136862106b618cc799899f06ce0c1c52f883d0ee6395a799c5cd03260af431086330092347c1298da5130203147258dff106a297c72b853f15b13cc65468e969e5f27e43bf88569e2336fc5244ec182ae2eea73cc10d0f6e0c42623cc47047920ae41586b08fe71a643f94e4d996a0f82224c4491c9906be03d81ae88ff355c23f400f8772003a557c011155d37362ee8ec0886315142184d559aae3552247c48f1b9906be01981ae88ff113423f46218b9a1882338c6711cf139be34b8f109c4b108c7124e3b889e39ba69fc4491a7d15062268540951b00a45464e37877238da5c8c69f1c7529b634e8a6c81c3009c0704aed8d2a2bb21e0c44d07811aae5c886aa801f009c0074da79212369a3f5c2250fd531ce4498c7297473c1c5d14c678022319a74fc7031d3d2e960198ba49d8f1c543674b2f8bae2cba6d1cd211b45347e19b8d1e99db00ac6764409941a1022736c0d1109d35ee0658860941b186c5064d798c2e35ea6aecd5d1af138364a88424942328442124e0780623b1a1f1c03307c50f8601983e089df0d1c1a184ef14bd38160e682209bf71c345b94ddb8f3a08da580c0b316012f3e30d86cc9607039c6fd4a7b979e04223bfc2070efd03f603c804d01fa04823bfc5c71bb515fe50b8424886725b478b8974864b27c478b8a2a80a30c942bf89a105ce234c50b80c50866062448e805114be1c4473486cf1e3228d4280835b19ca38346324051886605f419288d3142e17cc19e83511b4a258c16783a9168e01440f88a4a88670c942bf89a1018a10cc52f877f018a39b40738e0488671c4473486cf146a140423e80e71c0d0c962bf89a105ce234c50b80c50be6274c0c98347068a0cc41a18a5f123a36944b18e69146a1a7c0738433161230dc17d835b0ed61db40e98a9915060c3c67281fd0a02091458186d3058609c4192477f9cd228d22bfc5f30afe1dfc51a457f81fe234c2518c67107511c63ea83a4835f194c1f084710afe15dc0d78a7a86f70dec19681c904c934be2a28d2e936b0cf4797837913693cbe1a883a9059e257a028c2db00a13cb6193825b16cd3cae1088b66954701a455145938b26125a794c6170d993c9e017803309793c9656d88309dd30de47744b95842e192a1efc03307bd015e03d805717293c8e1bc83169e4308541c58316879b0f342cd4f1f8a661b425c6c71117193c7675584c70bd217741f08e5f9bc6397c07b4f1b8b0625e278cc3ab075a0b247594f178b7e18e46d84f159e0e004a787cb031e1d3b0676086b69e27118c2b84f118a8a02bc34284aa9e1f015c1244175863605d418b4f0d871e1bca785c6f50de237ce1528df30ca52f165e2831a9e132e2c4314df78de61bc40bc855a8b4337dc2d04b1396261272783c02f00620c6a45acecb11693c161228b0305c912be34d86850b4a37dc257464f8c9e3b0a781c3291d960c625e2c03117893ba618c8ecb175505be1bc8319062e085477482db010e05bc5d54acd8d2e2b32780c69506d2190c3724e2b831a142c7154ed1921a286c0c48ed09dff2e2c4354ed39da60c5a77ec1e510953bee17e8ef983ca2d6277bc2fd03ca2152767cecf062d3bd60f2886a9de7295c37d8a589de31c345b44eef944a1c345104eed92c21bec4b14eeb93920ae44ac4ee99d660ea2773c21719c13b965dc8b389d7f17cc10b8ebf04953b8e771871b0e22295a771c9cd0e1a274276aced513a61c0c4e64ee1938a1c6c51742a787520a9c7594edf96721c6c5b44edd805a00c41254edb86f20eaa76cc60304c93b5e37d86b29c5738ac2b642239772088a76ac7070e362962769c21110953b4634b8a1b144a24342a2850f1d393b3e1088862891f0ee41da848e80a301441264ecd8326306a765c16f01f53b26060803f021d3b1e2d983e09607091405182488077085c01d83170bba1adc5818ec5854a19ae71a82170bba3b0c75f866b04952c0e10b85dd1cd6333c1ef84e5160537861a98de08077177435b8ec11c6a085c75f824b007619ac10b8ec38b120c5c37686549d83085c25a8e6a9d7f00b4598490b92161092577caef0ad536c61ea86970a8a36c2563ca11158d2d560b48b54954f28445534ebd8026212c403802f09813aee41180129d4b3a941874eb988c215aa09dc0f5099212f209bc137027615ca556c64f15593ade079812097ef1bf45fb4eb58a66188c3694eb3835a3aca4d3c9a70c753ace0ce808688f3) (ReplayFast.packedGroup 6 0x1cd40b08415038a2f9440285491ab61d12289c4cf097d13de10789f6838b07142a4815b0ae2144c23487ff1049071639a875b0eaa209440085131ac5058639a81610a920f043a2800b0ece03c20b0c5710dd211a432287ef1001049e34686970d2a1a0c05980c5016a1d74280851d0bee14bc0b0856d106220f457287470dd2359c09386450456214c42887310f3e07120b0c5430a920f046d388cf0a6222ca093c6950d0219fc6b3810d078215b4418883315ca1ba40da864509ee21440b08b6b024d14be4f189d9120a275c70e89e48a3b14746898f9514451476512891b0a5e147450a4f959a263bbc4a98b731441344e298851b0a5a242a3aec84d0eba1b3c777870d1d5228ba426ca5b12be344c52a475d94663aa4512460f9f2a296a209cd5d0da50956341840d08221cb40e2c255038908be215836b06d21b740c98d670d2e1a64341898f0eb61d5403a87570ece2094400884d0f4203c4289810d08261054024872d04aa11a43ae822f0c1e197a7cac0c5017a288c48c853115f61b4c393861d148d32f62c584c5197a2fba7c9c347068a296c57d89189f23293c73b8a429f1f293c2f78a4c9d33168474c4f8d8bba2bc271cc5451c713e2e26984b69f131c3c636495192a20e927c1c4e31ee71c3c35a4f5380361d2a78cc3bb0805394e26984b886f70dec1944e1f8c621b4a6f2c60904dd32860c982bd0b9a01247298e5698ef11f42a28e2a983b220c7bd4a078bb61f1a4e0ce290fa22a6440b8b9092e30b8c1d949519bca198a458c71b0d99194606d84b08c4f3a543ab445591622a545034421840e0c22104c2090e5910661778c768287195c31384550ca2106421089c10e221b343678e770c62096c167832d02860eca328c01112a2194429986d30c5227224a8c71105891156313808308a9204e28f8ad68107020c36985330b0e281c32840838106204a042c1d1064d020e5c58971010a020c36b839f183a0e74397834312a1307632b84190842021460e862b140d3076108832b0c61285e38786d49027204c328c58d0ca1204e0db8b8b0a661b4c3148959068625e2192ca43064a28da328c4250262074419644558c4e115422bc5871495115622a86fb1eb61b3c28f8c1c88ab115c22a8a170df61bc2313c58714910cae0f385e91e090b1670f8b471e310a9e0ba8f21010d07ae26f84cd07bd06de2c5806882c7058c08441a3943a031447640698022096c0348f89036e0cac0f58f83034507ae163862704fd068e034825b036e0cac0d188771f1210747bc8f5303d63d9432882a71f1607a413c8281055218245228a4b0d7a342c52142a786f20a9a0dbcf89083a3de40088f5304b601a40f58f8d058a204c650827f04f206dc31381d303d21944153835b168e06b40ac80b3132e24dc4bc8a4514860b9c17d8f730f550a9e12d806900220b1413c81c7054d3e365f08f5304b601a40f58f791f172e5c4e44f899ea630727b9cae515322ac47b989a086232a64184c3110d060c2255eca891c510a36024823d157a042a11cc28d050e08e27c3c69712e93e0e1ad872e9ef71f5442f856907493de60e58f5304b601a40f582811c1629227b7c347130d068e0088ca105a2068a7b6c06904b63de40088f5304b601a40f58f6f1eda0b147bd4f7d868e27227bdce111391316e1a389ca8c330d1c4be42958c32135c62d41eb83d60a541404f738d7a017230cc61909ba316a7b5c97d057a2482708ca49172f0d1c4bc461584b60c9c196817100d200447a982c70c29186630c872e90ff24d415e8a3a8c3301a412d861903960a0230ccf7b00222e5c0b882c7052e021c168825b058a0aa41ad8f6b1ede3db47a9861910ee162c7b98f711c221634059887f084938467088f7d0fa21f5457287751f063e1c49f89f91d9a23d27c3cf77068e25d27c1c9fb12823b3447b4f778d7a02ba708ca3f068e25da30cc0111ea60a543048f7b172e05c41638297010e0b4412d82c505520d6c7b58f6f1eda18640598e111eee3e0a708c9c71c2227127b5c4c71ed53dde7be87d50fae1dd43c38f871eee11847c286649f0f24ec4788ecd13e9384670888f112fa266c4e680e703261a7c5844e119eee11847c2866510ce2a243a38f871efa238470889869efb3df41d24f87924224fc1a389269f0b195c7b089368c3300447bd861900d23d4c0ac852f18393e0e51f89771f030d1c4e34f779eee27e27bfc2e718c93df60c98c2b11b53dee034825b1ef3072c13c4f7792da0d1c4de4f75857a121a034cf5300d13dce5198f6712e93dc64e389cd137a274c78b89ca9edf3d4c29886d31c1718bc705406980d2307230ac27f0c4e18527b6c1e9156d3d5e49a892b12663d5c49c4f6b9ea6316c7af8c1c9ed325f402e897a87fb0ff44ca4f67868e27127b2c937148617045224f63892e051c24e4c5b8b0e096c5898c5b092e051c1964c5b84b60f3c21e81cb18b53d8652285cd13e13d7e1e2852f092d01e603c80fa9ebb134c27283de9eb71bec716ce2d0d9931fe4e98705138d011e0238c7e9eb3171c3564f5792763c5c4a04c7786de31da7aac51b0a5a13ca7a9c131172d3d4626c8a668cf703142454675816e0d62056c67b087219d202cc05901593d3e42a8e01132d055609881549e9b0f8425e4f4b89f21bc2371c9971e960c0a147c6e7051e1b8a7a5c1ed10a9)) (q (ReplayFast.packedGroup 6 0x15a400489c90c6e1b5c3088eab065e1c8619e8da48c6f1a5c07b8a2a867f0cfc68a4569855e1a5c00486950c6e15a439080f70e561e7c26386b50e222922197c4c71e460de42d9832e8f3f0abc34b869901fe264c51985311dd2243c3aec33b1b491cae1f2872b098e125c1e7843d180e2922395c697191628ca31bc637139515a62b485db17a915a64de89f90ad227b207bc6950d1a03dc41443a7874e0c6236dc4c514cd03de0048695194a0abc34b86950dae1b6c3088583145a131c755878507c2378c07b84f90b251b6e34a86990d2e0abc4cc89930baa3aaa31bca2d14a215a63888b10855f1a5c34c8695016a18dc3908569145a266450f8a430f0a37044f985cd055e1cac2808c8b14a115a668185830ad21a5c5158721016a31bc51b45698e4218dc32b80b50d2e1a645158997013e3d844f8872b14921c4471082af88c2012406286970d2a1a0433d816710162054408803715ca1d1c3b18787106a018460d8bbf0ad6056c67686df0db60abc2b447218012191634a8cc88c6f002434a8cc9016a1a5432286950d3202d431b8cbb0e4228843ae87999d0e29123aec697145e295c26684cf147627d4395c509067a01240b38da501b630ba390c0b50e3634a236ecabb05f518de31b8645949a2ecc52146378e221acc57b85d71489188634a8c7c8c1f140439e452f92be1b3c2938517179e2842116c455036e2d9a0e2c21b16cd00261a3869510ae08b400486970d2a02d42978a2d14721c3c69281c5148634dc2f089f3149a183c0ed8bf912b5071605980c5038914be0048cb10d2e0024297870f163a0d1450b89128c1f1a0c17d87991bd917e650b890c8a5f14742668cb08a3b160c51544f78d2a20a220ac34316a2257a116c0090d2e1a341168231082a28f4295842b868a246220ac0090d2e1a546598411899a14ac207c345121d08c652d8a3f099a28ca116c695045a08c45288345123614a428c85891429102e38c882a8463149c28b852b0d2a1a341188a4f0b122842118c70f04620f6e1a2891484632c74117c345122508b600486951965059e34080c51b9619ea095c3451221002605a8347001102d634a868d18f9002609580b50012076c34b869502ce290c5288a1f038a02cc7a889f31bfe104a0b3c12b016a1a5c07f8583149228ac50e8167098e32e45228dff197a27c20e2ca2d1d52287a0b3c0b303463aa4515412b816a00240ed81d303261a543468681018a0d1c09582bd0462043c3b68a8317ca0eec116412b8d1a064c1a380c5016a00240eb81df03b6074c34a8681024e141c281812b0fa61f543eb87d915061dd43c388391aae2f946b38ecd0212043c030873507760f0c11982290fbe1f843958c9b131e03746aa8641052217e431b822c82571a340c98347018a02d400481d703be076c0e986950d020e941b4836b025620f441988370e8e2a0c3c38d671d9a043c0308be5046635541dd8d61038a283a095c193074a1b7c1b583690dba049c2838347018a02d400481d703be076c0e986950e6a15c40b3881510221d1c3c3812a82cf031434a868d0d022f941dd8167045b31f40e2c41314a2258452b8a490bae1c820b3c62108ce35544618583117d04ae0c98d671d9a043c030875504662004234865f0c121b4c42b412783261a0433d8815006e2a2441a812a816b00240c986810a020d1405a80c50cf6205401b8a890e8e20d4087856d0462049a05ac3470d2a059a004c6970d2a1a3400480b3018a02f41a38343016a1d7412a851d084607141168531121e245448b84c7197108b67778953141a1b320e2c58914a105ce6ae85310d9a03063868916816b0d1c00480bd018a02cc34a80b50182059e42b8d830a622cb2095c56d024f1b7c1d240c18d2e1a543468ded18fa04ac7548d82816b002405a80bd018a064c06081270f2a1e6c3cb8bd110721f5442f83310e6a0e941a386df0ada15c4233822e825728644f68a2b09b21eb2004c1930182049c2b186970d321a5434686d70d060cc417d83471b4a1ecc3d7834317a22a9441c87d51ace3b3408480610e6a0e9406d835b06d20dac36f898f0ada1d9c28080f1001235540958319133904ae42b86d30256059c26384bb02e60ca20b3c95316a22872095ca2b0c562552060c683007a03040878abf05f5049e15d82bd055a0acc0c9839f0d2e1a543468127068e0d1419883a1025614fc0b3845b045a02cc062875d038a095651189190a62296a116c6970d2a1a34340868305f61ecc5e88aa5021210bc06d822d038a293c27b8a30838b07146ae86cd1dde1c342988916845b213420981c59466294451289f907ba378a0b3c39f03260acc15682bd0576049c1a3834506620e8409585490d1a1a0c0b382fb0f662f4441c8ecd021215cc06d8501038a21320b3c68d08161a5c34c80b3018a02d43ae85010ae620f43a38d670e8a01d43ab87670f4203c412a822b021904ae3468411081e102c2b186970d2a1b5c3418161106220f441a8ae50f6a1d1c3f686e905f6359c32280b510a6214442c87e516d61e7c39c83db025609540b3822b045a036c30781c508b60fda0e2c6970d2a07146ae86cd0e1a33720e2ca3314a22d5c4fc41618ada10ac2b8412785760af415682b303261a5c34c86950d021a0c1a3834506620e8409382fb0f561ecc5728bd1154a20e46b38ecd0212) (ReplayFast.packedGroup 6 0x297c4d0870d02a21a7434f8ef314a628d404f89fb02ce289c13685831e61059e2638e87149501e6004821d00f2312c2524079843a1b1c03c84a50e0e18dc1a38509137a249c4c78049071e0c6406d81668c6f1294383821d125a18da5eac1fd06b60c52496c6c7068e0d444c78949071e21dc03983170b5a381231bc0ff094a1c1c10e86c7068e263c4e1838f1d563c0a252c21d00121292254c69b14691296363833d06a62e5419fc6371b49087603c80090d06087437d87070e06274449f89f91de6064c650853f067e28cc2528f7904da308c4c7835b125912962638eab096e0f842d78ad9131d0cfe02484a9094a0cfc086421d80121a0c03c894114be08744fd870d02a23de40248ef303260d1415e85cd08c224742988e4b0da6217c6984079801201e43418bd518971c1c1a38c7e97ab1a0c3638a410e3a214a341c6831896297a341c6fb0e0a28fa03cc00901fe1a0433f856317aa03147be86c70a1231e440a8037068e0cf41a983510f6a21e476a8da50d92195c3048f070d061c1c1c788591292272439d83190f0a01e2341c0090d061c945ca891d14960de444885e705f633ac2bf81d31f230f1c2cd4f7d97aa087437d8f7d0e0e27442ed898f18460e3c43b80731c0a0c5a7bec0ff0d6e133c6dd898f071e3c0a10ec00911a6297c0a883450686247419889631b4a1cec032821d09dd2f567c88bd50bce21443838f7c97ab00245ea8a271b760d1c4e14f9180123de45ea85e710a21bec5244f79944e1bec5124f6f8a3e10927b6ca510d3a267a7a8c9910d3a287a7a3ca431d531a744cb4e1d9c3a3aa2770c9c50d36272a761c90f0d36245275fc9970d3e28aa24ec0d309393ace51c869b14513ab6515869b1485015e29180569c3b1a7470e4ea993321a7c5164e139c2628ca710c9550d36256a70ec69b1325384e34d8a509c17334461d891e9b9706dc42a4dc1836e20b26d3c5310da6125c31783ce9ac716142bf4d61836e20ea31dc5250db5115622a863a858b115416242a788aa0a9a0dbc455036d01a622a8068872f11541cb4d5b88aa382a30ac4550c290a5622a82949aa311547a34aa188aa2a826a7c4551ef1340e22a8f6c96ab11545aa4b8d88aa2e320b7c45502dd10ee22a843a99fb11547594b3d88aa2cf259bc455166d33be22a8d5099a7115467e4c5f88aa317a557c455155d109622a8424950f11545434cb388aa334a1cac45507292e9e22a8ba69863115461842c788aa0b1a5d1c45517452c7e22a8b1e9503115454041a588aa069239dc4550e752d1e22a8b46959f1154567408788aa021a0cfc455033d329622a81b7002532264a2869f12a9320622a81b71671316e62d8a5098df11540db886298c33dbc4cf4bd9942a0d1c5ec4bf988aa1bec7ad86cf0d9a2d7430d8e1317f1301e4c3869d13952ff647f869d12292fe6489834513912fb655f834517b3261c34f89c4977f147c30d857e9577002455d4b9592c60d4452f4b6b8b06210a55dc9a10d3a32022accabb0e0e1bd42ac84fd06512afe47f869f121d28564cf869f14651566379872f142a0d4c55f85591142208c34e864d19c12afe47f890b0d3a193448a45598dea1cbc22a88550d3a1a7c670884b155a15647598c5f19dd28564cf8a150d3a19345284abb8e5e002441d4aa5984627441a88948931f36946d18c60925b0d1c6a648599bc2246c1a3890290a7322452f48518012292a41fc6cf1c5a1b3450b85171216186c47d482593a605447ad86cf0d9a209464a861b0c06252443b882b86723692412c41f0a3e0e3c3f7c75d120508760628009123a1a043418501043a147c33d857f102a2c143da8bec8c6f115448e81b710750cbe1988da51a021dda10ecf5b0a6624720bac5311a26097c47d4127818a30da05ac347067a273c7918da48013002405a405797fa125a004c0090d3218da004c0090d2a015c49c8175024e29420bac4550d2a0d1c1a9833d139624546d28f0702dd049e34a8057065e002449c868d024e1abc7c8412788aa1a5402b832f0d2e28b42668a39098e287c5048b870d66272c3868a4d06620d0c0938da512b6140428586d3122a2d4430d80690b1d015e19780090d2e03fc02b84cd172a24ca02bc21d042e17740ba832f0dae03fc71a87ef099e37343358da50662015c32b833d1dc5015e10b872500ae3b0a3f7c69714660d1c3f789c4900b3b843ffc34714651fbe7918720843b11540ba80090d2e24cc49f834706a60cf41a8892711f2249448f8f2306f23c1c10e8eb3107d1ece1988da482eb1ecc2ee8b8702ea160c3358da506622722335cdcd1e4219aa0bac4550d2e0cbc3d985dd170e03fc10b87e109d2271475f8331068636944aa8f2105a23c1c0ba80868fc3131c32547b3801224d43d9893b0bae1c345d8892706861b34312891e8f67002419786971266131c49887b3124e15a45c347b3801224b409383430a02353a31bc69519c50cbe00486950c6e0cba36ec683018a1b74340867a814b0294055824a824f1a0433d8037106a20543a38a89018a002434181931c8a30dc0938bd9021e15cc0ad82bf1d591ebe19889248f5b0d1447f47a1868a23e23cfc5dd1d551cae1a3893e8c6f002435b85698bba175449b432f92723a2c52142af86a60cf448c80f7845a3692004c68d0c4203dc34a8a4301ee1a644cb82af01ee))) (q (q (ReplayFast.packedGroup 6 0x1564380892d148a19245fb8bc106fe0cec4c2492d922e23fc1c28bf690db191c21245d98c7610462ec841084af0674412868f04ce209434785591a0e160c526861d04ad217e3808afa833b00240ce882580a21564523800900a229744128a5b06a2257c19e8da506fe3cb2412c7010d9e095c5ae8ac712be147c1a789188bb31c241ee86490bb2087a3c5c70916491b762c183e08c771a44515449d8c76127210dc21b0c95156636e8559198627222acc6dd035e156449b8347127e1a4c491834506860cc447c891f124a2d441c785330a3e33ac49745598f1615643cfc347149115663c585590db91e2e36e878b0f3e1f863478a428f3f0cc40d786dd0d26265c4d7838f17ee10423c5c6930d1e0d141a183310b06266448a895b13621bbe0db8f148dbb06bc02889cf148e01441a38a5b068a0d0c19884151232257c6d285330a3e284412f88770b12267434e8a4e8b370d1c51f457590b20d1c1988c23136e15a668188628ab31a3c2c18c5a8a3b24f449b868f181110ee4e686131af910463c586ac87b7173c2e589f485af014453142c58a5a146c2c28a108533147451641af8012014452e819d99b62fd2080c3e1096d029e0d7808680a3002402886b50202029c0ce83db053231b44e38a390d3a05ac4ca429980a21ad400480a7033a0f6c75981011dc20a6470e419d814e014457b819d18da28da14cc3851b6e15d437a419d80a21acc0808af7001215a452540a78822158c08080510012166c21d819d014e158c0ce86b51cee27240b58f6d067a0d4c1a88da517fa0dfc16283ab00220b3c5ac40a780120144080843b0d6a1acc16b816b1eda0cf46d2837f0de60eac33480510202002421d82d71eda0cf46d2837f075a0eac05386f305320b8c329841d0ab105ae1c28bc10dea05ac2598ce885af301c4c7838f10ee0c5c379829f1c0906767708e13067a0d4c1a88da51d8638841bf86f50de60eac1d6829905ae067432984230ab510ee46989d314be294c5ca83530d3a24744d0843b19a5166e00481010822209437780510d9a1b3c71685630b361e7c36e8a911496389429b8f4717822e342ff88228dbb1e7c1f280510d9e140436686b30bea21442d8866719a22f0436e8f508f3f014436785011c5a1b3473b8af916ba185c3f08e2513fa24bc3cf8e0c904b209460347e18012250451389630f3f076c36e46ef8202014435a80ff098e2bec7708ec3067636947748e1c8b37014400484110202166c02886b51d5a133c4f8459b8d9e38b436686b315f2179c30b89bd13f6389421245699392129673e8ebe882301443598af70bba040400486ef0822292c25289370d0228740628a4918f2272419e88151b4a1d1c1bf8e1b1835129602886b30ad2014436785010d9a38b435985dd15ee1bbc2088681143a031433d86dd102a382c3a3861b184e3dbc489441180a21acc08085dd15ee158c35a84c7082212942cd833d06a60d446d2879f17b2322455f837f075a156437a819d0836156a3cfc6b3125a2f04783816a8b3723444e88a15095305ac5e044a580a22bdc428441181fe2bec4e48ebf12263ba43ae43db9482294c26684a8820304041cf80510d6a1acc3508009068e0f6c52f82310946384c03c8bd887b700240288101068e0d0c1a283311b4a129435a86cf0a02166c3cf86dd10be1f8471a8a37082214ac34d83da90bf2bdc5ae8e211bba255a3f0ce0b122606dc36a886a8f3f286c295890c8ddf01443598af70c6f176c4f8459b948214ac48e44a59c0621b457d8a3e843b1b3c30d851f13f9040602886b50ac61acc08085f301fe166c27484a5043a0d1c1988da50c6e3db41c78e748c6f18dc252859b00a2040473b8a91043a064c34086cf0a021bbc33d8037106a310c52246ef866236941a18f51065e254a31bc39f094a0d0c1a380510d6604042f989f917f22532197c38f065d129602881011cee2142080c21d00a21acc0808851094a17d41a38343149216c632b86cd0d9e199c3098f4b0811166e10e80510d6a131c1a28ec3073e0d1c57d8a330d36316a252c21d0202014435a84cf1d59040602886b30b760bd457c85e7094a040430c8a5706862d744ae4101868e0d0c2778101127e2d7448f44ef93f22d744a644a580a200241a3834314be2d744b1421d80a21acc2eb8af7148a014435985dd15ee176c42885bb13e224dc080c46103260af40248e331c9618cc42f8e3080f30cc46d2838f062e16c43794051801201440808079180e1c1c64940798202160c42887071391014602886c700f21c1c080835110b2263c640894880f3014403c800911a604044e9833d1b4a0d4c0b7891c82cf12a45294101868e014602881010df617ec7b641019576014600481011ef201e402886fb0e0e27441a18eed131e05461c78d4c80a30024341805114be27ec38681511de611841a18eed149617a40c980090d0218ac0f8859b07762f9401b88350ae61404277410180f2002408081670df628543cf8f6c82cf268434e869f14a61e7c51a410181fe002403c81670df60404528869b146639c41f08de30dde3b3a0b3ce710d06158c4698f1d146a1a6c52981019d12085c3f04079820201e40b38707068e261c34e8cc882cf01e455d410180f200240b386fb0e0e1c0c4e8893f142a3db404f81011ef2131c7438a4882cf002434180791282) (ReplayFast.packedGroup 6 0xcbe2d8832f1dc11fbe30d8424865f0d0c1988e21065e3692327c211182d16c62d88e35042e1c0c7448f5d0c9e39aa2d8c5dd1dae130a1cac4cd0aa637f40d885af199901e613f80790e0a00241ca8c1111c10e5613f80791d0a130c1ca84e31be10e5638287ee80f309fc00482f500f216c4402839511c120162d882f5100a130c1cac555072a0f822aac4d318790e5641280f509a63c1c18c85550729209607a84d31cc22a7a402c8050b633b842d883471c2516c600485b30df637c435984e5104a17d41a185b0904b1bec1a18b5d1c4116ce474869b11dd01e600480790b66238426985b79d0e27222d9c07904fe16dc40284c309a616ca402c6fb18521fba2dbc27f1dae054203cc5b70baa272403c815104fd15062fb854082a3263c552834702a101e62db827f0df601e23f7c0090a791e2e027878a8fc3013c043478b834e048a2dbc27f1dae130c4c78859071e309418b832901e604c42db87218ab61be2364c2bd1c6109fe13f86c90e17324c34a869913311b2666d8699197519fe64886990d2e264a20ac8f70d32237213fc00904fe105452e88f30d2a1a5c5278caf146112a601d8166882b002420a84a90cf3134c339c0f5097a191635b84f78bba17cc1f044a9801200ec25d441582ce177410b85811d123d742dc8ec5062d09fe254827f148d0b661a18b5d12bd09fe27b8a5c83f71b1c46682f5068a0d0c198891912be36946a786250e760b64032828304fe097c157841503f516ce5de85b3187912a6254864513a512a6254864c8a7314e4755464d931e216455285d9868e31ba254c4a900121c3c6368f7309c6160647b869711d112a625485810bb2130a31dcc2902cd176642986950d2e316c2ec8f671465176626980f5177a1ae42d984bc89870024261458189521ad42c084d302ce2bdc515869713a60d141a186cf1c5a1b3448e8bbf12c51606254800911c214f61a283430662235446c88df036e1b3c71686cd0a3e186c75d44a9801212a4392853d0ab312ec0b384d301ea12f472e83e08aab013c6f3453d89521c942eb87250cae00244298697098630cc40244c398562382254c0090e1a130c25484bb02ce134c07a86b7097a17d41fd80330242002425d85550d2a274c1a28343066224744b1853d137115564e5834506860cc448a895b1b4a14f60d3873a8953130c254853d1456147626980f50d6e147425e453d89861a5c5254539827614762d98bbc89d727141a283430662243c4aa8da5019a14c464e84c59e0e1cea254c0090951130e00485830976059c26980f50f0a3d320b3c1670d2a1a5c51644bb91ee1a5447744a991c212761a2834706860cc446a88d911be11b66a78860888f18bc29986d288230f2424e41b18dfe1bc20d7caa513a20cc420840b58fde01461a283311201002600481af00a21a3c34980b5036226641c287fb19c106c602880b50d2606c2221ca33067a26aa05ac0510d1e02d44e58347068a0d0c198891512b626c46a78ce0882335344db43db93860d1c51240b580a21a4c65d80b5035e0e3c598801116720cc459a43cb93860cc44d440b580a21a4c05a8cba85af147c29984f2816b34045984051835e002402882d7149e1a744ce83cb016a273a1e5c051068e0d141a183311232257c1d7cda50713353c5b340b5919a02d452d83878e0212a2157c51f0a6628420b7cab902dd02d64668353136a02d448c821519f9095e12b868f0d2228b212bca310d36293a0d8c1af1976002410b8385062d06966d98a42833b1bf4367414995ae283207cc38f0639019e2628f5e80130024028851c80131564033800901f20e142088693132d03e62ac825700ce1c2c00480f9064218ea07cc19d00a20d44157895e80cf2144004c0670d26156412b80090e1606741cf80ff034a05240d88321070a03e20d8c69107b6148450c41a580ce1a4c2ac8257001203fc1c4848503620e141bf83871142069433941b1833a156412b800900ce0d4c348870b06421bd437b890f0aaa06c41a883af1a02317c4aa43898d2603fc1c483850dee03e607c899087131a44385832107b628641e5849709aa01bc4f640678ab2095c004819d00ce0dfc390406780a223341c484850e1603fc19085390dea1bcc51885550d36293c1a98aad0c9a24640d28087142214a4033846d0b0213ac1e384470c5a0d444af438980a203fc5118443146203e6261855309761c2c1908385071203e2221c0510d3620a2004c00900a2365452e441180a2291a1edc70b0d221a3c37b8a2d070a2f0429c864d0849095e12b84430339095e42f88250ab206741ed853d0ab2209442f819d04ae1a4420887e087b70f6c12b45cf80de27ba1edc6930d1e01bc35689f313161e2c1ed453d904a1a3c29e882510be0674062868f0cf20cf40ed86ad0b9636942c1895b149a185467042578d8e031400486810cfe310452086790a1231e45ca833d03a600dc4dc8a4b10f20de44488ceb0d9201bc356857f0c1227ec2dd8f90833b209412b87e1033a173c356419d84ae06742ac85d9104910462088a2a8b9f173c4f8485f904a217c6c08a1c90bf217c412868f1486217c496c58b1085217e42f8825125a1a3c1a98b2a925b209442f86930d221a3c2ac8583133228b403789f3079213147b1833d175626c242fc19d04ae2924412855910be1a4c3478d071486)) (q (ReplayFast.packedGroup 6 0x147c299857f14962d4c58244af8d4e2dac257893d09a613947ab870d15f224da257c6a716d612bc66c8ce9868a336e48c84dd121933661a283431232245447d84d309ca243c5298f1719a737ec48b44af8d4e12ba1ffc3ff09cd2b3651884dd14310a6e19383170536381245bcb930dcd12be5b58331068636940fd84d319a613945668cdb004e00ac0128029116e2fcc45588211592171c3ce8883095e08f41d080ae99a713744a98069109d2b361988da506862dac6698cdb03f62b342728cd9089e279c2e38db099b7256c0348f14959b2dac66983311b4a0d0c0fd84e519b22b344ea8f1713c2277416cc70d15f107ee0fd872705b2291a566c48509ce336466d807388fa1514783806900e61cec1108089062e0c6c566835b01b6044c32186eb193a206440b8ac90a022a0c41888830ad615b424480af0852060c7204cdb929a3c5c4ae870d15f2256266ccf0712aa01a4039873b04420c6c0898c9d0a3e14cc21285851455334e1a184d303f60a3e4af872716ba291a0afc28f0ada15ac0af8095812a065a666cc9f074615b2663cbbf00d2218a64ac51f0a66161464a4cc58da61b3c30e872688af115c41d4cb39966330e1a18956996701a44354caf8a3e14cc6b14c33989630ca649c7a11241103e207897499230d0c43248bb874a05842b882bb11751f8601687e099130d0c4aa4c7f8686254a625c31d039a0c9a028c05112cf0cd405a896680a3014447e4c4793f6250c1a488fc9883147c0a94c33863a0c9c14d822097cf3c1c5f34c2f90920d344314c2b8a160324672418b83163c4a613c957181226b260bc331135a0d14488834312ae30260db886a980f15b40b085030289112e2a28e46820b112c0824bf997da254a5facae5102e0edc73789d897e7009c0158cc1116d18ee28d863a97bf2f7c3674bed836e213a5efc6d317b3189439344c18aba13025e5cc2313020d2c4a1472b8e5624825a2cb451a76259a5b5c58b16d52f060c1856c977f37a44c78980977b2d841a38862972b1ebc4904b8d9e0e331418d4b3d8f5a0c02595cae91445071607a81c506352c961a68a2495af289455fc6bd188d2aee5548e2a9573151433e8acb0dd52ab62a2887d110e1e943758a250696254a543c345123928d651a8a59868a2432529c9ed10a2241a51aca2b10a2244a4fdc345068623ea4dbc933126223e4428c54510a126d61988da51e0e0d0c652895687cf11f4440888715061e941f342e9926624c423e89b505d236924dacf07194a25061a1891e920318d414e48e192aa22460db884a90a311f422143ff8a622bec39382590da6157c56b8aa685d31b0c17483ff10f91eb60f28b668e031adc35a85d70e491b26513869714311a4e4fd869713d90b5e38686b284af20ec34b884a82a3344452e404f80123e1c4c14009809e1a8416b82570d1e1a4c4cc800911de03d45fa8bdf009e1a3c16b86a104ae002447786931332054407a8b9d19c10546027868f05ae290c027868f05ae272c3648a4d17ea1a4c0a882d7009e2fd437e8a848d930b5c027868f1a0e24e22d8cf27152911ce5b287ac8277201c09d4443819238aa1c3c33113550b5e16b804f0d2632ea16bc4730d920e142d88d0105ae013c3488bf31466110c1a98351121e25540d48a8685af11cc3648701009e1a4c1c3899716ba1b343678617128a0b5c1a788fe870f0e14680838682a3054463046c999ae013c34986c918c21b240a884728d93160c364885090f3353c4354851868a2ca2364c33106861b1c4ac89af0ce3353c421463b8a5a16ce2c484248977353c42544a58c1218ac6b9866488e7013c3468cda874f2ee45b3407988e6331a027c009009e23cc03c83a704ae293c34a869d14ba12944ce43b18762257a252c38517e50ec61168918874f013c531416b83660684043404f80f2013c0b58c1100f2013c35a83a702d6134c00484a51c3a1acc1c28f0706322f0418b86f501ea03cc151855b010e108c0d986530ce20ec20b5c009074e16cc36484a502d61ad2252c63b09750e9e2d88c29074e160c2528dbb074f002457b83a710a21ad2412ca5f0d32267a29eca590d2e28ba1d3caf71049013e03c80090e0e14f425d81670e16134c07a84bd00660f8418c83a71966013c090485f94be1a54528485189a623b2412ca4b0d2e28aa29ec53d00f1201607a84bd1c0e2ef229ec7070e2200242c1853d14920cf46d288ed100a265c34c8a4a900b03d4617458194821a5c514453d8e0e1c4413f80090b0219fc19e83511b4a3c8c0188b3d03662a1c5ca869712a909fe52f8697146503e62ab86f080f301e44e7834506860cc448c895f1b4a08b403cc07904fe002407c8c071c3a1b242698df10a791b2646e869d11dd16c60048cd881f303e466b432f8f0e1b2207cc27f00f20d1c07c832f0b6217ea33cc0cd162516c637d8bcb125914f61a38f6c865f38742c48bd917da1bec7ad8f6f0d9d03e600488e111ba1a744778c2b00121bec57b88ec80f3002403c88f301f20cbc07a8f2b0635130e2988e9081f301e44e7827f098614f400488f301ea03e22aac585055d03e61a28343066224644af8da500d201cc11080f88a7b01e453145218a422842261c079065f298c12b407984fe01e419784c30a7a134c2aa84f70d7114f6261800911c20d1c29e88f489870cbc33c86fb0985) (q (ReplayFast.packedGroup 6 0x73e1a385fa822b04544e381cf135a0cc44bb821990d60ccc5f08956839f01cc08a89c7147a086449a85c5039e25dc0678c570b3a13c451442198fc226b419882188fc3073c10cc2ff12ed073e2ce83451966244208ac115139e3ac44934115839e045406780cd04321abe215897e8433073c08a80cf019a3ac464941fb81ea0c6c7838bfe822b07ec08a8a5b05fe0d1c4bf411583f60bfc08a41fb83f63ac417f872a83f701cc0e782ff1d62248461087a0839f08640fd8b4f144636940e78a310a8a21f4443883915ce246406585a1866225fa0e7cb4f01ea2d9c0e7831a843307ec05980730d5e2d3c5118a5b043212bc518897f0a8a11f406585a0843323342ce80f5097a0c6c18c857d07c208641c680870fc204840d3834d123121461a6890c8d5f07ec059859d00e613c45a78a311446151423e811509421686715891889e303d425e8f070afa0c6c18c83e10432071c1c680870fc20bf46f341fb83f612bc35385a112fd12be3538c1483f707ec17f897f05fe3ac449041fb969e07ea1d3c3490d9e1b4c5ec8942865718ac2c28d130da50536689890c822b07ec4bf41138a8635a2041c639029901ce03980830656044c08a83a71496193c41d43a78bd2292a195c0830d4e2972161c1e304860b0c168808682272e7441d4083874e020c0398b6b14722d0c2698a2909ca27bc1ea84dd143622f406d80f3022a330440e878302260cac59b8a3b0b7e393a195cbb910d5044e2f48a36810701cc0418be71e0e044c5cf4083874e01cc5b5808302262e7467084dd09ca0cac16bc5450166213c4138f1707aa2da470a85ef05ae1424431432b89a6212a041c3a709ca134c0398b6b09e200bc0798115010627147b885ef166e3b92041c3a709ba134c5b5808310a2137427284d30d4233645bd43138a8a11f452984431e2e245a041c4f101b60e9c26e84e509a601cc5b5831312f6287c4f98a2d08fa316c2a284ad102e2b24418888310fa369419582d7149a020c670432b8d421abc7c786cf0a023ae2189c4f1022a03cc01783a709ba13940398b6b06560c4c4f58f17144217bc5e243138a8a036c27284d30dd6205c564883111060c4c3fd8d63095e209c78b8d80895f15142574d8196d20b5c431431381e600bc06d85450dd62b24441887d1b4a3c84043811509ca134c1ad831313d2358c1258b3705a235f64be834312b9358e2f48d4d8bde0c92195c11501e6134c6a68ed3005e0c4c1258297166e021c1688a2b0656212a6a6c5e9145513c60398b9d09e22ce269dc0c91c2d2dee4ba896d12e623f42a28b7a99b30d1442c8cd9121933a6219897c89e301cc1d38b9d09ba134c2788ce890a325ec50f8a2d10a22452674cb611096213c4288848993f0cd419888fc946b28d44bc44f180e62e745b58ce1074e01cc2788da5173a137427284d31096213c4138bd590fa0f5444387a508951ffe78b8b68864b0c9452244f18ffe13c418c838d1e0e021a1d3c073074e2f546748113193d33a61d38b4300e5327e77a830097ab0e9c0398aaf92ee271c557833113592abe4e3834312ae2abc43544ab95ca12aa5a1cb9d10d52b360f2884e94833bf4180466f866a243a2d2c34d14650e9e52083a687ff2b9440b8c9f13f219bc51943a7874e01cc1ff81150b491c8e2e189bc8b4b19b44e744ab902e2a7425586850dce2f542d243ff874e0ffa336c6a30b7627243278b3887ff01cc5ce8b38874f2dac1d386a712fe293c5118b43099227dc56683d50a8a19b406d84b11592220c43e8da5068a24641ff87228cdb288c33687238e463e4a336ca230cda33a22d4c2850b5119b6039866d0f652df65be897a9a630f6c4b94bc5966e2ee4427466d819a1ffc3364b7d92da170e2e186a48cdf0f54737466d8a6213c457d8b7d0da61c9c043866f0cda3b723ffc04d034e0462273c7ff12e912361a2834d13010e9e0398b6b09ce2f1406d802f01e61a9c5278b210a8a1bac40b8ac91062220c43e8da5074e021c1c5832704c309845b343a78a8a232c4f18a0f01120e9c52a89e91a56123469843a780a617c459b83a69a631afc3608e72978b2f1403948b78d0a22da1e0c6e51e0218fc1e046d98db2168a273c073090a139c07a8bc49a231a9c5274ccd8942244264ec86b17c20d244ab4b7b87aa06342858b7b0895320e26982ff05fa044c42581c706352d4e17f80cf109e24345f0834912a5168652d834d09422462039c07316d61682520c2ff05fa044c2bf45a185fe0bf408987c88b37243c425834917c225522bfc31b038e3c52039cb6b01fe1a9c0398969139e26fc45289d3138e272c26984e509ba27144de89c30a8a11f47b883d51e2e12ac40b8ac91062220c4e48af90e1a3b8c35e85091bc2057a039c6a716d601cc4bb8a410b3628f43d986c7126a28e427289ef0b8e134c51483d509ba286c1a283431222255c6a78dfb0afa28ec06d86390b423302039c6a716d601cc4bf898312f6134c27284dd12ea25b421989730a8a11f41ea897d0956205c5648831110625e457c870d130212be2848ccc80e71a9c5b584af00e6214a2bec31b0afa0c62039c073182a13741ed40738e5630542728c5b131e01cc1a389f880e7134c3ff85c71b62113c1a38859179627944678072895f2dac25787b3150e320c469829b07160964043806900ca088418d8113193a) (ReplayFast.packedGroup 6 0x1514275847d169e283c4f188cb12fe293c55881fb0f7638e43e8880b1062220c07580af13d21ba435f86c10c8622ec0ca87391c820a742b58429091113ae353899c832f332c52785c713ed044608881970ca104463538a4f022227da0cbc6a702cb155466240f582623102077ca9d15320d9c1038bbb03f6108453682f105e6059432180ef0eca1da407a872c808f0dd41bb8545040e0f542e3844b103a205c3b187831062011c2d381971aea18fc60344ab87aa2ac46e2844a888b3d5c1cdc6cf1c5a1b3428f8613125d0876366862f04390a9e153894c8603151428483e71eed0ba630d894485bf0564369844500d90b5e185830d01d22a32165cdcb12890b0e0f48b66854f06dc413421183d2210a0fdca9915ca3b020f1c1e3169e2c820f1cb4f13ed04561b38363130904462e386a3148d03d63ad82bb1add01ce0f6882c809b057c026898313a60d0c1a2891d12c60cc46b089b8809b01cc08a80f501e601345c18e8b1d121adc1f085ef187a0c92079c11103c501360268cd7009a273c08a89cb01e6014c391404d81ea045403981fb005a0444598804c8223014c067830103e62c4a026c073022a07ec02983e1187a03d41618a3700a6013401681110d4e293c2558b6704220a9a088c84b173a044452042c3805a2a520fdc0f5022a01cc0f187e301e5078e067811f060200bc53840f381e601cc08a8f0705d20f8c0fd81e30b2e291c5ba8a4483c707ec2f88b7e823706ec09040f381e628f451c85c313dd03ce039811507c230f478380f501e60c942c381e281e7046c079824d177207cc42140f3966e0b7c0798ba31d6d046e2f28a430bca046a10ac0cb1481046e52385c313e103d608a807302363a2c4e48073022a046c7448e8b146e03d408a811b00e6048e745897881eb045408d80731d16048c5788e7101ea35320f1c84b104e1ffc6704123822a046c0398e8b024619cc51a4123823604540398123009a014c0f180531d1619e20f1c073022a0ba408d8f071d160b0c06d80f3010e0c947908da506c608547458b4d0bde0b2c1228a2b15722ab40f1884e85872e741618ba302390b0e42582d719c1048e03981150236048c54f8af10bde2d94392412380e6045408d8b8300e6045408d8f0705d22e7c07980db1d1613ac04381a7024628ac1618ce104221fec1a385eb0736050c52642c385ae084416185eb06860a52275cf211b4a0d8c515854510fa2ae44438a1f0f4a13aa2f5c5ef0bd513ae37584ea8c9f3e0451f413b8d9a18bc30d86cf0a36109207ac0f5173a04ea08dc115155e193c08d8651969e306208dc11b0c9f273c66b81151396170c4de80530cd9046e3f1811a8c2b1b3c3668f3b055d17ae59b824a8b6f00b408f4597948617ac3278ce089d712c41ea89ea82370454783811b09d607ec117897889d713ac353842a82370454783811b03f60e1e3538a4685d303d461e8b9d100d07ee02985eb0c9e004a08dc1fb0236291a0fdc073022a0ba41f08c3d03f62d941c384eb96fa25fa1c3cd11070e2fac255c9f714462f546d2444399d225ea174c727198a1b3430b8454852b30544ad41fb8bca3c847838259010e2cdc5ee411582be04544e38977068a26d44884115822a057e5868f14822b04540fd8969052a057c54f8725154a0ba44c74433902e194425542e992d2229c42c86150025057e0fd811500e616dc0fd829513a2270c28486bd12d222944df811500e603fc21989c50a8a368c42c8aa51bc201a42be80db0dd6205c56488311106057a14ac11500e607ec2db80730d6a1c3435b829507c23dc461e89c4852b179c4e441fb822a0ba454f81fb0e4a1dcc22189810696250c1a688fd177e0a545b04443977e21645e58347052a218a0fdc2e903f624840398b650f4107ee039811505d207ec54f870d088613ac4ba8f6b0a8a2a7c386897d0b3a2bc46d684610b762d9447e818d1cae20dc3c386650c121b4c28d852d0b122192275c11505d201cc0fd84eb088513c61a2891689d701cc08a8e87068a2d944894443953e1c34221897b12ea3dac4be854509d636943618aed0c122b4c64f44eb953e1c344bd8ce909d623f4578897d0c723dac4ba889d0b760d2414d894306b60e344f488850f0e197c30486d316b61cca221c7b315e2110c2f3822f09d73c1c06682590f160a6c1c5808688872a7c3868af10bea13ac1a284430987245448b8f17120d110e29884c30b2e1b4a174c073022a1adc039811505d20fec2f089790bc21e7a219c6b7187a32141f043fb8e4a1ad2174c11500e61adc1fd89210866176c40282e9136d10ce35a870d0d6e10cc6078f5688671adc61e8c0f07c10fee03981150fc61adc2dd86b50e1a0fec21988c313be28244bd8a1f149a28b4198847d057a15146d28443122a3c1c12c829b06b60e2c21880870f2e2b240d386eb01b60c6c634812088671ad438686b7158613c4219870d081e29642a2847d08860c4c2f3891295873694198843289e31ad438686b709e210ce4be84330bce25e2278c6b50e1a1adc1a186ef182a179c4ac43fb8d6a1c3435b80f509e230f46d283e107f61b0c1b1812102fa0cc47b58ac31ed130564aa894d1e2e257208ac6a7022a31f25ffc54514592f9e1a388fc97b32d840db8bca977b2ef46a78bca978b33144bc4b6b98b625ea5a1c34314a7256c3f0c06919c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ae2f5863a8d47256c6fd8a4c8c7729146fd89588bd70b64273c95d06db06dc5b442a7868615144708183068614fc02382d706da280c32b83431ec20a9c0c182bd0a8a15242a1853f06ce118427387bd15321eec3b187d111063dec1d2863d0c6a065467683f1077a3632273ccab0fe50db60c18b4285af160c5294183857a0d9c55886390b821eec60e4041891201bc1b3804709ce369417786c30dce22243e08bbb00820cc4250811d92f632e44be404186ce1b0c37388890f82005c06d82ef17760db42f588870f4a1e2454482bd06620e940be8183032a04744b5896f0c7625d422582d70082041208ec0cb023918ee25182bd12d625bc4bd85a51a71139e037848909ce1284336863b12f919e60db8b608cdb1c3475a86cf0d9a147c30988648c7735fc2e7c3670c722b8437445a586ce173411c846115d6060c0ca8dc30c7218d4676873908c20a7475c8831106a2b943f686e707e20ef472044e789ce13bc275457b92ba1c3436786cd0a3e184c20444e789120b641b384e705b20d9c1a1895d09b62fc2277c1b7108513ae1a1895889cf06dc5b4858319c2136e55886390f76220c37444d19bf6266a25fc70d1e6d02362b9808d027912ae2e1898e8893081c20c42c1812e01d422487a9058112265a78489148d02662a28ae6807300e404c4489969e2802240c34512fd11161a2897288632d3c48c4165969e059452340f78696257c19b80f687db2f7c4af43eb866e2fb44d4418b95ca2a640c543e786962d620c5c3dd097e036c0c542cb866213ac49241bf8b0a24ba0dacc1312fd062e1868ca702ad01be026806f11fd056e0498572818f2514397885480df01bc02680cb0dc501be026896506620d0c1658984808f031c26e84db008e24d42e78a3c808f031c26d84dd088a031c26e84ab009a011c06384850992136c26e815b08620d9c03785a5169e2afc52d406f809a031c26e84c909b6011c242815b0862062c1b381b50a8a374c0df806f031a0d9c2a282390d8e0d2431d884c84730af45798e56837f065c3568a4e836b01bc518418b8d4e27da0adccdb11f201bc48340c7808e031c4e38911068a32744bb40c7808e01340638987124e270c48181e309a613944e289bd0a8a06fc4b484810a8a142c45289bb137e0f9c0da80af0dd2202c40a8037102e1e7441a844b0dd615ac0c582fd02b6116c1f583ed03a608e4720448186b60dbc18089a2865f0d546dc430185fa0c9c0e48b38837f26f44e18d3b07aa33220dac47d0a1630ac2458aa912d103260648c71091612042bd40c7808e031c47c80ef868a24841a481be818f011c02680c70d42134c27280ef060213441b384ef036a2b5c50c41b5831a142c1a689e5146627e42a2847d15ce374c74e8831107a20cc35f86c115ca2a2454186e9074a06d4244430191fe336c48d890f120e0d9c18040ef89ca134c27380ef06ce264c336899681df13bc077832e8b3706341d282b3057a254c6fd8a2081df063407f850b0b361f443ea87d915322fd43cb88390bd62b9c2a289ed0e6a310c5178d33145a171c077459b831a0e941a2867305fe02cc63b859a8ce7311c6fd8f6a89df06344c489911326262c285854508fa15b474e8831107a20cc35f86c1102e2b945448a8308961ba41d2848907aa06d615e83bd0369139e27284d311fe243c48383670a8a374c59644d1869a267a063c04709ce0d9c5a78a0f13c6288c48c850b031a1344518854508fa2b9c74e8831107a1a1c54c8817151238ac1b283a5018e0aec16b44d1808e2d3c48c84ef09ce1344251836701fe19cc3e887d50f2e291c33c8583032d19e646589e3141e03bc4144673831a0e9415985f19a32257a2aacc530aa917ae0138029061115565af884289df1a9c35744e7809a23fc0e7c3451e9e2592023c04709b613740e78445924e273c4de8f591991073e02381cf088912ae5a7893c888b13745a78a5b0696257c19b8da509ba08b2218c99d00de262a14ccc6112c9073e0238c5d008e13742988cc512f20d0c088cbdf12b1011e02384a112ee271c1988343184d011e08884e509a601340238927124624c41b38ce7125624cc180893f1eae1c3422240478222139402681cf09a6261c07f85eb137a27144e188a5137626fc09a8cd71396011c25541cf89ca134c2aa82990942139c6988367039e25b41808980839f0d9c1a389f90956073c52842998aaa139426984a106ce0a64197ca1913d615146e98d8285330d9c14c8545065e25b46e98d7e865f0cbc4f883670a8a374c4968a42865f0d9c1a186c70b060cbc45589d513ce13bc4f9870d156227d43dd82bd0b8210c2197c367068611f42a28dd31186277c504895b1bf62d4452685010b9a0af423084311cca2bbc3cb803707d23924245429992ea0d0c4aa89ed1bf628bc14c8367156218e419787bc8aab17c44cf83470aa919b64c5858313323c5c328c2d9133517c6269899309ca12844c58965068625146fd899b1e2e338a2cbcdc1123d04462508111124e24843d78921124e13ae6e08940822313ac08885970bd712844b44597809a261c1b78597134517964e48cc513a102562b680950ad5165e2cb85c399022a922cbc9c9192a3312275c4eb02211556250896489d701341b38b4f13390446250811103c71a9c4e74111822224b42c18111809a04441f281e31676) (ReplayFast.packedGroup 6 0x60c74589131d1613ac35b84f7097a00bc3638d4f00250f3626984e5079a23f43368f1b08850f363d984e509a6126c1a184a5079a37ec18989150b0628d21e6c4d309ca1b1c2528d4f108607c62f4862b03e20f32252c95905b2160c14a449b89a6243c64486c70975060e0c181e2891307041064183830600e45a78bac889f2e2c25088488307060c5a7897e820f24641a1810712bd060e5a7834303050fee2a48bc0875f0e942b982870581060e0c1895e86df06541d280970ae5096e076896883ff161443241fb869224620d3c84906922d620c1c4811232041e3638106823b0e2448c410786620eba080c44f089a1ba207ec1a701f903be026803901de25140808a7712c904064c386c7068a23fc19889851a9e2152077c04d007203bc77b896481df0d0c4c340eb8c26109201cc039138e03ac3278977020e01aa064c367019103a636380e9138d03ae01c89c701d625dc6ce8349199903ae36380e98686255c1988345135a21e448840c98d5e173a02dc8850f06011e2e38c62807300e45e340419672240c1a780b512922f7c12d851b08e500e601c8041008e016c0648ae9130103261a6809595d223f202dc039008e010402d834b1a421284080894280b712844c04047807221640208039068e032201cc0390082011c5b28ae9192500e60c180950082011c02680ef15d225d44b2889b12d625bc2a2836716ca0dbc47e87d10fae1f640c68a9915ca07ec41c8157015e1ba408e830b061a1afc360863d057a07fc07480eb1a7e15bc2868e3b0ff21cc402d803881df060c04a8041008e03bc5b289fb068a37ec48789170a8a0fea239c3270f120cb221dce0d1a0a2562077c041008e03ba218c43d0c61060e0208ae90082011c5b28095009a060c4b2836706de1f446bf8a9903f6328c210436f91fa063433983a4830701340238041012a11cc5b28183068a2d9459641838306311c6fd84f0812b02545a7832f94b603de1a680f712310bce1798a8c8203340c5b040958082011c04a8b4f02010c062c28f54820325fc0808a46833301ec1ce4101819e0b1424d40ef809a11ca04ac041012a15d2064c34305ea25842b48bbe812b011c0208b65068a10c2020c041012a2744064896909420cbc48140c9808201344c3809513a20d4c48180ef06de170c4d14095808201344c380ef06de268c1ad84890d8e0c044b48095139a3b8c6fd86cf0d9a252421d851f069e240a04ac041138603244e280ef06b601344c3836f13460c044b4892706ea0ddc07f8cc90a8a22944dd89bf040e1704252885b012a140428189c90da62d443048d7303310326020848901de0d6c026898706de249c453804709b603243708b31139617044c382070a7e268c18089690202166c2d341018a7e0b9c42387c119560c3a064c4a3008203bc1ad804d130e0dbc4d1830112d2249c1ba8377114e169445289bb137e081c31c85c10202129442d80c90cc614d46b940c98c72119c22f87451c821f9469583d71ccd0256418880b0f5615ac04a846701921d12252c63915b504062e084610202140436989c916a212944a48d7310ce076c6ed41018c723c9475c40ef808203bc4e68489008e040435b40ef81de1224023873281df01040778969114e2c3a077c04d008e122402080ef0e46136e36384da8e47249c4c386af199118de71c887281df01342448041124e261c02380ee8b4b2cc44e540ef8d8e03bc26dc9cd1dc61ac4080c5e1139103be26d8cc88083010407781008b370f4c25b43598a16063474e868515750b2e71d8e410dc9040602088f90202128449041018082040447c41cf8dd21b9c3608e3a8203010416540b981720d62020c489008e01040e7859b164a0d34391859d0b4a14fc2a28101146516961b381fb10622b9a2cdc59b0c6e0d142d2878b143e3a1c50e46378b360d142d2878b0f32151435b818d06ce142c15e83a50fb220e4621863713da176c51646378d6e1e7c74386368f3f27cc3c28a428f17151429f83670d5e25f4517878b097200cc587478b805e2c3a2cdc367031a1e2c2cd87d10fb207ec41c8a1f1972288435b85db1cae27aa3c5c3450b4a1e2c3cf87998f3229323cfc50b06ce063415e8af507491e2e2e7897d0692367a0e7c1cf00811e260b881328ebf18e415e85450a920e944a887d108c2119c54e875e839f01340e747739e7e0bf22d2c70d0d6901be15e8639151e0e92020c489008e01bc02085a50ee61ccc48b86b70bc2244a3b9c3670d6a1c3448b87730d5f1abc751868717751b8e3868afc8b4b0104486806f0912011c37188fd0b4a1da648d834b1b5516962d2890f0ed21dce48a8e8712251da61b385cf1ba6245c48386eb8e1a2d2a2d2c9051212223c25186b50e1a245c15e85cf122a027c2d289068dc70d1c1a1891b11f637ec48b83fb8b9e2cb2020c0410912011c1fd80470dc6128437589788203321c08047338cae0fea391c70114a11bae2f086b68dc70d1c1a182a792c20cc46378da4808301041538da5066212844b942a780820a9a36cc6cf1c5a1b3428f861313f90a9e250897306862fe20dec9431bf625f2020c2a7008212240378367094219b44be81bd0d5e35fa0dec4a10cda06f46bf46af8f76220c3de8783040e170436c805c837b25f41b3859d177606f4343884111063da2153c04100de1ecc24482a70686)) (q (ReplayFast.packedGroup 6 0xc2c08781c100321cb439b8bc30e9a049c025829d1885007e0628d170202064c72282ed003d03f6062819303ae1f543eb87d90eea20e4007cc37021e03f400c80c5001e09140e181c1056218f414841d780ca007c07ec50116a2265a00fc1931c8a040406280fd0916124441e8685003e1d1c37286e7021e18d42a4848f0e95019608082bd03be03747148a9b1b0d0136083809503260cc46d28087036e031401c8305009a08cc03288891102221c5448747150620e472283a5186e043c03d82a9057a02940e982450a022d44369861b03ae24da122c1930e6a0fec12f423381121312032c101060a064c0628065076e002c6ab880b102a00dc40b8a890e8e20d42258e45074a30dc69185491e650196080819300ca08363e98833022607c61f480ed8a0e117c2b9406594f22a0c032404d809a1dac3ba88170faa2fcc1d282bd112639a40f888be80cb03141988da5060a021c0db83c303a603740768f070e7601941688283160a18ac0ebc58f0bba085c12240ed818a03b42808d4681db122c342805d181503760628d170202064c15e81df03ae38a43ea87d70fb21dd43c38839186e043c00782330a02141c369860907da197c06e8358810f0d0c2bd8343129e252c0c980c505ae021c4a282e71612083453c83a705f6222454487470f8239141d2810f06160244076420d83261f4c3b6820d07990e9e06281931612036c1738d2f12aa038c4a78897129629e454182fb1a2e0e9c28085070da618241f68071057e119c1d284870fa218e431a8a99053a0c2c3c8848887db38ec16583ed039d0e9e4a7889709161a1445b805d0dca0f4c4ad863d0c6a0f744a683f3091d021e48f8657112e252c0c983311b4a031418282591e0e3c840438089079a2a0c05281d308da256c1d3888915121d1c1d2810f055200d412685e91dd50e9e4a788971296064c1d385010a0e1b4c304843488db177410b8f04886b18e472186e907db0ac42b2848687d339141d282cb0a92348a1d3c48b19ca1a144aa805d0dca0e9c4ad43cd929e225c4a587d31066220472283a50226348c2a482cb058234b2052c193018a29e454182dd05f60f0c2838889110e1d1c3d28839186e029408742d78686253c44b894b03260cc46d280c5057a38a43e887d30faa1f5c3ec8a9915ca29e454187750f0e20e461b810f00c200f41e182f71876075c11982d71b0e251216bc305001e140436986090cbe18e416b400f87f6003c24543c39a2e0bec638868702ae141c37283b98a9238ea1d3c6331b990d6639b890085db141c16542eb907a15ca04ac039066202546d242dd94f23d0a04ac34511aa0d0c04a4107820e12ba169c1d71aa9097e00c80c50cf612442b9800f07de024c0eb874a81fb031468b81930cf60fec34280fc841b1cfc08741e38d7e2a64572830b0dca18fc10641278d7e0d9c32086e511122a243e08c990749041e3538345020d03f61d786e481e71ba434286bf08fd025604a88d881db0064074c1c11785029634482eb05da2f9400d872d19361d943ef83c307de0fa42b8844b13490256363846c80f70ee41da89d717ca238a026c0271166049c44540398072115a020c72f107500e6020804d138e00e451f834d12220d1c4bb80cb16c601aa026c0410072013477f8976809b03a4020c039012a03b401c80a5012a1a9c4e78e71014a02544b4804100721a9c4e780f3138a3e3407e8f70808302540528039009a01044e281e309ba3e345a6864500f63dc20f1c09503c501060528039099205dc04a80a509922d940204095814a2ba404a40fd8bde2bc2079ceab01fa2c4204ac09501e6260412ac34d11fa2f646f440f38c9a02560528039009a095404a84dd1f1a2d34322817700f603cc22142158986243a04ac039014a095404a8ae9113a2d9447e89670692250c1d3851b0a5a219430d825f0d9a1c9c16982dc812b025409a8039014a121412a84c9042a2d4c189cbeb12fd02560528255012a029418980cd05fd0c4e05282550a622f1210ac975042a2d4a12ac0a50072013412a84dd1f1a2d34322817700f6137417a834516ca130c207425b9332266c4c98f17131501ee26e80530be631ec20383c500f505de3228e691bc612f474581770aba106c28d8dd884ab02943638485068a0d0c353825507d903f62f78724814b00e407e80a504b5060e42c8aa5194a263a052c0a51bc203f448180a50955048e5528c81156503f60528039024603f41a6812300720294189818301fa348453b8678830700e40c1831391fa088e5c58848830712845e54123868a0d1c05282f512360cc45de8da481fb3c244c040ab869a0d244b040a992360d2c47d40a5814a00e40c189c3180625cc52c89c3180625cc3d980a90d8e050c42740a98d8e28847778a90814b03f4054407b88f601ec0558223014902a6054803903063a2c4e440fd815200e40c184d309ca27146268cd71ee103be4838e69121d02a60778367030600e40548b8b100e128442483590a7e15147c5884a8153060c01c80a9068a048c09a84d309ca2dec6bf40a98072060c1e681230072060c5a68e8901de126c05480fd0f6502a61f18367121e245431b831301b6014c2f98c7b0242101c054843508f503f601c8183169a3a241f1804d094a014c2f98c7b080e10d407e847a894b0d0c74586c70ce2129224dc7b30072) (ReplayFast.packedGroup 6 0xb640fa895c8053024c7838ae305fe2aa40c98145106220f44198ae50e8e2a0c080810f092231d41da801b1d3a1b942a18029050e1d2c07e87a6828b0bfc17e81930e6a00a404ac749123d00a618f86c7055a1d6c3e58d7106ad009e2b981130fa21f4c3ea8ae515061dd404a4025804e00940148e78827b248c098c2bd0175024e0c983a50fa21f4c3ea87d915ca2a0c3ba883907f615cc09880931552043a098c57302262aa404a412d82021d5c1658124812b359c080810f092231d46af83b50129049605d80b10223247c6fd893a817713444a240b19baa361a04ccbad1279023619386d3049e3792031c06301320d8c1ad86a71b4a0c9c19483491232185409887271d6a28441318b6680c7018c2808cc50221018e077819303ae02641b4836b06c60d6c0e086a7141e36944af8ceb06522f7c09284fb055e14dc48c84271c5a02fc393865714ee24f40588063030a1db43ba877d106a0232031c7390eaa20243a9846900c60baa058c3a10161018e3a387810176018c09e40b187ca02fc11280491d9a1dc452387410b06065c11f40a58e7220243d3804908d102660b286a712320d2404c409587de02540a240998d4e0a3c0b286a71232142c07780bf1196283c0c9865701322224440888715121d1c5418839074a043c24883fb0ae60dbc00d8d5f07de11a40528801055a1d5204cc65702ca1a9c48c850b01de02fc46589e3141e064c04c87d30faa1f64541877510721244087811307f615cc0498d5f0419026632b86a712be059448c850b01de02fc4658a0f032607041d28099107a20cc3a38a83021e124439f83bb18ea3a743728549050e1e9c02489f7148e178c6e4409992320cd40c983a50a1602fc4658a0f02262b9c04c83fb0ae60dbc29f8a3103be116c2168d5f13ee202c40a8a9d0e8e1e04084813d01b602c4096820f0ef21dec52787e50eb60f5c14385a883bf064c285857308b20dbc1fd8ae7074a257c31281df044f29dc49e41df8552232c4f18a0f055a39040ef8a46841b0fbc0a241f187f60ebc37286c30d7e1b041ab87cd0ff9078e1998da483c31cd42b886e708d21afc6038802828b11a44018801028a1d5435f8d9a83bf075c37286330cee174c5a789e30782293a0ebc6a71195070e2f4862b196d07060008b8882ab35ec70088ec828733144764127819223ba07ec3bd059503be077803911da00e400088db05fa00e40fa81ed11b235ec1a488d481df000401c82ff11b503a65af886081bb17cc5054021807a0082000c001178d030631486d2814b12442b9810f0126357c1f7846900961d4440440958dca0ee4373400180021932038c03d021d0006000807114b101ee03d806e80e3000403883ca810f039c31b407180e200045f6407b8b821d7a038c00118fd0196367800f9c5a003a000c001182d01366048910803f147c0aa40078a02142c06086ce800300041ad8107066236941a28343000e003466988fa801b002c194895d02621c3475a84791c19001e0008343068a0d9c1ad80950662369406280070eda30dc06d800d063223fa007ca750a6d00361ad836700160c644a2400780020d0c1a2835b000e23ec1988da50e5e2122003c00106b60cc46d280070016225a003c107012a0cc46d2800106b600e4541807b06ce001c233800b018a2514193800d0a021b4c79d8cf7062d00360c98573107a1d1c3038c3719ee33c2003c3311b4a0d6c1b4836b06ce001c005c447036e33ac19481311d75001e1988da515060314363894f128a1ce41938259049e001c005891f02863c8418c826501f617dc734829d091e2532005c0c51bfe077c16940079506345c53c82dd05f61404283829d0d0e1b4c71d86090bf900060838095032603141a28343000e223c48288fb1bf6245c000888911022a243da8747074a0afc00681d3074a0af447c810f006a0aa412685e9122500060c988fb1bf6245c4828909111e00043e98833074a044c15f81f08003064c47d8dfb122e2414484888f018a29e45418d17001623fc1738b0901be2f340078071057e119c1d287d10faa1f6454c877510720c2c08780610ae6070400085070e621cb43fc878d03c5003e06281931612038c06f82e700ca007c3e887d515321dd4185810f038200640f0400b922e064c062800b057e119c1d287d50fb21dd441c810f00c215c402288f90a8a03ba005c305018a2a0c68b8a79122e2414484888f03260f0c06e88f90076245431c805d13d21ba434286bf01de15242178b0708c216fc1588950800f0d0c08383311b4a17ac08380950326021c0628039009a002c00388891102221c4428a890f6a1d1c3e08a83107239141d28c37021e01ec39a8091001a0bdc00c800f01d20c2a007c193018a003a006c0c5179a0292003c095018a064c0268107010e1a8401c8101000e0afc23383a50fa61f543eb87d915061dd43c3883900f6345c08780610ae6011428085070da6182424386650c7218d43fc87f10ba1001e08080c50326002c00380fc8017009c584889e800f064c06283b7000e002c00683b51312355c1738b0901c6202c40a881115322a243da87470ec60c2c72283a5179a043c0fe82270e9631cc15481d3006a091c23085bb07e103f60808193041a04041a18193018a29e454183c305ee019407e8b0901be038c00f87d10faa1f6454c87751072))) (q (q (ReplayFast.packedGroup 6 0x836024810b0ed61dc457287411a6a3da20f8c34d17cd07866c9891312b201a4421418b83163c1c0f089811a3e36940f6c34312c20d14652891a83c3347c6d2818b03af2f2c1a380c083170bfc003818b03ae371c47289f901960d3448341d791da032c524834d1225062e00383e503ae062a0efc0f1127d075e04580cb1c0230ba0c5c18b09c623b20e0c5270d95065e52785bf02cb0594523418b8d6e1ad438c85f4830b1c4c36786cd0a2e2a9a0b8cb8b1085059652a861d0e262a020adc5dd1d1207ac56741578e3234a20a7c82d03920c9a039c1f300e5025604a81ef1df105160c78756800f001c36b839f090a070209ec14f0a3e11546ad825d050104c658c8e5681ab121406a412d8d8e095207ec34b069a0492003cd3d0dae0e7c242800701f903c61a5834d01e23482074c2fd03ea0842003c34d0dae0e7c2428001000e03a4094c34b066e369417e8d910227244c277895882232b2c0ab40fd800e352a038c0c300e103a65df80c793020d2c4a180c1869a025e33c88fc811b31bc48d408b91ea01ee1a6833711aa237c1a588d9036e35ec07440639b4a00860108326808b14cc060403d94f60e92014c82f0a95001e00381c105fa21ac0f68a36804b144463a400780c603bc0e08007004a009e1ad836706c6369419380211e8100961a481e305fe02cc01480450222025c0308193004a1f6c15983a50fa21f543ec802715322b943ba88390a02141c080810f0212306c367803d01b61c344f08a2f13ea361c0f084cf01f9011617f80b300521f6c182819305720e943e987d50fae1e8c3ba8787021e042401a80db00f6012c2338061008a022c280808d0da61824407848704de16ec31c824f065a05c41ce82a1052e092c499892b16ae24e203dc1930166031a014c2ff00f6024c0148111971631345b440298166064c04b82b3074a1f543ba810901b600a203dc2ff0166064c15c83a50faa1dd408480db00f6012c23380610a021b4c30484870c7204445c58ce1195a2152088c029124501ee0c980b30faa1dd408480db0fb220e407681131ace1f445728101004e1404369860900f62e2c3e78ef7086a3b9c18d407b8a021b4c30480db0202064c0148989124601ec1f6826d133203944c58b57132500a62bf82fc804f1f6441c81930052009a07ecbef0d0e0f0452640c78faa1dd408480e30fb220e407681130fa22b9408087d31506009401385010da618246ab83ec812f24ec47c870d0735024e4cd84bf11fd001e0e0800706b60d9c1b18da5064e031c010c2fd1e0e29ba003c06301de070400080390042024c003809705fe02cc03081111716140477886ce80c3064c03082bb01631dd423840978d86064c15f83a50fa21f5457287750cfa035c373853f1552043c0848061008a036c04b892b1272144c49940078a023694367870d000e140436986090a16064c15f8467074a121c3e887d50fb218e43ba88390ae214fc2a28aa90162043c0848061008a036c04b8939124624cc49584cf0315024e01c80ef0382018c00080210a02141c281809301fa104c36181290fa21f4c3ea8ae515061dd408083730dca0dc431a8b228253064c1d282bd014a1ec207ec5011b4a1b3c38680fd000f139c00340fd8a02369436986090a16064c05880fd074a1f443ea8ae50eea359c08480f101b6040428185070a16064c13681250fb6038c06483ed13be27645ab89d4824b25146e588fe81fb369428582bd01e3029404840b185fa02946c880b1057a0e943ea87750212036c18d81c7108502c647c86ef123d024e55481c08123165c47c40218326008455480910e7e04b41b740918faa1f643ba883902b6043a025c2bf08ce313c1d240218042225c5f0881e804300846d2819301220e943618e9d0a8a15242a1844d1552024c418883d10662a64572874715061b94087810909220a1c00d83b50e8a1d3c3b380b100961e9c693813080970ed400d82bd1c760ef402540b1860a19d40784093814a024a04bcb8b100e153442584cf0971024e0c980211552369404883a50d863a742a4844d0d8e057c049809712461e9c14382850dca2b4420c4097832602443618e9d0a9211340c983a5055a1d6c3bd83350a8604f4177868b01be04a404b803d021e1dac54c871f15ca0a22049c33503260e943618e9d0a86113415e80ed124624a40f8868b1112220406f87471506024c087801b0921025e08880b103260e9409e82a9066a15242a1844d055a1d6c3ab877b0252025a058c94b1bf6278204bc2ef089a1b0c09287b90f8a0c8c127863b1aba0b6407e827b12b9024e2b983a50d863a742a48543089a0ac415e80ed0cb2196c39c8c73125207c43fe888104a217f2048c6c31d3a15243ec88391552009a010c19301262aa401480b10042025c0488b98825b374408740b1912e29dc6fd8893057a231a014c54907f63a744198a8318e900860498aa900520084052cb8b14ee2d62010c193027a0084418883d10662a64572874715060404087849118ea0ed4096402183261cd408985730042247c4948dfb12760ac462182c1111222043a38a83021e3d4c2484021827a064c15682bd0eae02942068d5f085210b4405881500422a6405840a58e7220240528469021e1dc431d87410b062ed4351412d80363a743728543050e04b43a28757077a1d3c058804a81fb) (ReplayFast.packedGroup 6 0x347c6d240d5812a007c32b82d70dae027404f80d505fa0bfc0e9814f13f2209c1a581b71299053e05980491bda1e6c5e8810b01b62e3206ac0950ed20d342fd409d81fe086c12b40958cae0b5c34a86d7031e217a00fc6d7003e002434a86990d1a025404e897f12ca25ec28e804e813b025400f868d0d321b5c0af870b0cfe26742698e87132d025600f8009012a236a04bca4f038a267204ac2ff02aa035417f406d8692350a029c15b0e4a38d200fc01f03320e6c0348053032a01b425080950f660e7204ac01f033201a44ff806d9b4a0cc404b4053873e23e41118260803f0d6436b800700d2195c16b80950736066416f8369035614ac1e685bb0b7a172404e8597036a256c4ac894d06ae0114029801f00da2d6204ec52b03560e7c1348343029e12844bd897912da0bdc022805301ea007c1d7806d83ce084c036809d048d053e29581ab1242032c0a9814f06050da61cd8b2886b30e6c0cc806905be30044ff42df9232025c13bc22d18250666539819884c302d447e419986d20e6c04a80070cae0b5c03486d714e606620dac1b706b106661cf88f31232066411681b4833314ac0d580cb02a60c9c3698303045a09840e48ed882a7032c36981590606054c13b812f03320b7a169c2d312490e6e353834500d202544ce809706d7032463e43239baa1d8204bcbaf1279025604b87b3012e065404a8069073625fc1ce86a4812f001c034865705ae065404a836b012e0d0c35285bd06461b1204bc0690cae0b5c0ca8095012e0dac227839d079b065432b82d700d20254352836a812f0f3404b8095032a0e6c5ca85cb0d4a0f321cdc4a10736337a1e6c09706d302540ca80691b4a246425085a0812f02540ca865705ae01a404b837306d5065603488f318020da2025c1950095032634a80c8804b1af401243cb8d2a3a6a023c69b008d020e34a808280b71a6c02d4177898e05da1e1cafb0db1056e0ab815a87831a5c22541058e123542015c02b02090ee6266840a876f147c5a843b5801221c21d7c0cb16c10e9e1cf8bbe87130f947c243078c3a0c1a0f5c1eb17490dc621f83ce812f025416b800706d2025c1a1837106471b1c191852b1a9e0d62191c3231226149c28b858512150dc616b809506d2025c1a18b8e812f0e241b880970737128468e437186e2250a1c4c26917120dc6250802105fa0e3442481c91c020cb42398b5b0836108c70f436b8d8e2464250897f0712304a04ac06906e20d141a4839b044a0dac04a839d8b7a35fa1cdc36b0b96025449043738b9630321b8c069068a0d24352836a86df153c2bc436b9a36257a1b4c0690d4a23ca1accb5110850d5e21d804512b10c8e4898b5111f50bde45186d285db29bc17e42eb8b8231f2174c187017e042211fc23f13010b5e16b8a5700d2296c5a0885685af1a9c14042d394ee251a168ccbb14d1009635f86c10d0a0092127c24f13610a0603480f68483083c524406980d2001c141824100d20d1c6a4406980d2090400382cb0501095612a80d685971c3c73b41e183c222020f9c5e903e63c3a140c0690482347c6d28b33018d090600382810e1e0b2c5218241050e2912165c00705021c3c71a80688483001c1408241050625e2120c639000e0a04387806918da0ab451589f107aa16fc7c188ed04823a644cb42c1830e02fc01e42418d660bf4120864a857718042c742ad8be62d22140c2811c2105fe26f8b82828b05fc0a2428180d23c24052c34b014901a600380690522001c034870f050e01a400382ad1b4a1c3c14042ad8e1e1b5436786cd1c5a0a6628b87ef0c62180c23942918e1e09ee5ae86d504f50a3e387828685030cd450b8cdf051e1b3c14086cc851f149c31786d0851b03fc3878997148631b410d884285131b5436786cd1c5a23fc28b84f306920ba2143c6cd0d9e38b430982858a2e1092141c70f068a0d0c41f42818c36145c485427b8d9a1b3c71686170a2e242c1a48e0c824f23c409388dc84df098c1a486d511f9098e4a186cd0c5e186c367851710c9097e3bf8a50848b29242c182f5073e308c663885880d3001c03482450e320972118c6a10ac608c4205425d95f22922122c347048909565688016848b01a412285e1000e1c643594253812e2f2a128c77f132d093e5298914848b25e4106c20d06962562108c2450fa907b646881ec80d301a410885fa848b1dd43cb87e6847f0bd4611885918de2efa119c36d122d08460348583041f0cdc6d2834b069a044a106c21105f908166d588fc83c32a0c5bb40f3809208f2034c0f300d224fc52b8a510192267a034c06903c1025604a82fc80d303cc0348619073e2dac1cf80c9053101a6102834d122e0d2c4ae8d2100d22da2102c205069a24541a5895b0fc23482102c0c9069607c64a28ad5132d03ce079893f03c303c439540f3873e03cc5288b6b031f0bf467081e90696256a079c0f314ae062e30c845d06962572079c18b000e158c15e85c10c72347c6d2818f04a626040628a491b8e27e402481e1026a0d0c4b08d4f0afa036c146810b03fa1dac3b6831715ca2a0c1ad80f300b907861cf8858831f001c1a6834b03c22e5c0f88dc7068e17041a586bd057a226c4b5896f128601a42be80db12da0124106820f1ed22224544879d074a08f46c2817f031e0814313420f86b60e8c18b87430219)) (q (ReplayFast.packedGroup 6 0x38c0aace9300db01b448d408b841e260404581519e1224fa045c20f13f200a451986d704fe260406b804902a2267c1b380e7011628fc0a9c0c71c723aba045c9f914661dfc52880e706ce012426b808b14ae0af4058817d030e246c068852502b20dc424c40b1816204320a8c20f130200a407f82fd1a82192a0a2c2bd1a2a3114714412d91fe241c4888049018d049e749890e823b15c46f783f681eb27644c480c713b5038e26380e10e020f82045c4d7011503862638e5e81bf08ec10080e081af0e7c06b800900d20f6a06bc979041a292206ac34b12a60d341f5890c818f0d9c0738ea0813b1c640ab8c6d02cd02660738a99018e33e4184407b943a006c52240738dae1b2400d853c807f14542904029805200fc4bf87b300e600a401f897f0d8e0d0c1a2811d12bd01ce01f8c190053027401f8073005202641cf80090dae00e403d83450506246c0668afe813b00fc0398029068e026636b839f013200e40968df51301026636b86950d32013c4bd853912c9025e0eb8de881171c6465a402980e600a40048069073e1b5c01c834705062892014c03f005225ca03dc4d309c6013c01c4073807e127446d405d8e1a1b3c296851b08f2109201fc05d007e0bd40148b2a80bb00fc57482f5005200fc0af86d7073e264434c803900ba3e0c512405d85ea0d2c1a684a1040900fe0af82f50052239c479803f17ae235a01fc05d11de00fc74388ec807f01ec47a805d11de34cc47888dd06ce135c26384d911d623a447285450472063401f405d80f623d446e86d7082a1674093870d0d6a135c4758367098e136447488e50a8a374a01fcc5d11a900a636b805d0d2a1a6401488f3012e0542014c05d0d321a5c34a801b0dae00a401f80731a661562014c05d0d2a006c36b808b11b625f4027802912f5022e02e86990d2e1a5400d86d7007e01cc2ac85d70d6e320c045407391e228bc28e8a4c80bb01a41408a5b00d2001c00d8164807f10544ce870b0cfe266c014c4d31cc5006e00d80290f65006e00d803f00a72dd46bf403f803625fc01f806880532d3c0148009003600fe34a8d7e805300a400d806912fe09dc48c4029969e00a400d834512fe01a434a869912ca00ec4bd4029969e006c029848100d20024490809d069225dc387826280372d3c00d40258c0e07442c74021971632fa00fccf70629006e00d80730132298a00dc05300e6026400d8919133a1a64003852b003e1cf4532401f80a601cc04c899d0d32001c00d89190a56293c31c802506ce1b4c30483b10572007c444888515121e1c1d2865f0cc205f40cb845913ee291c265836f158d007e48c86390dd214fc5238813158d006e0398099004a128c4ce8021003e02fc0c38a4f0c721a640038a0f13c6232c02980d5057e0ac415c895f0052222444088850e8e2a0c3c182e9021e038c06f8757007e1d2c00d860f092100fe52789e31196065c01f8209156900a631c8699000e158c1b3801f00ba1ba434386c101ae038c01440d79b5e0ba206ac01f017e061c31c8699000e158c1b382c1074a038c3e887d315ca2a0c02e86e90d0a1afc3608d59085e105a012c0730132298c0398099133a007c51880e7149e0f8c01282551b4900960398099004224f459e805300e602644ce8699000e007c0738367149e18e4063876b05d2246429586d30c12216c4058563141e278c05983b1004a042c15c805d1a1600d433081e10b76065c22c83bb080627da063c69915322b946eb8c648133008403486991dee248a039c07300420262039c0210cae1b5c03486950d2e031c17e807301aa24dc2ee82171d1212d456740d592722e2c67040c7895224ca031c35b06c6018a010cb4f0041020e74a81448043008436b8083000e1a6465d870a813b007c34082bd017e11dc71588150dbe2af2041c021003e014c36b80830d2a1a64385867f133a37f42ea828c81070084034836b13390086041868d00421882041cd0701060084531408381aa001c010801f057a014c36380ff090a293c0418da501ae222419a8a8912320e94295817d0fd5020e010800700a6020c04e838d148e031c48c852b0da62b1c2a78812818f233409a80c70da6149c28b8a1102663354009409d80420272041c0530042293c2e08639141e278c46680d5000e158c15e8a3102a60e2c04189190a56067c36986091a16197c523885d158e2a0c07a80b30049020e00f85c1057a061c05f83a5007a01bc3e884a70105054e0108007013b027452340fd9d9639645d4831c81ab0d8c6d2835b000e008406a86a7013903560108386813b014c04e8919018e1b4c293851706922844675895e818f18ac5f1409d8a563cf40228d051421008600f80530dae01a434a80211b4a0d8c063809d013e0354199854c81ab014c04e8f890dae007c0348695004236941b1826d0431027636b801f00a601a434a80211b4a0d8c04e80c782ce3e2451c826d0f3d008615e822505fa0bfc0e980b3018e02747c4809f00420d6c2c182bd0cae3d8406a89ef032638a401e87d501b61e5c61c831a81ab09b451b40c782ce0a6c7c4835b1472064c01e80db0f91014e02983a700a6195c16b8009018d014e029865705ae1a644cf8d210cae0b5c34c805301fa267a04ac26d1315014e32b82d70d1a1a5463e86570dae0e7c06a809500a6077a06ac0d5029f) (q (ReplayFast.packedGroup 6 0x64c29d853116a2330a013c2bd0b9a012462483a503b61f543ba810f0b0602f41958156801b03fc16c8291004e27b44fa89ef0a8a003415e89c11315009e16c829101fe00342c1818f04b602ec517877f1499005e005806d0052009c6d2801701ea0cc44b640f581ea005c32b8333066206f207ac017004e052402d8b95066206aa02dc33112f9005e02d8017066a3174483401780b61b0c0a480170e1a03d449989350d2e064c2a28e9d0a022db46c440f581ea1c3457d40f580921b0c07a866f066a04b207ac53b0e1a1acc2dd81d7056603d419a88fa81eb1c3435a8b6d092a0bfa00bc149002e24cc49d89350a8a21f40c98130802f052402d8f6118ba0124361853b03be31241d280b10fa21f543ec8ae50eea1e5c41c8101021e08d411e801d01ea005c1fe8d0f01ce11943ac8a29121e04e42b941df857a0cd448b41d784220e920dac2b312b5005e49d8a2f1336245c02480e7030e323400b41498116016a049c90f11fe1dfc48a405b81fe052404984e900b5054e2c080691435016e36186d702a632e40b380691262286450d8a1f009221f46de8ea100b6264406d81fd0635054e039809d00d224c450c81531435052636b869300d227aa04ec07300d22882049c6d702920274049414980e6024e03483350bf1009e013809302921c340da870d0d9a1b3c30983451a2506d671686cd0d9e184c28d88648293009c049808b02922bec0da80df81be25b20dac1b5038b13c44be4149804e024c04589f10dae06d4517897d1476021c0cb8343133614c412c895d0da6157c0a441b5926e0e240d581b5032628da0dac049057a0e9472587d4835725d44bb81538a8a064c11c4093804e01740138df501fe00340498153125627b44fa89ef057a067e2a289c082a7009c6fa86d701fe0034049867f02a624d443f8a290092039c0588c5d0a75054e0cf893b145e01240738152833f064c1c4819f1266039c2a28e391722206c72b419f8326012415e8dff01c329fc62440bb8dae3d5c0c780c903262ffc11c40939246262c4c989950326151411c805781260d2405d40278dae0e7c013800f809e01a4007402781fe1b5c006867f00d224c450c899113d61dfc0738049143e009c2748a1b1972064c2a282391441009e498870f142e0a1c4868a21030e0af4058400d85fa3c1c585864a801701b4014835b06c60d9c6d2800d0016009c02b811d026d015e36b839f009e01a40708057033e0a0c4ca81ab0e1a0c045fd41ab8b06096a0cfc0ff1e0506562c2826480af1b5c1658000801700a403683631b4a00340058027023a007e00f80090d2a2dba005c02900da0d8c6d2800d06ce1b5c013804f003e065400589231316264c02b89950a8a32843284057805201b41b18da5004e003436b804f003e0a0c0ca400b86b6003401386d7009e007c0ca80ff0016015c0cf85e10e1a1b8c30e8bfb16ba124c0fb419f8b0613c436b8f5701be04ac10a80bd1bfd065602b8977032a1c345fd852d0a3607fa0cac5830885015e38784d70a46164c358401f80d21b5c1cf897300021c3c5ae8c7e801b1b5c0068027003e04dc263805702ed04de36b839f026e00247c48000826f25cc00d8c4d12f903860708972803f1b5c0068027009e01a41b3835b01fe007c0708195068a0a0c09b800b132d04de47d8dfb026d055e14a8956826f243c47f89110076130a070c965189a31642218df512ed007e36b8027009e01a41cf800f803e25ca006c00d004e003c4b6800900d227ac2638b110e1a059406f400f801a009c1b3835b001e131c02b8b110e1a059411784c70dae2594490897712fa23f40708f6108c237fc1e9813702ae20d20b2cf270a62369c00986d302ca125a0cbc70d09e1015e387805682cb1634218400f8dae0e7c0078009003f0a0c000400f92e6006c4be870d0cda1b3c137800e801b0d9c1ad80ff0dae009c0278069001a25b44f5898b068a002c483400d81fe1b5c0278069032a0e7c4bc82830002059400f800c82cb1b5c1cf804f050600041a2840f02ca23ec47c85451bf6328448b419586860d244b28973001623f200fc00b132a248c4c985451941002e005801e82cb022c48840df868a241a00fc53106521b4c1938ecb1e76007a045c70f09ae015a036c32f0052022c0b2806d01be053c07f86d7032e0654335819e832f28fc07f86d704fe28cc0cb899f06ce021c07389811c7207cc0fe8308832f234407f819681bf0594045893f0356037a0cac82500d2065451241ab8b06067e36b885f00d2289408ec4c70b61037e014816500da022c51f82671466151436b827f13f201240c988cf13ca284c1ea85c71e2e1dfc08e8db114ae267c22c845b08c618cc31f86430bc2067c4c081ab07fe1dac3c98ecd021a3b2417c80de8357064c1ad8e7309da120c18388210cee1d1c3ce82a919f5067e56a843312c21dac3c982b3046901b60b28d1f1b4a0664512806d03da2602036cc5d00d9066636b801b00d2295c1dc827e832f319c00941958dba39420c7c9ef145226543bf8a3882cb0d1c690808b06960d346c9825282bf14fc6f1415b801200020acc01b00d21a644cd40e392e6013c03440878012021a045c08b048a0d1c04540d7923e329447c408b805203fc06b808b041e26040718e510bf60f820abc0490eea1fb47668b0107e9038e26386d7073e) (ReplayFast.packedGroup 6 0x21c35e804f00022e2c7688e6d05fd013e006817f001500ee006803b0016003473886d702ce01a40278087055a300c000404f8dae059c034800b001a39c401480ff18ce05fc000809905fd0036031804f0016003403984d9197a015c6c589210b62002c01480ff00de1eca02bc063009e002c26c85b1005202ec005800d009e01cc03184d901fe015c02f8a3700de3694361805b057a38a43e88ae506623da2037cf2700de14c403386d3002618040db863080df01bc2c781d101a638fc239406f8846181c239405f80c6013c00584d90179015e1ad836301023692027c00b00c6136402f800b001a018c26c802901fe01bc02786eb0176015c1f1805515ba0272027c06f009e2e54490889506860d1406b404f80f6160c005800d00c6013c037809f005203540c980c700f6167400583e5057a38a43e887d9102e2b9441c810113ba28ac2a28e6f015e05841ec86bf0191035603d80bb1961031e014807b01fe0d6c1b18da501fa0ca203dc0bb00160034031804f005201bc07f83e300aa01ec49b809d946e027404fc97d00b60d0c6d2895d068a08ca04ec029057a38a43e88ae5145627a4521407b805203fc1ad83631b4a0ca47658c3280df002c03184d90176003401480ff0dae01ec33f805700de167465c809d013e03540638a2f0b06037a063c54501ce031a06fc2bd033e28aa06ac0290326002c1f28993131a26244cd8545057a38a43e887d9102e2b9441c8e6f0dd202bc0b083d90c6a03263608dde813f00a407f800b00c6136403d80bb00ae32c4037409d86ce32ea02bc6d70cfe24d449989230a8a015a037c063001a002c027800b00c613640068141005203fc005806307c6015436b84d900f619fc05d853b146e0274037809f145e29340738e390841027e0648a4280df264c4cd89990a8a01ba02ac4d900a902761ad811501030094193407b85fa1adc3258081140d01ce386860c80c7002c03184cf001a1ad43868785013e287400d80690d2a2932031c029001a01ec05d86d701160004031867f00d228644c8854506ce270415e82b302560272031c19300f603fc17e806305fe02cc325808100c2071c1108d3300e6027403482bd143222cc4eb8e6d1c5200f42a2890d0fa21f640728ae5107229ac0e740bb801a01b600584df1ee500361cf800d11a201b40c1898080db002c03684cf0dae0e7c643800d001601b4267819902aa2892006c6d7001601b4267800d073e321a006c00b00da00a407f80bb001a2e5c2678410801b02ec1a3800c8177002c03684cf069a035405d8e931225035600587f50316006c1a58da081771b6c2c28aa080db0e7c036823f012e01b600586d7073e02ec26c806d190d031e71c8309061a035434380c681ab08ac4e0406d80da160c120406d805203fc00580d50fea02ec26c806c80ab179c1e4805480db01b435e8029066e0d2c1a68da5024a093c093836701ce062c1e5809080db01b452b40d585fa351432580810f8d02ee04380bb0dae19fc03480d4817700a407f82fd0c96071c42786d704ae01a204cce6d10a102063258081054203ec18c404f8e1a39ea000c6d7073e013c00086d701c5022e36b815280f701ec49840878dae289413f806880db24fc52880c9133d0036005897300361fd44be40078c42001a005c00d0016280202bc36701ce009e71c8c6502222e42007c7ad156d0036523800b80da0034007800b1f121b5c0bb400b804e003c006806d0016015c2f485830d6e3134043808b0686055a045c1c309262d42043c44312ed015e006800b0bd2003c036870f1c1d002e013800d001601b40148057189a0f7c192803b011602645178a3b12fa021c4cd408b8116262a04cc03b0b161774515886b0326151472b88310132265a045c96d13da021c4f74057801e022c0364027801a003c53b8b8b18ba069a007c00d00da009c09b802700da0e7c36b800e804f00340368c4d14ee2e2c17f802712a639b41a4890c804f006c03481590d2a00ec526401f8c060cb2006c00d00ae01b400f807b023a24c200fc00d00ae047402b806d003e015c03682d9005201b402b82910016009c02480bb1442286c15e85cd1bfe064c07040bb803601a434a8ca880af003403686d7073e015c7c480bb1242002400080df0e1a2c4206fc00d00da015c7c486d7073e02ec49080090002131c1a2816511f102ee02b8d8a80f7006c034893b0d2a34cc49c4057801a01b403d870d1622015c03d806d0e1a37ec36786cd0c26037c034800912f1015e036807b0e1a003458880bb00f6002c036802900ae03d2095cdfb12a503d64f580690d2a34cc4f940578e1a1b3430986cf1bf6037c02b806881bf0f0c4a983490299015e0248dfb0e1a195c34a869901be064c02b86b30b7634cc0da81d681bf34cc51c40bb80da0a3c03dc029001a002c03680bb01ea01ec2638b1102ca037c095819712f904ae29d82bd074a1f6441c812b028a395c1e9815e825704ac4bb40f580f6131c05ecf27161d02ee0068f8900d9009e4f5801b13e9005e387828304dd0036005806d0052005c00689330d2e01a449880bb004e1c345fd852d0a3606fa013c6d7004d02ee34b80691bea24c2013c5831ead0036006801f0522009c4f689ef0a8a02ec16c89f48177064c0378ac4804f0b64013897d068625745a8834502e5009e14881ab004e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd43cb80710086031c52880bb1465010e15e82070b8237e4210823d05e2010c105401b866e369404083371b4a0d2c1a6812d009a006c0788125069a00ec0358911122e24144848063121d01ae035803b036e02440c98509012a0af471487d10fa61f543ec8a99102e2a0c3ba88391b1e01c439a80c7109502561b6806a81233024035c34b007601ac4aa895d1296253c031c1930a12039c15e804b1ada049c7148547016e047200dc04d025a0cdc6d280f7014a0d2c1a68091024a006c1a6803b01fe018c4888917120a242429d8509057a012c71487d10faa2a6454e8775017601c45fe89151b0e170421082f10415018e00d8063007630240c9850906da0af40258e290fa21f4c3ea87d915322a0c3ba883900e21cd471b8aa918f1018e1a5803b01fe01ac4ae894b129e064c28482bd009638a43e887d30faa2a6454e8a830eea1e5c05d807112b638dc34e85c1084231e4081820a809b04b419b8da501ee006c1a5834d1b7e044a00dc01b009a0d3401d80f1025e018c04a8994825f04e44884063869604c40db8063104d047606187d1151a0c42031c34b026206dc01d8c09023a09b46b5404d814a0cdc1a5834d009a018c089404d824a024402681b71122209c3bf824f0b06044a026c12f08de093a00dc34b069a00ec242801b01e204c40268139026e025604a899a827300ec48b826d120d04de0db811d18a6209c01d826d14890476059811d104d04c601d806b12ba09b44a6412d825a04c4005c48d001504c60968096825f25544a6877f123d04b608a8a5b149204ae3818af88253039c0c9803b0079049e4068ce4823b14240c9803b00c2306c3b5876d0eea2a64541883518f2124439a83bf1c6d04561a681288223266c07d8a2e820f00344ca8a29147e1a0c07dc0bf01ce0ba407d876c82032e2c15d86cc81fb1c142a984f51be606c207dca831c4d01ee03d85531b52109428b86ce81eb004475e40ef80661412076cd7914c2184c52240e585860c0c09e8b6681c7180421240e19cee05c2049c6ff0daa0384489806391f236fc0318583120e141404940e18596244a06fc5ed1d1d031e0738c6506ca0c247a482f28177176c2678a0b07ba12f406d886906120ca40fe86ed0b71020e15e803b0092173474b8d850216080c04140a78a0a018c52440999e120264242801b14663c444cf8f2f127d026649f899f046207ac3fa8e9f04be27e2040cf07071e0bb41934057871e015a031cdbf0db901061c783168037006c3828d25099a154c282839307221bc401985af014d00fe49d8b8b16d100ee006803f06b601041ad803b11a60d6c4d0835d15be26e201ac0351e3100ee18282fd062e071c01d404193060d0c1988963008226e201fc06306b6021401f406380c60024083403f807e018c1ad839f035d018e040806301760d6c0428312810302ec031835b010a02045f580988117246451e83490dfe14ba040c06317d60202043c3291e7a04bc045408181762e6c1ad808500c60e8c1d08a3d141e232c04e8a5501023694199835f06c20d744af899d14ee111c49e82eb010e20f441987470f3a2a0c67d80430e72031c21283b7148d031e4f18a0f0bee0a7423e848b01661552043c0ed0e7a140404384670ae502061ad80bb010a020204ec6fd0d9e1b3428f8aa680c7018c1ad80bb010a25fc06388fd069202744a186fd01af2d744bc40c780c60d6c05d8085018e25fa064c66302f615c2063c06f013b014c4be40858df60272032c3351651018e031835b01760084042806501a601b6010809d0dfa031a032c35b013a1bec6808919066a0d246d2877712bd018e0428063066a0d7447f406386b602ec01f8063010a0194356848506b603fc03685bd01920dcc0a586c481930d24596406d986a01b2032c4851b4a019437d809992320d242f840858176021418f833306ba00fc1ad81f10192026206aca7701a503260f880210192034e1b986ac8193008403780c7927602f635685c519b9026604c86fb090a03fc518895f004200160b68b6703d204f436980051ab604fc27f4085810a3692045c08b0e41021605e835b060a021401d40bd9b4a0d6c05d832701321bec05e8c350ee502f61ad808080c71bfc27a86d500c6243c19a89aa817700fc6a540af8c463c7a04fc6fb1eb61b342ff8864813b1bcc367841f011b38b404686cc81331bcc3678e2d0d9a147c046c5ff0849022e1938f3d0c0a0a7c0e88265088e1092043c8cb13c6140415785410ad9020619381d116cd01ee31181c080e71624534406f8dfa3ad40ce86f3083e21b2036c99b17ee266434786a680d3155c409406394661bfc71686cd0d9e0c9c301828480bf05740b1403f807e016e3638096807f00fc690405786321bd425986b4809f1bd427e8b14807f00fc1a5834d15aa044a01fc35b064e0d2c0e88b58807732fc42a40299896004a00dc705064100365a7800080172f2c04683a6800f000434686d7073e03ba000c007001a000400d82c500020e7c005800d000e006c01486d71989006e0008a46800f0004511801b14aa00340c28006805313542c2803f14cd00360008a5b01ee000600680011cd2002a013c0e7004d0006000800b09b22e0c00640018dae00ec33f80690052264450c836701ce0004036808b004f151401340018dae00ec33f806913220d9c50c8029001a) (ReplayFast.packedGroup 6 0xd1c468406b80121a444ba40698e222bea032c2290911018e0ed823680c31924786405981863422029c5c701e501460ad89d2809f142434c86bd0a8a11f40138d6d0fee0ddc1ba819110321d5c5418c7901860c8a005c59d05fa002c0e4801300fe210c0fa819480170bfc17e84a1064e0cb423983931582108c0e58a930b2a004c0fa86d3001501362a284b080972adc46a4045817e2c0a01fc001144e001447b403d8836108c318401b898e125a00ac02f0b6d003e55b80d10b310036002800d001e005400d89310df63d6c36686cf0c36146c497401b801a003c00a801b0df604ea00dc0050df608744868a770889005600d893f002a348201dc7031c99005600d893f001a370400a401b80360e7c4c7801b073e216400685d90037003401d801b1a4100862878c428037003453b80c0801f0034007897f0f6608b4215400f844e0036006800f180a23e2007c01b001e003462386fb1c6a39dc080401b801a02ac054400f801a07ec4af400d800a003400786fb00362bec4a9401b800a003400786fb00360d0c57d897280371b3c2988c031261003e002893d1446257c1a1800f12fd00365e580050036003448f401b8696054200bc7051c05003617e8c5d15990016002800d08ad00161cf8021007a0144010803d19be005c002801b00ca337c13489b31a0e0b4a01ec021007a001401f8da50662014a01fc017004200f45a28005007e0cc444e897d0dfa18945b685330a3e21943238da90de605e41638f450d5900fe0108da4807b0084002803d1a0e078c06a8efb123d00f600b8021000a00f405e803e807b1bf40ce86cd0a3e184c01e8333134d00860108017008a0014025804d038a00d4029404d871e0ca437e804e80970084002804b006a19e2025c0050042012c0268035128501361a18052809701141c78f3d0042005c025803d071e3cf403786d31afa14cc6758424809709a40254021808a0e3c010800501a6001400b8045071e01b2022c005008a195c61a82d10d59011600b8045000a013400d8c35133501360028cf306922ca2025cd7d033a1bf4057851f0d9a00f43098c90808b005c0028045186a012a022c017000a195c3538c350d5a1bdc4cb8069008a01cc279404b9336067437e8f34808703b4366403b94ee260200bc017073e216401d891b069225843f4898080770d345944017802e053a01ac0090d4d005e00b80090d4e0012014c5290a32208a00bcbd9002e06dc0098ad51181005e587800b80220f9c46840058016001437d8029006a005c1a2834300d500d6014800b000a1bec6d28cdf066a018a00bc0290016001437d86cd0d9e3d6c021803b090a00d449088fd002e0d2429b8977128613e420f8dfb0de20e444be87dd04da16746d68ed6806b00a400580050df61b3430486cf0a023d6c02186c7007612140428391071e013402580590a7614dc21184f909f61bc4196863303a209946fd82730fba0c0c2ed85b501660184038811100f60af47ba83a508b21f4c3ea8a830eea124401a810e80f7248c07d893280e300a402188f911fe245c48782bd02510186083891080b31bec36686cf1eb61fd46df829880971bec5db804b0c1a14dc27c8f0a809b002c002808500521bec36686cf1eb6010c242839f01fe013402c853709d213e461686f10b22199c2d585f480b303fc1cf84850016010c0028029010a01341c786fb04f6024c14480fb145501361c886fb0d9a1b3c7ad84a3009606e429b842309f213ec19680f503a22e9c1328dfb04ea09c423a805880971bec03d839501f900f650684090c262572014c00b000a1bec367851f0d9a3d6c07140058086002c01d893d000a24640c38335017e0d246d2895f0036022c52a850b057a012c16083a501b61f443e987d515322a0c3ba8071007a0e3c4668028807b24f4507899d1c6e122a002c0050662369402180c5001224f44f18a0f001600ec5cd809d147a29540c982bd1c52018401e87d10faa036c54c8775184a01c44ce82e71b0d0016021893d13c6283c005803b12fe2e6c04e8a3d14aa064c15e83a50fa21f5454c88170eea01c40028a31018e26740268da50666257c072873c809b0e3c043400580161b1c021897f090a03fc0268da5066600144af404d801601a44bf8b9b147a064c021893d013a295401d82bd074a1f543ba80710fb220e43e98a830fa22a64026842501021404025856d0a7e020c43b860515b1020e49e8a0f133a38dc55540819a0a291a026c045148d010e0058d0d0df6010c1a28343009a01ae47d806396ba244a026c6fb1eb61b3c28f83430d9a1fbc706861712b1010e0058d0d00861bec366804d11fa0d2406b8942809b2e2c71a8e770575010e0058d0d0df6010c2f986b28087002c68686fb0d9e147c3668f5b0fde002c68686fb01c21bec367851f142e19b44bb809f12da250c4be819308c20ae4719401b8dfa2dca005c01b0016025c00dc01b1a3e02046d2401b8036296c0968a57119e2794509803b133e010c6d282ef1e1224fc15e804d146628540738c650f7a1efc54c874117a21f4403189f91e2238a451f40638092020c086404d94ae24fc15e899f007612140538a3f032609b46fc89f914a2133c2ed8bef07ba036c5ed80b08087267c52b89e5142600ec07f8099147e064c784893f057a09b471489f90fa21f5454c8817153a)) (q (ReplayFast.packedGroup 6 0x234444c8351113a07cc44a858301a60adc04381a510ce081c3ce80528037038c04e4015802221ac20d888d00da225400d884f012622b400a80951192230407585830175025604a800a817b232404ac61f1181024e0058439087a02944668033005a139420040158022029459c800110762234005860901a602fc4648093057a159c42480bd1af6005200dc011001610f422080a5119a137400d8499117203340678849113a027434f80a5119a137404a835311a102ee05d81a480db002c21c843d014a233464b88ad015e232420e841b00fe00cc018806d01fa01b405288cd015e107420d807f0e0e03bc07a80e480db029446680af00d9002e05288cd0186002c44a80d700db01b407940fb814a233403e8077005a00bc26e8bd3023503ce05288cd00222ce4000883b00fe01dc018802d0496092476b82e503de01ba073c011014a0004006883a818302944668077006600b400886ab09b2030206bc01101ce21ac005889501860294466809d00ee00cc01688a9115e008c07988b901f622b42f986ab09b2139442788610202234c02780d6820302946dd88cc81f7039c20d807d01e6156c45c800b112a0294466801110d6030c20e807f01f61c1c07a86530de103ee46480a5119a01fc019803111a6195478b80fa81fb195405d80fb9cd6231207bc0a5119a01dc019802d0be6133c35540f5814a38d446640f3814a2334005889501e61c1c07040f381ce106c03e8033005e1302073c00b112a0294466801101ce03c459c800110761c1454f800d10c103c605286111199039e05288cd0022213c06484e310c20014453871d01c339dc46040c9814a233401388a71d4e01b62f488c0804f00444278017814a2334000800510763a14446400b818602944668011004e2ce4000883b002e01b44468e85014a23340088b3900da2234272841d00fe01dc019802d005e1aac2ed8653097a029446685db034a106c005406d814a233403f807d00ee00cc0168005167e0f1426c8401086e125a00bc0a5119a00440138b39000220ec06188c9057a01fc03e8077006600bc45685cd00da00140248b3f019212f445c80b1002e22f2064c07700fe01f40028b3f014a233400884d7098e21ac45c80b1813a039c0528001002220ec2308193021a02c43b8877506b61e1c41a80c880db004405280271672000441d80c3119a01f403b802d005e2234049806d1d0a048400a8d7b037501b606180270126004405280271672000441d841d119a01f403b802d005e01b437d86cb0a66013429681bb16f101b6008802700da2ce2049c0a5083a106c466807f09a6138c4608583034a194c005c00b002202944668b39000220ec049806e801702740088b3900fa156c052800110760c1403f86f900160e6205ec0111672029400080bd1075009e061802701c2223407588c081df029472d88cc81b306a406c40eb814a2334017802d17921c1c20e841b00fe2bdc35a80e58ca6134c6fb40e1814a233401387070186107420d807f01c222b446085831b7e0fe43298df681c3230404e80e11172038e3bf8cfe81c3038404e80a5119a009c38380c3083a01fc01980110a0a131c435884f0b06069432980e3166a0bbc0728d771775039604e82070186232420e807f00221ef43df874117a2014c62882a9056e21245518b5881c70dfc37940e1814a23340138707013a00cc01788c1163a06943bf8b8481ab02944668707013a02a445c877f118a2c7446040278186232420d80a5119a009c06a88c50baa230206ac0a5119a035444680bb115a036e2f388c081ab0294466809d00fa00cc01788c10bce22b43bf88b901aa029e04e877f014d035e71188d0804f030c464807f083a195420d809d006600c4008802f0b72069401388ad017621843bf88b9097a0294466809d0efe22e403e8033005e035626684c08177234c05288cd00fa00cc0168011005e2f24435855d1e2e394c45c40279182027403f80c3083a195401980310b72069410388d3119218e405d8699014a23340168011078e100c202846b099e13942d1886b11722184423884510821d1c3e087a51106009a05dc033006216ec2e085b9118902be0528011015e02ec59c800111a5034e2e380988187029446680bf11a6000406188a6818f0f5473f83c081872ecc46040c1909e13940028860817f0294466870315f2230205ec0a5119a3d6c03740bb814a3a3446640af814a23342f78031005a2c9a055c0a5119a02743bf8c11111902a605280ef1199013628b8527104500ae02487c2804f0f9404e80e70a8a009c02684ad06ea0ddc3448685061e373c2cf8633118a00ac6678f490bbe2252053cf271171029661a809c813f2d745ac409d9e0e228204cc8c50b06230204bc081075a0b6c5a34095811e1ad2049c6fb1bed00860c6802081230ecc1d682d5168d023e38886fb0071022e1bc832680eb022c0d68cfd168e01d2045c3ad07660b845a340878c1633d2042c51b01d5007e17f82fd06fa2b0400f837a8107179c3594075859a0eaa032c3b3075a0e0c1cb405f83ca2ada00cc0e7018a0b9c004880b102a2a6440b87b50e8e3dfc1878cc105f6042c084805f05163a9400c808f0e9601d41ea878f00c902061d983ab03662d1a03dcbb3143901ce38d85d70c92087a038c4d30979011e3de8783008d01be453806d913a) (ReplayFast.packedGroup 6 0x1be112800c80db0bf438881f90336071c588864a80cb019400dc1a1003500a62c28cf680170de41938bab00163b6c149802880cb009c1d58381005d018e15b80628047013401b81a1004501566cc8a448017002c032404f8016025a026c00b0121011e0058074806f002c040403380163292018c00b01c500be005816a805b002c082402980162d52013c00b19dd008e0058c5e8043002c618401b80162c7a00ac00b168d004e0058a948023004c005c011002a03c400585e91085002e04c801501de0044013886b01e200cc017801b020220ec010800b104e3c5c038400b8042002c0138077002a02bc23d80f1006600b427284068043004400d8015006200b4078824b059e2d64077810110762e1c43186bd0c16008c01088268047004400a80f100362e1c4318861020220ec057802710d6027403f807d00ee22a4457802301ee39c4425804f167d0086008802710d6005407780990c72027434e8033005e118478b85bf10962e4c32e401b802a02bc07940158022029401480011672009c00a80f10036209c26c8077006600b4010871b0d56179c4214029802a03c4008801b104e00cc0148055108500a6008883b002a009c0788e8301f5008600880f1002a006c41384d90099006e0088021002a03c401b8011002a00a400d884a806f2a7c4304021813a004400a802910961a7c013886b01e200dc01088630e22023c0368860806f03c4052801116d23b7c38180011075008600a80110052212c078802710d6008459c8707010e20ea014c0f1006600bc26384bc804300541cf86c70022009c435809d060a03c4019834d00de212425088611ca201b44254015802203c4052807f00fa01dc59f8015008e209c0418b39000220ec37d870316d200a4425847d00420bfc03740218022218c013886b0a122ce400288610166122c01b8835004201bc06588488053004459c800500522182041c0f100660044017839f0e0e3b7c41d808310c2024c038c0711095024e008802710d6021e78b809881070044078870710761c4443186bd004e21ac284809d0d320e7c76f8461006622a44578023005e013c04c884b0c722e4c58d404780ee01fc03e8b3f0022009c43580f1013a22a4457802301062ce438387110e3620ec4318047099e1394425804f10c1011e005802700ee11ec0788033005a011c355408380ee01fc03e8b3f004e03c400580a5006600b40088001000a20ec430870309ca030423d80478bce2fa2014c0f1006600bc038401580220054430807700fe01f459f80f10052209c02380831852212a041c0f100222ce4416809d0d3e020c5b0809907aa021c5b48af91085021e04e8207014a004459c80011076009c43580d308c20af42508849031a142c7198c430c663a0441840838022210c1a383430125011e008801510c200a4413882d01e200b40178843013230a4425808316c2021c0238119035221241a9834f0127027c4314047813a081c08b83ad06b6011c1da4087805a00bc09080d9023d020e008802710d603c404185e116d23c5c41d8e5b01e2178403f807705fe2b5408b897081071acc078402981e2002c27286bb0052179c1e8401580ee01fc03e8b3f002220b4078809d0106212c05483f9002a209c34e82070b8e021c5b080c5013a0b9c0248011000a2ce404982a9047a1e4c3cd8a9917a20ed462a8c1a81270ecc1d5817d06b6306c3db830a810f00444168083109603c405483f9104e012400a85c7013a081c57c8b6900ee01fc03e8b3f000a2ce456a8b5905c60adc11e879b17a20ecc0be8aa91835020e0088093104e03c404180a88053009c078800b00ee00cc01686b9080217b423d402781e2004401384cd09be138c425882710c200a400dc82d0036210a014c0f10022009c271886100ee01fc03e84d7167e001459c871d1cee210a013c0f1014a00440148225010e2ce40738001004e218441d8705153d021e04a8029802203c4017802d00522f24430882d010e209c05480a71b6902a60088842810f004442180f100521c7469b4029802203c40528b39000220ec382882d0052209c026cc1f108500a60088b3901aa0f94005807708a20294000883b0152212c07887050156021c41185510aee00a40268c2e81ab00440528b39000220ec054884b01e21c1405580d481e3029446640ef815e2322012c59d0049018603081a481d734a40d240e58b660692039c0730349038e59881a481c334cc0d2407980f2069206dc59d1ec9035e71a81a481ab2cbc0d240cf976e0692066c217034903262ce84528187167411040bf8b3a194a05ec649034902ee2d681a48163167454940878b12069200bc5d70349005657b81a48017005405288cd0022002c27184d710c2213c00288a70e3a005c0708894802f004400a80a5119a138c43084cd1172021c00b88ac8127225400bc01b1181002e00880931672002c00b884e8017002c21e8441092d005e00a8011002d024e00a8093112a025607880c8812701f420d8015001610e422080a5119a1c74008802f005a2f244308577010e22b406a8f270ac1021e00a800b087210f405288cd006600b426f8400802b002c21c843d014a2334019802d002a22b406d840280db004459c80e7057a012406980b0802b002c05e88c1002221ac230801507ca03fc00580a5119a027401886290c5a))) (q (q (ReplayFast.packedGroup 6 0xef404b40159ede2ca2002c0b5000a020a007cc3f065900360008054800f0d0c1a780071651001604080ba800720ac5c44001800600045e3871b1766005c6d2804712260d541a9802c800700045e3871b15f200045e3871b0d6a000c00a89f10cae00045e3809b0e3629240158913001e0034476822500ea01dc03d8021000a3ba43ae8b88802b00040288bc6801f00045e3871b0039000e00a801b0006313449b4003801e005400d865700022f1c38d802b12260034476807b0136000c112802713e222c46b2834f1712007c002899708921edc628402b9e72010a013c001178e17b45d8401b80022ecc5e340158002354c5e3400f80022f1c38d805d04b9001609a8069001a2ec4036827c800700045e38bb3001d000601d80030d42000452f809f123a00145c4834900d1003600980030d42115c0008bc718d600342f68b80801b000c350800d0e3601aa006c00d002a36945248017867a0d0401640158036005c01b82e10029003654f800d0036038434e8c290072000c32b807b149627c449b8a2b0b8e081c063401f971201a4363839f1b4a021c367801f1c45006e00186a100d5005e1d6801b006d003e0018a4a801b000c006871b017e2f1a006c003017e2f1c013899680071c0c0068b89000600ac35a84d3007e04ac00780b105f900360098017178e00ec00b8bc714920d0c0474005868602ca001c017178e000c006800500770d1c1a5802d80d22e22006c00d005a005c5e38003074d00b6006802d1b490036381800d1522018402b8040801b1c0c548800d000623d400b8bc711ae016c00b8bc7001a037c4728703009601a2006c7031c9a000c06f8017178e1a8403780eb001a019c08a8017178e000c06f86a100de003402d8066800700ec38180030d9a3d6c042403b802e017c3818a84805b005c5e3833300d1001647a8005144900ae38186b50e06013457c801700fa017a010ca2b04a223b200bc7031766005c17080210de619a46dd4017802e1c0c1d540178e06005c00eca91126d005e010802d0e06089400e80bd002e01cc05680f901c900761c2899706fe3694177835b11da2eec3de8741040e3aa44ee801d171201e419e8a4901be3a3c4f885bb016601240158e18803b0e144cb837f1b4a0bbc1ad88ed17761efc5e887bd0e82081c7548021011222fc4ee870300d2037c74789f10b761dfc024809d00a600ac515810b03aa043400e82ab012200ec04980b70e62060404a4079860a1c0c0d188ed1c9a28ac075877f1cf627c2039c07300f20f7a007c423001d03061e988450b4d02fe350800108ad017e02f8a1c80cf267c47a8a330efe27e202fc06713910146028805e807b09a401e400784d2001a05dce55171d002e0058b8e8047008c5c7406d84d201b200fc269003d02d65e78b8e816737ec5c740ab8c362e3a054c273171d029613482e2814318bc5c74099854a02fa043c9c9010e26ba020c0411e1a02ac15181cd0185020e0418424811f02845c740879492291438a80a480f701ec510403380662e3a035ca4b00022722034c0e9171d019e00288ec80970acc46e848501d639342e3820711d20f540338793046e0d240e9804a801b003446b40678d3a37aa02fc71b1695013603a86b480530cec4d7402586f2022c18b802500be00a2012c08b004a013202fcb51059e0de45d5816f14ea0ea40b48132809f150c71e400f8c8e021c6d44007801e2a5c0278afb00d2017c4b480071742013c033808e80bf019c02f804f0e2a01ac047ce0915a501ae38a805516ea36d2034cc5d009d019e02f804f078a019c298849f01a201ac353405f9a1a013c0348bc6809f270c0278a210e2a1b62027c04f143a270c6da871116ea288a007c00f0131013e367851f0a6627f47948a1c801f2f1c0348bc7009e02a402f800f011e25f42e486ac801f14c4007897e80bf02cc02f8a471a0e24da02fc05f12f102ce52280a98a623b1a027cbc700d200445e38afb0e2a0154054800910f500be01b802f009d021e3798179010d02be00c8ce4815722d461240a98b0e291a053c1a91651012e02588e6805f0b2401740a58d9e1b3453a80ec80bf017c00840a1800e2dca04dc71b01d501360668f2280170134167800b191e005404d80a104f2090c12680c90175027e525861d195e1b4a04cc0991439020e04186ce812701ec7588a228057081c024802b00a607540ee82ab056a024a04ec20705de00ac58b830a8133161c427403980fa1ad200cc0390031025e01c8a7c812b00e43a2409380722f0a032c4610c7213841358662804f0194013409180ee1ad2015c5c70055023e298800e800f1c5400340878ac6156a041c5171b2d02062938d9680ff14ac6cb407d89c6365a03bc4cd1b2d01d626b8d9680e31c5c6cb40078dfa1c4c003405189be365a01fc70301d500e60098a04800f001c5e3800114ba00e41a3834306620d1419f8eec8073001c5e38001001200e401f8345123a2bec429400780e2001c4e8805100ea14c428d8903016a0d3c4a4886f08e501d600386a100e21792003c007150e001c35082f502b621646238343068a02d45ef851b02ea11ca003c34300e20a9c00380050d422d3c513853106862f7c4b1400780e2002401c86a111ea23dc003834511aa14c40a14071868e01c4363812280e31b1c42c402d8e1200b41d581b30041) (ReplayFast.packedGroup 4 0x2e4248805903b2005a00dc021004d002e00286cd006225e405580a1084a00543678029001602a443a400f800a00c44bc802f135e0ce4002802f135e00c40078978802300c401a8978800b001400d803112f20024354400f86760052002ca470002291449b86cd073e00c44bc800f185223b40028003000e00f4668834f056e00b406285010066109416e86030f2a022c545899713e2033c06d820700c50016523800f185223b4366803112f202d405084251c5e1b3c0028015143a068c28084fb09f20cec6d28bab132e06240008a45126e00c44bc80090ede27c406784cf01b6081c0158b71096e18e4060400f948e0004366839f006225e445f8a2b0046000c003803d069e00b4242850100661094301808b001e265c00888ed034602ba008c001014e00dc1d68297014a028c08c803919aa0042011c6cd006225e405a80a1084a38bc3678005002a287427d833b1856369440a8bab0e8e265c022802311d900c617e81cb1085005636686cf1c5a02ac00a401f803e25e200dc01b0061006623e80190cf5007600e86ce805b322c5e3402b805a0264015403b80fe2ca201cc147165100ce2998b28805b1bc422b402b8dea115a013c6f308ad00861bf8456800b01c4002401f866236941a28b29068600ca00ec51f1651006e2e28936802f)) (q (ReplayFast.packedGroup 2 0x265a001c6cd002a000c32b801d01d9000e0188979067226bc366803d011a006a000c6cd148e0004005803d001e23b400280d7001a0e7c018897913ba22fc001834f000e00b401280330a0200ec4cb84250bee17fc00c8a2b01ba2e1c4f8801b0c7200242dd806480130314004885b10ba2b9454182dd009e) (q (ReplayFast.packedGroup 1 0x29241a88001149200c44bc81130e51000600089c90062007a000c0010e220044523400180062d3c000400380620004002897900060cec4d78025186a) (ReplayFast.packedGroup 0 0x260004524803112f20d4c01889790002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h28 h30 h44 h50 h58 h64 h66 h73 h92 h113 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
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
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z4118,Z921,Z921⟩,Z1866,(R u113 (R u101 Z2732 101) 113)⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1127 u94 94),(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨⟨Z547,Z3964,Z547,Z547⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2329,Z3294⟩,⟨⟨Z765,Z4032,Z765,Z765⟩,Z1584,Z2487,Z3458⟩⟩,⟨⟨⟨Z61,Z3724,Z61,Z61⟩,⟨Z966,Z4136,Z966,Z966⟩,(R u101 Z1896 101),Z2792⟩,⟨⟨(R u71 Z365 71),Z3906,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z3052⟩,⟨⟨(R Z597 u92 92),Z3981,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u30 Z1450 30),Z2366,Z3311⟩,⟨⟨Z790,Z4049,Z790,Z790⟩,(R u30 Z1608 30),(R Z2615 u49 49),Z3524⟩⟩,⟨⟨⟨Z157,Z3787,Z157,Z157⟩,⟨Z1000,Z4152,Z1000,Z1000⟩,(R u101 Z1939 101),Z2821⟩,⟨⟨Z454,(R Z3928 u50 50),Z454,Z454⟩,Z1205,(R (R Z2222 u105 105) u123 123),(R u57 Z3117 57)⟩,⟨⟨Z680,Z3998,Z680,Z680⟩,(R u30 Z1509 30),Z2383,Z3335⟩,⟨⟨(R u1 Z814 1),Z4069,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1730,Z2654,Z3579⟩⟩,⟨⟨⟨Z266,Z3829,Z266,Z266⟩,Z1060,Z2028,(R Z2883 u64 64)⟩,⟨⟨Z497,Z3945,Z497,Z497⟩,Z1228,Z2267,Z3231⟩,⟨⟨(R u7 Z716 7),Z4015,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1556,Z2434,Z3395⟩,⟨⟨(R Z887 u50 50),Z4095,(R Z887 u50 50),(R Z887 u50 50)⟩,(R Z1814 u97 97),Z2684,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z4122,Z932,Z932⟩,Z1870,Z2753⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,(R u7 Z1145 7),(R (R Z2138 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3969,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1362 u28 28),Z2341,Z3299⟩,⟨⟨Z771,Z4036,Z771,Z771⟩,Z1589,(R u121 (R u113 Z2525 113) 121),Z3486⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z4140,Z973,Z973⟩,(R u37 Z1906 37),Z2796⟩,⟨⟨(R u71 Z369 71),Z3913,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,Z2189,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188)⟩,⟨⟨(R Z621 u5 5),Z3985,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2370,Z3317⟩,⟨⟨Z796,Z4056,Z796,Z796⟩,(R (R Z1653 u92 92) u94 94),(R Z2620 u49 49),Z3550⟩⟩,⟨⟨⟨Z161,Z3795,Z161,Z161⟩,⟨(R Z1020 u92 92),(R Z4156 u50 50),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u37 (R u7 Z1962 7) 37),Z2837⟩,⟨⟨Z459,Z3932,Z459,Z459⟩,Z1213,Z2253,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z687,Z4002,Z687,Z687⟩,(R u30 Z1514 30),Z2392,Z3341⟩,⟨⟨(R u65 Z843 65),(R Z4073 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1752,Z2664,Z3601⟩⟩,⟨⟨⟨Z293,Z3833,Z293,Z293⟩,Z1076,Z2034,Z2892⟩,⟨⟨Z509,Z3952,Z509,Z509⟩,(R u57 Z1242 57),Z2271,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z733 71),Z4019,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1562,Z2444,Z3427⟩,⟨⟨Z895,Z4104,Z895,Z895⟩,Z1822,Z2688,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z4127,Z945,Z945⟩,(R u37 Z1876 37),Z2780⟩,⟨⟨(R u7 Z340 7),Z3898,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1151,(R (R Z2143 u44 44) u58 58),(R u57 Z3002 57)⟩,⟨⟨Z574,Z3973,Z574,Z574⟩,(R Z1366 u28 28),Z2353,Z3303⟩,⟨⟨Z776,Z4041,Z776,Z776⟩,Z1594,(R u113 Z2568 113),Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z4144,Z982,Z982⟩,(R u37 Z1913 37),Z2802⟩,⟨⟨(R u1 Z398 1),Z3920,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1191,(R Z2195 u44 44),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z635,Z3990,Z635,Z635⟩,(R u30 Z1501 30),Z2374,Z3321⟩,⟨⟨Z800,Z4060,Z800,Z800⟩,(R Z1657 u92 92),Z2627,Z3568⟩⟩,⟨⟨⟨Z186,Z3820,Z186,Z186⟩,⟨Z1041,Z4160,Z1041,Z1041⟩,(R u101 (R u71 Z1988 71) 101),Z2853⟩,⟨⟨Z485,Z3936,Z485,Z485⟩,Z1220,Z2258,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R Z699 u94 94),Z4007,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1518 30),Z2411,Z3359⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4077,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R (R Z1763 u66 66) u97 97),(R Z2671 u50 50),Z3614⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3861,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1106,Z2055,Z2903⟩,⟨⟨Z519,Z3956,Z519,Z519⟩,(R u57 Z1250 57),(R u37 Z2285 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z745 71),Z4024,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1568,(R (R Z2460 u44 44) u64 64),Z3436⟩,⟨⟨Z903,(R Z4108 u50 50),Z903,Z903⟩,(R Z1839 u44 44),Z2692,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,Z4132,Z954,Z954⟩,(R u101 Z1889 101),Z2786⟩,⟨⟨Z360,Z3902,Z360,Z360⟩,(R u71 Z1165 71),(R Z2165 u105 105),(R u57 Z3012 57)⟩,⟨⟨(R Z593 u92 92),Z3977,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2359,Z3307⟩,⟨⟨Z782,Z4045,Z782,Z782⟩,Z1600,Z2586,Z3512⟩⟩,⟨⟨⟨Z153,Z3762,Z153,Z153⟩,⟨Z993,Z4148,Z993,Z993⟩,(R u101 Z1934 101),Z2811⟩,⟨⟨Z450,Z3924,Z450,Z450⟩,Z1197,(R Z2218 u105 105),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z670,Z3994,Z670,Z670⟩,(R u30 Z1505 30),Z2378,Z3328⟩,⟨⟨Z807,Z4064,Z807,Z807⟩,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3574⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3825,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1051,Z4164,Z1051,Z1051⟩,Z2011,Z2869⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3941,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1224,Z2263,Z3225⟩,⟨⟨(R Z704 u94 94),(R Z4011 u50 50),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1526 30),Z2427,Z3385⟩,⟨⟨Z869,Z4087,Z869,Z869⟩,Z1788,Z2679,Z3618⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3876,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1123 u94 94),Z2060,Z2909⟩,⟨⟨(R Z540 u73 73),Z3960,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u30 Z1305 30),(R u101 Z2304 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z751 71),(R Z4028 u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1580,Z2483,Z3445⟩,⟨⟨(R Z913 u66 66),Z4112,(R Z913 u66 66),(R Z913 u66 66)⟩,(R Z1844 u44 44),(R u37 Z2710 37),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z4119,Z922,Z922⟩,Z1867,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1128 u94 94),(R u57 Z2076 57),(R u57 Z2922 57)⟩,⟨⟨Z548,Z3965,Z548,Z548⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2330,Z3295⟩,⟨⟨Z768,Z4033,Z768,Z768⟩,Z1585,(R u121 (R u113 Z2516 113) 121),Z3460⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨Z969,Z4137,Z969,Z969⟩,(R u101 Z1901 101),Z2793⟩,⟨⟨(R u71 Z366 71),Z3908,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),Z2170,(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z598 u92 92),Z3982,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1473,Z2367,Z3313⟩,⟨⟨Z791,Z4050,Z791,Z791⟩,(R u30 Z1609 30),(R Z2616 u49 49),Z3528⟩⟩,⟨⟨⟨Z158,Z3789,Z158,Z158⟩,⟨(R Z1017 u92 92),(R Z4153 u50 50),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u101 Z1940 101),Z2824⟩,⟨⟨Z455,Z3929,Z455,Z455⟩,Z1209,Z2250,(R u57 Z3118 57)⟩,⟨⟨Z682,Z3999,Z682,Z682⟩,(R u30 Z1511 30),Z2385,Z3337⟩,⟨⟨(R u1 Z817 1),Z4070,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1735 u50 50),Z2655,Z3589⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3830,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1067,Z2029,(R Z2884 u64 64)⟩,⟨⟨Z499,Z3946,Z499,Z499⟩,Z1231,Z2268,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z722 7),Z4016,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1557,Z2435,Z3397⟩,⟨⟨Z891,Z4097,Z891,Z891⟩,(R Z1817 u97 97),Z2685,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z4124,Z935,Z935⟩,(R u37 Z1873 37),Z2768⟩,⟨⟨(R u7 Z335 7),Z3895,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1146 7),(R (R Z2140 u44 44) u58 58),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3970,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R Z1363 u28 28),Z2342,Z3300⟩,⟨⟨Z773,Z4038,Z773,Z773⟩,Z1590,(R u121 (R u113 Z2529 113) 121),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R Z4141 u50 50),Z976,Z976⟩,(R u37 Z1907 37),Z2797⟩,⟨⟨(R u71 Z370 71),Z3915,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1183,(R Z2191 u44 44),(R (R (R (R Z3077 u28 28) u44 44) u64 64) u188 188)⟩,⟨⟨(R Z624 u5 5),Z3987,(R Z624 u5 5),(R Z624 u5 5)⟩,(R (R Z1497 u94 94) u125 125),Z2371,Z3318⟩,⟨⟨Z797,Z4057,Z797,Z797⟩,(R (R Z1654 u92 92) u94 94),(R u113 Z2621 113),Z3563⟩⟩,⟨⟨⟨Z164,Z3803,Z164,Z164⟩,⟨(R Z1021 u92 92),(R Z4157 u50 50),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u37 (R u7 Z1971 7) 37),Z2841⟩,⟨⟨Z478,Z3933,Z478,Z478⟩,Z1215,Z2254,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z689,Z4003,Z689,Z689⟩,(R u30 Z1515 30),Z2404,Z3351⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4074,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1755,Z2665,Z3602⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3835,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u30 Z1091 30),Z2048,Z2894⟩,⟨⟨Z512,Z3953,Z512,Z512⟩,(R u57 Z1244 57),Z2273,(R Z3236 u64 64)⟩,⟨⟨(R u71 Z736 71),Z4020,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1563,(R (R Z2456 u44 44) u64 64),Z3432⟩,⟨⟨Z897,Z4105,Z897,Z897⟩,Z1824,Z2689,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3713,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z947,Z4128,Z947,Z947⟩,(R u37 Z1882 37),Z2781⟩,⟨⟨(R u7 Z341 7),Z3899,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1158 71),Z2154,(R u57 Z3003 57)⟩,⟨⟨Z576,(R Z3974 u50 50),Z576,Z576⟩,Z1384,Z2354,Z3304⟩,⟨⟨Z777,Z4042,Z777,Z777⟩,Z1595,(R u113 Z2570 113),Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z4145,Z986,Z986⟩,Z1931,Z2806⟩,⟨⟨Z440,Z3921,Z440,Z440⟩,Z1193,Z2203,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3991,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u30 Z1502 30),Z2375,Z3322⟩,⟨⟨Z801,Z4061,Z801,Z801⟩,(R (R Z1658 u92 92) u94 94),Z2630,Z3569⟩⟩,⟨⟨⟨Z187,Z3821,Z187,Z187⟩,⟨(R Z1046 u5 5),Z4161,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 (R u71 Z1997 71) 101),Z2855⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3938,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1221,Z2259,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R Z701 u94 94),Z4008,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1519 30),Z2414,Z3372⟩,⟨⟨Z864,Z4078,Z864,Z864⟩,Z1765,Z2674,Z3615⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1109,Z2056,Z2905⟩,⟨⟨Z525,Z3957,Z525,Z525⟩,(R u57 Z1251 57),(R u37 Z2291 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z746 71),Z4025,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1569,(R (R Z2461 u44 44) u64 64),Z3437⟩,⟨⟨Z905,Z4109,Z905,Z905⟩,(R Z1840 u44 44),Z2693,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z4133,Z958,Z958⟩,(R u101 Z1891 101),Z2788⟩,⟨⟨(R u71 Z362 71),Z3903,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),(R (R Z2166 u105 105) u122 122),(R u57 Z3013 57)⟩,⟨⟨Z594,Z3978,Z594,Z594⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2361,Z3308⟩,⟨⟨Z785,Z4046,Z785,Z785⟩,Z1603,(R Z2593 u122 122),Z3514⟩⟩,⟨⟨⟨Z154,Z3763,Z154,Z154⟩,⟨(R Z994 u28 28),Z4149,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u101 Z1936 101),Z2813⟩,⟨⟨Z451,Z3925,Z451,Z451⟩,Z1199,(R (R Z2219 u105 105) u123 123),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u30 Z671 30),Z3995,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1506 30),Z2380,Z3331⟩,⟨⟨Z808,Z4065,Z808,Z808⟩,Z1712,Z2647,Z3575⟩⟩,⟨⟨⟨Z258,Z3826,Z258,Z258⟩,⟨Z1054,Z4165,Z1054,Z1054⟩,Z2022,Z2875⟩,⟨⟨Z493,Z3942,Z493,Z493⟩,Z1225,Z2264,Z3228⟩,⟨⟨(R u7 Z710 7),Z4012,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1553,Z2430,Z3386⟩,⟨⟨Z875,Z4089,Z875,Z875⟩,Z1791,Z2681,Z3619⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1124 u94 94),Z2061,Z2910⟩,⟨⟨(R Z541 u73 73),Z3961,(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2311 101),Z3291⟩,⟨⟨Z754,Z4029,Z754,Z754⟩,Z1581,Z2484,Z3446⟩,⟨⟨(R Z914 u66 66),Z4113,(R Z914 u66 66),(R Z914 u66 66)⟩,Z1854,(R u37 Z2716 37),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R Z4120 u50 50),Z924,Z924⟩,Z1868,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),Z2117,(R u57 Z2924 57)⟩,⟨⟨Z551,Z3966,Z551,Z551⟩,Z1341,Z2336,Z3296⟩,⟨⟨Z769,Z4034,Z769,Z769⟩,Z1586,(R u121 (R u113 Z2519 113) 121),Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3746,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,Z4138,Z970,Z970⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2794⟩,⟨⟨(R u71 Z367 71),Z3909,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),Z2187,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z599,Z3983,Z599,Z599⟩,(R (R Z1494 u89 89) u94 94),Z2368,Z3314⟩,⟨⟨Z794,Z4053,Z794,Z794⟩,(R (R Z1631 u28 28) u64 64),(R Z2618 u49 49),Z3540⟩⟩,⟨⟨⟨Z159,Z3791,Z159,Z159⟩,⟨(R Z1018 u92 92),(R Z4154 u50 50),(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u101 Z1941 101),Z2829⟩,⟨⟨Z456,Z3930,Z456,Z456⟩,Z1210,Z2251,(R u57 Z3123 57)⟩,⟨⟨Z683,Z4000,Z683,Z683⟩,(R u30 Z1512 30),Z2388,Z3338⟩,⟨⟨(R Z833 u49 49),Z4071,(R Z833 u49 49),(R Z833 u49 49)⟩,Z1749,Z2656,Z3591⟩⟩,⟨⟨⟨Z287,Z3831,Z287,Z287⟩,(R Z1072 u69 69),Z2030,(R Z2885 u64 64)⟩,⟨⟨Z500,Z3948,Z500,Z500⟩,Z1232,Z2269,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z723 7),Z4017,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1559,Z2437,Z3424⟩,⟨⟨Z892,Z4099,Z892,Z892⟩,Z1818,Z2686,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z4125,Z940,Z940⟩,(R u37 Z1874 37),Z2769⟩,⟨⟨(R u7 Z338 7),Z3896,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1148 7),(R (R Z2141 u44 44) u58 58),(R u57 Z3000 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3971,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1364 u28 28),Z2344,Z3301⟩,⟨⟨Z774,Z4039,Z774,Z774⟩,Z1591,(R u121 (R u113 Z2532 113) 121),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z4142,Z977,Z977⟩,(R u37 Z1909 37),Z2798⟩,⟨⟨Z386,Z3916,Z386,Z386⟩,Z1187,(R Z2193 u44 44),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z625 u5 5),Z3988,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2372,Z3319⟩,⟨⟨Z798,Z4058,Z798,Z798⟩,(R (R Z1655 u92 92) u94 94),(R u113 Z2624 113),Z3564⟩⟩,⟨⟨⟨Z184,Z3810,Z184,Z184⟩,⟨(R Z1022 u92 92),Z4158,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u37 (R u7 Z1973 7) 37),Z2843⟩,⟨⟨Z479,Z3934,Z479,Z479⟩,Z1217,Z2255,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z691,Z4005,Z691,Z691⟩,(R u30 Z1516 30),Z2406,Z3352⟩,⟨⟨(R u65 Z849 65),Z4075,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1760 u66 66) u97 97),Z2666,Z3604⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3837,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1095,Z2052,Z2896⟩,⟨⟨Z514,(R Z3954 u50 50),Z514,Z514⟩,(R u57 Z1245 57),Z2276,Z3246⟩,⟨⟨(R u71 Z739 71),Z4022,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1564,(R (R Z2458 u44 44) u64 64),Z3433⟩,⟨⟨Z899,Z4106,Z899,Z899⟩,Z1825,Z2690,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z948,Z4129,Z948,Z948⟩,(R u37 Z1885 37),Z2783⟩,⟨⟨(R u7 Z343 7),Z3900,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1161 71),Z2156,(R u57 Z3010 57)⟩,⟨⟨Z581,Z3975,Z581,Z581⟩,(R (R Z1388 u89 89) u92 92),Z2356,Z3305⟩,⟨⟨Z778,Z4043,Z778,Z778⟩,Z1597,(R u113 Z2574 113),Z3509⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R Z991 u28 28),Z4146,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 Z1932 101),Z2808⟩,⟨⟨Z443,Z3922,Z443,Z443⟩,Z1194,Z2205,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z652,Z3992,Z652,Z652⟩,(R u30 Z1503 30),Z2376,Z3324⟩,⟨⟨Z803,Z4062,Z803,Z803⟩,(R u37 (R u1 Z1666 1) 37),(R u113 Z2632 113),Z3570⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3823,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1047 u5 5),Z4162,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u101 (R u71 Z1999 71) 101),Z2856⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3939,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1222,Z2260,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z702 u94 94),Z4009,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1520 30),Z2418,Z3382⟩,⟨⟨Z865,Z4079,Z865,Z865⟩,Z1773,Z2675,Z3616⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3868,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1112,Z2058,Z2907⟩,⟨⟨Z529,Z3958,Z529,Z529⟩,Z1288,(R u37 Z2294 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z748 71),Z4026,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1571,Z2468,Z3439⟩,⟨⟨Z908,Z4110,Z908,Z908⟩,(R Z1842 u44 44),Z2696,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z4134 u50 50),Z961,Z961⟩,(R u101 Z1892 101),Z2790⟩,⟨⟨(R u71 Z363 71),Z3904,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1169 71),(R (R Z2167 u105 105) u122 122),(R u57 Z3014 57)⟩,⟨⟨(R Z595 u92 92),Z3979,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1393 u89 89) u123 123),Z2362,Z3309⟩,⟨⟨Z787,Z4047,Z787,Z787⟩,Z1604,Z2594,Z3515⟩⟩,⟨⟨⟨Z155,Z3764,Z155,Z155⟩,⟨(R Z995 u28 28),Z4150,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u101 Z1937 101),Z2815⟩,⟨⟨Z452,Z3926,Z452,Z452⟩,Z1200,(R (R Z2220 u105 105) u123 123),(R u57 Z3106 57)⟩,⟨⟨Z674,Z3996,Z674,Z674⟩,(R u30 Z1507 30),Z2381,Z3332⟩,⟨⟨Z810,Z4067,Z810,Z810⟩,Z1723,Z2652,Z3577⟩⟩,⟨⟨⟨Z259,Z3827,Z259,Z259⟩,⟨Z1056,Z4166,Z1056,Z1056⟩,Z2023,(R Z2880 u64 64)⟩,⟨⟨Z494,Z3943,Z494,Z494⟩,Z1226,Z2265,Z3229⟩,⟨⟨(R u7 Z713 7),Z4013,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1554,Z2432,Z3388⟩,⟨⟨Z876,(R Z4091 u50 50),Z876,Z876⟩,Z1799,Z2682,Z3620⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1125,(R u57 Z2067 57),Z2911⟩,⟨⟨(R Z545 u73 73),Z3962,(R Z545 u73 73),(R Z545 u73 73)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R u101 Z2317 101),Z3292⟩,⟨⟨Z758,Z4030,Z758,Z758⟩,Z1582,Z2485,Z3452⟩,⟨⟨Z917,Z4115,Z917,Z917⟩,Z1855,(R Z2722 u49 49),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,(R Z4121 u50 50),Z926,Z926⟩,Z1869,(R u113 (R u101 Z2745 101) 113)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3885,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),Z2135,(R u57 Z2925 57)⟩,⟨⟨Z557,Z3968,Z557,Z557⟩,Z1358,Z2340,Z3297⟩,⟨⟨Z770,Z4035,Z770,Z770⟩,Z1588,(R u121 (R u113 Z2523 113) 121),Z3479⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,Z4139,Z971,Z971⟩,Z1905,Z2795⟩,⟨⟨(R u71 Z368 71),Z3910,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1177,Z2188,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z620 u5 5),Z3984,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2369,Z3315⟩,⟨⟨Z795,Z4055,Z795,Z795⟩,Z1642,Z2619,Z3545⟩⟩,⟨⟨⟨Z160,Z3792,Z160,Z160⟩,⟨Z1019,(R Z4155 u50 50),Z1019,Z1019⟩,Z1957,Z2834⟩,⟨⟨Z458,Z3931,Z458,Z458⟩,Z1212,Z2252,Z3158⟩,⟨⟨Z685,Z4001,Z685,Z685⟩,(R u30 Z1513 30),Z2389,Z3339⟩,⟨⟨(R u65 Z840 65),Z4072,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1750,Z2657,Z3599⟩⟩,⟨⟨⟨Z288,Z3832,Z288,Z288⟩,(R Z1075 u69 69),Z2031,Z2886⟩,⟨⟨Z503,Z3951,Z503,Z503⟩,(R u57 Z1239 57),Z2270,(R Z3234 u64 64)⟩,⟨⟨Z728,Z4018,Z728,Z728⟩,Z1560,Z2439,Z3425⟩,⟨⟨Z894,Z4103,Z894,Z894⟩,Z1819,Z2687,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3710,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z944,Z4126,Z944,Z944⟩,(R u37 Z1875 37),(R Z2778 u50 50)⟩,⟨⟨(R u7 Z339 7),Z3897,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),(R Z2142 u58 58),(R u57 Z3001 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3972,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1365 u28 28),Z2345,Z3302⟩,⟨⟨Z775,Z4040,Z775,Z775⟩,Z1592,(R u113 (R Z2537 u97 97) 113),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,Z4143,Z980,Z980⟩,(R u37 Z1910 37),Z2799⟩,⟨⟨(R u1 Z392 1),Z3919,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1189,(R Z2194 u44 44),Z3095⟩,⟨⟨Z628,Z3989,Z628,Z628⟩,(R (R Z1499 u89 89) u125 125),Z2373,Z3320⟩,⟨⟨Z799,(R Z4059 u50 50),Z799,Z799⟩,(R Z1656 u94 94),Z2626,Z3566⟩⟩,⟨⟨⟨Z185,Z3818,Z185,Z185⟩,⟨Z1023,Z4159,Z1023,Z1023⟩,(R u37 (R u7 Z1974 7) 37),Z2850⟩,⟨⟨Z482,Z3935,Z482,Z482⟩,Z1219,Z2257,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z696,Z4006,Z696,Z696⟩,(R u30 Z1517 30),Z2409,Z3353⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4076,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R (R Z1761 u66 66) u97 97),Z2667,Z3613⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1099,Z2054,Z2900⟩,⟨⟨Z515,Z3955,Z515,Z515⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3247⟩,⟨⟨(R u71 Z742 71),Z4023,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1566,(R Z2459 u64 64),Z3434⟩,⟨⟨Z901,Z4107,Z901,Z901⟩,Z1831,Z2691,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,Z4131,Z952,Z952⟩,(R u37 (R Z1888 u5 5) 37),Z2784⟩,⟨⟨(R u7 Z344 7),Z3901,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),(R (R Z2164 u105 105) u122 122),(R u57 Z3011 57)⟩,⟨⟨Z585,Z3976,Z585,Z585⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2358,Z3306⟩,⟨⟨Z779,(R Z4044 u50 50),Z779,Z779⟩,Z1598,Z2579,Z3510⟩⟩,⟨⟨⟨Z152,Z3761,Z152,Z152⟩,⟨(R Z992 u28 28),(R Z4147 u50 50),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 Z1933 101),Z2810⟩,⟨⟨Z444,Z3923,Z444,Z444⟩,Z1195,(R (R Z2217 u105 105) u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u30 Z664 30),(R Z3993 u50 50),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1504 30),Z2377,Z3327⟩,⟨⟨Z804,Z4063,Z804,Z804⟩,(R u37 (R u1 Z1672 1) 37),(R u113 Z2633 113),Z3572⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3824,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1050,Z4163,Z1050,Z1050⟩,(R u101 (R u71 Z2000 71) 101),Z2859⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3940,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1223,Z2261,Z3211⟩,⟨⟨(R Z703 u94 94),Z4010,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1525 30),Z2420,Z3384⟩,⟨⟨Z866,Z4085,Z866,Z866⟩,Z1787,Z2678,Z3617⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3875,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1121,Z2059,Z2908⟩,⟨⟨Z538,Z3959,Z538,Z538⟩,(R u30 Z1293 30),Z2299,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z749 71),Z4027,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1572,Z2482,Z3443⟩,⟨⟨(R Z911 u66 66),Z4111,(R Z911 u66 66),(R Z911 u66 66)⟩,(R Z1843 u44 44),Z2700,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z964,Z4135,Z964,Z964⟩,(R u101 Z1895 101),Z2791⟩,⟨⟨(R u71 Z364 71),Z3905,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1171 71),(R (R Z2168 u105 105) u122 122),(R u57 Z3015 57)⟩,⟨⟨(R Z596 u92 92),Z3980,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1447,Z2365,Z3310⟩,⟨⟨Z788,Z4048,Z788,Z788⟩,Z1606,Z2613,Z3519⟩⟩,⟨⟨⟨Z156,Z3784,Z156,Z156⟩,⟨(R Z996 u28 28),Z4151,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u101 Z1938 101),Z2817⟩,⟨⟨Z453,(R Z3927 u50 50),Z453,Z453⟩,Z1202,(R Z2221 u123 123),(R u57 Z3116 57)⟩,⟨⟨Z679,Z3997,Z679,Z679⟩,(R u30 Z1508 30),Z2382,Z3333⟩,⟨⟨Z811,Z4068,Z811,Z811⟩,Z1727,Z2653,Z3578⟩⟩,⟨⟨⟨Z263,Z3828,Z263,Z263⟩,⟨Z1058,Z4167,Z1058,Z1058⟩,Z2025,(R Z2881 u64 64)⟩,⟨⟨Z496,Z3944,Z496,Z496⟩,Z1227,Z2266,Z3230⟩,⟨⟨(R u7 Z714 7),Z4014,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1555,Z2433,Z3390⟩,⟨⟨Z878,Z4093,Z878,Z878⟩,(R Z1813 u97 97),Z2683,Z3632⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1126 u94 94),(R u57 Z2070 57),(R u57 Z2919 57)⟩,⟨⟨Z546,Z3963,Z546,Z546⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R Z2325 u105 105) u125 125),Z3293⟩,⟨⟨Z764,Z4031,Z764,Z764⟩,Z1583,Z2486,Z3454⟩,⟨⟨Z919,Z4117,Z919,Z919⟩,Z1865,(R u101 Z2729 101),Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
