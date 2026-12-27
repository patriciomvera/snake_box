import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125355600674856) (lf 286739) (lf 286739)) (lf 90673421238059478307602444) (lf 5839151123) (lf 1720444884832075870)) (node (node (lf 82814444134824463330082835) (lf 13422755912) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12617810068) (lf 139103053717709) (lf 3162407)) (node (lf 10478164998019837231116) (lf 106115691405471) (lf 131957033566408) (lf 3211601)) (node (lf 1417381) (lf 114912455598217) (lf 110621361578709332567638062) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 131952938975276) (lf 40133852274697) (lf 40133852274697)) (lf 91277957943850287122169894) (lf 990910679573102740) (lf 3227907)) (node (node (lf 10256777031044682629126) (lf 1695864) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638710399027) (lf 123710025195679) (lf 3391789)) (node (lf 12819095707) (lf 11806208975238779568160) (lf 130857723322538) (lf 3359067)) (node (lf 26940786663433) (lf 1925339) (lf 132507057660081) (lf 3359103))) (node (node (node (lf 5167521805) (lf 138550948364346) (lf 5167521805) (lf 5167521805)) (lf 35737416605737) (lf 6376104027) (lf 3178765)) (node (node (lf 88520954929289) (lf 16107044950) (lf 88520954929289) (lf 88520954929289)) (lf 4362575931) (lf 9445746397715736690848) (lf 3375425)) (node (lf 6509830161) (lf 1153027620096835744) (lf 59930162339885) (lf 3375461)) (node (lf 128104984289445) (lf 15906611405) (lf 3080313) (lf 835591))) (node (node (node (lf 2214731785) (lf 1695811) (lf 2214731785) (lf 2214731785)) (lf 132503030849705) (lf 53332555767885) (lf 3277079)) (node (node (lf 120409073901723) (lf 983142) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472877) (lf 13134568224772871192612) (lf 3342663)) (node (lf 6644080675) (lf 15369674949) (lf 139104127590605) (lf 3162479)) (node (lf 128655344124075) (lf 53331750363153) (lf 68726792364093) (lf 125354526933016)))) (node (node (node (node (lf 1351817) (lf 138549740404776) (lf 1351817) (lf 1351817)) (lf 6936768500368374268044) (lf 1531274456545771588) (lf 14093884496544365527102)) (node (node (lf 5704425491) (lf 14228774996) (lf 5704425491) (lf 5704425491)) (lf 12617810068) (lf 53332690034775) (lf 3309863)) (node (lf 4228128799) (lf 12819325087) (lf 1925227) (lf 3375445)) (node (lf 25841275035683) (lf 7969930299079227113608) (lf 1974385) (lf 3473785))) (node (node (node (lf 9740205143287027277830) (lf 105565599039546) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 16040468655) (lf 1540282755446358038) (lf 3326211)) (node (node (lf 31337759301653) (lf 1695870) (lf 31337759301653) (lf 31337759301653)) (lf 67624193450011) (lf 1585320401457348688) (lf 3178801)) (node (lf 8191210140627843104918) (lf 106115691421873) (lf 62129722712109) (lf 3277151)) (node (lf 89462576903014139050622984) (lf 7315529805) (lf 9445818464107210014896) (lf 3539327))) (node (node (node (lf 253969) (lf 12885549120) (lf 253969) (lf 253969)) (lf 62126769446957) (lf 6107586587) (lf 3244303)) (node (node (lf 972865490711134356) (lf 125359358771296) (lf 972865490711134356) (lf 972865490711134356)) (lf 8389107771) (lf 6778806307) (lf 3506497)) (node (lf 53330676293657) (lf 811075) (lf 132507057873125) (lf 3506533)) (node (lf 1044928033423917192) (lf 778319) (lf 25233924152) (lf 1032199))) (node (node (node (lf 5436088337) (lf 15301640259) (lf 5436088337) (lf 5436088337)) (lf 106114751766673) (lf 6510321741) (lf 3424537)) (node (node (lf 6241394715) (lf 138554572243056) (lf 6241394715) (lf 6241394715)) (lf 35738356244527) (lf 127558718357668) (lf 3457353)) (node (lf 87650737709102135901454371) (lf 98531217785703672605851654) (lf 9298226494919463764140) (lf 3309935)) (node (lf 59926403964965) (lf 101553901283135817486237712) (lf 14020088513050138345532) (lf 138548666662936)))) (node (node (node (node (lf 1613973) (lf 11543273516) (lf 1613973) (lf 1613973)) (lf 3288719399) (lf 1531274456545656852) (lf 141303419248833)) (node (node (lf 14295441557) (lf 15034081376) (lf 14295441557) (lf 14295441557)) (lf 35737953443865) (lf 53332690001951) (lf 3424553)) (node (lf 4228112407) (lf 35738356260913) (lf 7449960547) (lf 3490133)) (node (lf 10847144907794660253702) (lf 8560262142083443753096) (lf 1657386792662171728) (lf 3219847))) (node (node (node (lf 11342651529) (lf 13893058618) (lf 11342651529) (lf 11342651529)) (lf 16040583343) (lf 123709622493337) (lf 3482023)) (node (node (lf 18143619751945) (lf 14227914836) (lf 18143619751945) (lf 18143619751945)) (lf 94905178124558541550600218) (lf 1585320401323032608) (lf 3277113)) (node (lf 6509830175) (lf 141300197744801) (lf 68727060930661) (lf 3408225)) (node (lf 10920724719606218145800) (lf 5167947789) (lf 9445818463007429755056) (lf 12482723847))) (node (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 62125695639569) (lf 122060556427418) (lf 3440913)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 8389107757) (lf 106993846205060452603936802) (lf 3195205)) (node (lf 123708011454623) (lf 55531042054213) (lf 130307900350637) (lf 3424615)) (node (lf 32438747504683) (lf 1827023) (lf 8389615675) (lf 105563317338136))) (node (node (node (lf 11879587985) (lf 16912449603) (lf 11879587985) (lf 11879587985)) (lf 132504104607913) (lf 8389369941) (lf 3195163)) (node (node (lf 6241394709) (lf 16912466044) (lf 6241394709) (lf 6241394709)) (lf 69823350956063) (lf 1612349146651181126) (lf 3195211)) (node (lf 55528357404707) (lf 44535120453701) (lf 62129856929839) (lf 3441009)) (node (lf 59927477755949) (lf 132506252353737) (lf 140754468831452) (lf 105564391079976)))) (node (node (node (node (lf 319495) (lf 11543429164) (lf 319495) (lf 319495)) (lf 7449468971) (lf 120960776315076) (lf 141303352131776)) (node (node (lf 17044108140563) (lf 1695846) (lf 17044108140563) (lf 17044108140563)) (lf 1405158271937216536) (lf 69825364418591) (lf 3195179)) (node (lf 10805829783) (lf 35738222010417) (lf 109412288176133265261609002) (lf 3424599)) (node (lf 1384489) (lf 1695949) (lf 141303419363565) (lf 3441021))) (node (node (node (lf 110511187435657) (lf 125356808634426) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688749) (lf 123159866671256) (lf 3211529)) (node (node (lf 10330428896601853558792) (lf 14228111444) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104466222637210) (lf 9445746397716005191888) (lf 3211583)) (node (lf 2214797329) (lf 1153027620231151792) (lf 68727060930605) (lf 3514795)) (node (lf 128104447402149) (lf 100344827939109294114897932) (lf 811091) (lf 14227767303))) (node (node (node (lf 113261375897744) (lf 12885884992) (lf 113261375897744) (lf 113261375897744)) (lf 91882494649641645491191824) (lf 6510321755) (lf 3522835)) (node (node (lf 6107389979) (lf 15301804132) (lf 6107389979) (lf 6107389979)) (lf 16980091067) (lf 59930162274341) (lf 3162439)) (node (lf 123708011454609) (lf 11953940565911115702338) (lf 132507057823917) (lf 3359083)) (node (lf 10994736881380318601250) (lf 62127843418185) (lf 8255266875) (lf 13892780056))) (node (node (node (lf 3422724115) (lf 13422477384) (lf 3422724115) (lf 3422724115)) (lf 3959840803) (lf 139103053766869) (lf 3522845)) (node (lf 10478020867438598586380) (lf 11732696719620923834398) (lf 132506789388489) (lf 3342667)) (node (lf 125905692598437) (lf 1477224663142154308) (lf 69826438324327) (lf 3359091)) (node (lf 90671650296583557193433100) (lf 5839167571) (lf 1153060608667254972) (lf 13892911144))))) (node (node (node (node (node (lf 548899) (lf 11275124776) (lf 548899) (lf 548899)) (lf 130304007577771) (lf 1744981) (lf 1720444884832075838)) (node (node (lf 1220629) (lf 138551887888456) (lf 1220629) (lf 1220629)) (lf 1540260) (lf 1008927827197329612) (lf 3211559)) (node (lf 10478164998020239884300) (lf 12953575599) (lf 131957033566376) (lf 3244369)) (node (lf 15369347237) (lf 119311039013001) (lf 110621361574202983892762670) (lf 3408249))) (node (node (node (lf 40134926016521) (lf 11543707692) (lf 40134926016521) (lf 40134926016521)) (lf 11879702699) (lf 52232641470487) (lf 3252619)) (node (node (lf 10671562903) (lf 16912449615) (lf 10671562903) (lf 10671562903)) (lf 34638710399003) (lf 122610177917086) (lf 3457325)) (node (lf 12819095703) (lf 11806208975238779502624) (lf 1941613) (lf 3440987)) (node (lf 31338833174537) (lf 128657491869900) (lf 141303419314385) (lf 3383707))) (node (node (node (lf 5167751181) (lf 12483280954) (lf 5167751181) (lf 5167751181)) (lf 26941055115281) (lf 6241869907) (lf 3195149)) (node (node (lf 119307817394327) (lf 983126) (lf 119307817394327) (lf 119307817394327)) (lf 68723839311931) (lf 9445746396616225063072) (lf 3408193)) (node (lf 6510092321) (lf 565315) (lf 68726792233005) (lf 3391845)) (node (lf 792726454291169416) (lf 1695823) (lf 25233924152) (lf 16107044871))) (node (node (node (lf 3288473609) (lf 14227767363) (lf 3288473609) (lf 3288473609)) (lf 132504104607919) (lf 68725987057749) (lf 3326231)) (node (node (lf 14631026843) (lf 16912449638) (lf 14631026843) (lf 14631026843)) (lf 16980091053) (lf 1603340847750348836) (lf 3375433)) (node (lf 2886000675) (lf 1630279) (lf 139104127590573) (lf 3211631)) (node (lf 1417261) (lf 62127843385361) (lf 1711436586065690716) (lf 10201382936)))) (node (node (node (node (lf 1613961) (lf 11275321384) (lf 1613961) (lf 1613961)) (lf 8707709976289488486564) (lf 1531274456545771540) (lf 141304224686305)) (node (node (lf 5704458261) (lf 704591) (lf 5704458261) (lf 5704458261)) (lf 12819161239) (lf 69825498701915) (lf 3326247)) (node (lf 6375612447) (lf 864796144299262110) (lf 7449976939) (lf 3391829)) (node (lf 56627600613411) (lf 8560226109437932765320) (lf 62129856946257) (lf 3506553))) (node (node (node (lf 9740205152083120300038) (lf 12482797626) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11745452199) (lf 1540278906820018198) (lf 3350935)) (node (node (lf 18143619768329) (lf 14227783764) (lf 18143619768329) (lf 18143619768329)) (lf 94902964506261946789871642) (lf 12986944728738600452128) (lf 3211569)) (node (lf 1318945) (lf 106115691421857) (lf 68726792478821) (lf 3318163)) (node (lf 10920724719606218145828) (lf 5436448781) (lf 8892402629997261095088) (lf 10200743943))) (node (node (node (lf 385041) (lf 13893107776) (lf 385041) (lf 385041)) (lf 62125695672337) (lf 104576584825608357357961242) (lf 3260687)) (node (node (lf 972861642219094152) (lf 15033221216) (lf 972861642219094152) (lf 972861642219094152)) (lf 4362575917) (lf 7181492323) (lf 3522881)) (node (lf 53330676293649) (lf 1613893) (lf 139104396091627) (lf 3539301)) (node (lf 1044931881915957384) (lf 909391) (lf 8523849851) (lf 92369177608216))) (node (node (node (lf 5436219409) (lf 835651) (lf 5436219409) (lf 5436219409)) (lf 132504104607917) (lf 8389402717) (lf 3473689)) (node (node (lf 6241345557) (lf 16107159664) (lf 6241345557) (lf 6241345557)) (lf 35738356244511) (lf 129757741613220) (lf 3490121)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 1957999) (lf 3342703)) (node (lf 33538393350181) (lf 101553901350691461298487312) (lf 1711436585126035516) (lf 10201579544)))) (node (node (node (node (lf 1613989) (lf 109962706092076) (lf 1613989) (lf 1613989)) (lf 4228259887) (lf 121510599237781) (lf 141304157569248)) (node (node (lf 14295441557) (lf 15301640271) (lf 14295441557) (lf 14295441557)) (lf 66524816023593) (lf 69825498701855) (lf 3457321)) (node (lf 6375596055) (lf 35738356260897) (lf 8255299691) (lf 3539285)) (node (lf 10847144907794593103878) (lf 745549) (lf 1657386792662171696) (lf 3375485))) (node (node (node (lf 13490135177) (lf 116560715481146) (lf 13490135177) (lf 13490135177)) (lf 1450033) (lf 119311307448473) (lf 3514795)) (node (node (lf 31338296188949) (lf 131955623329876) (lf 31338296188949) (lf 31338296188949)) (lf 94905178115550791936065562) (lf 123710025212121) (lf 3309881)) (node (lf 35736342749209) (lf 106115557105825) (lf 62129722662989) (lf 3440993)) (node (lf 10920724719606218129416) (lf 7315628109) (lf 1007715) (lf 12885426183))) (node (node (node (lf 1433759) (lf 125357211287616) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 1810525) (lf 3490065)) (node (node (lf 2080595987) (lf 15033417824) (lf 2080595987) (lf 2080595987)) (lf 12953559227) (lf 1876069) (lf 3227973)) (node (lf 106113677861009) (lf 55531042086981) (lf 139104127639725) (lf 3457383)) (node (lf 32438613270563) (lf 1958095) (lf 8523833451) (lf 10201096216))) (node (node (node (lf 7674638256168252833928) (lf 1032259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 8389369933) (lf 3277083)) (node (lf 6241624097) (lf 69823216705583) (lf 1612349146651181094) (lf 3244363)) (node (lf 55528357437477) (lf 40136939708425) (lf 69826572574823) (lf 3457393)) (node (lf 59926672416781) (lf 132505178546321) (lf 140754468831420) (lf 11274838056)))) (node (node (node (node (lf 581639) (lf 123156845821996) (lf 581639) (lf 581639)) (lf 4228243495) (lf 120960776315028) (lf 3162371)) (node (node (lf 47830433718291) (lf 16107044943) (lf 47830433718291) (lf 47830433718291)) (lf 1405189058732695576) (lf 105784551419033653416149022) (lf 3244331)) (node (lf 12819112095) (lf 35738222010401) (lf 16040960235) (lf 3473751)) (node (lf 26940786663461) (lf 1794253) (lf 141303419363561) (lf 3473789))) (node (node (node (lf 110512261177481) (lf 12483084346) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622121) (lf 119311240331416) (lf 3227913)) (node (node (lf 10330428900450345598984) (lf 15033172054) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103366643761306) (lf 8302034753247350751392) (lf 3277119)) (node (lf 4362346521) (lf 1153027620231151776) (lf 62129722466349) (lf 3539297)) (node (lf 97318121824393) (lf 14027432133) (lf 811059) (lf 704519))) (node (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 68725718605909) (lf 3227925)) (node (node (lf 50029859659795) (lf 138553766936676) (lf 50029859659795) (lf 50029859659795)) (lf 139100906021037) (lf 1603340847750594628) (lf 3211591)) (node (lf 864779649745617040) (lf 125908377215173) (lf 139104396091597) (lf 3441003)) (node (lf 102816082665643) (lf 44535388905489) (lf 8255135803) (lf 116558433779736))) (node (node (node (lf 5570207763) (lf 123158724870216) (lf 5570207763) (lf 5570207763)) (lf 3959840787) (lf 123709890928845) (lf 3359011)) (node (lf 10478164982626674442252) (lf 11732696719070832476190) (lf 132506789388457) (lf 3457357)) (node (lf 1384613) (lf 1477220814650114056) (lf 69826438324271) (lf 3391859)) (node (lf 90673421238059478307651620) (lf 6107603027) (lf 69827243663423) (lf 116559507521576))))) (node (node (node (node (node (lf 1161964990027153414) (lf 131952670539816) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 103915728511141) (lf 46734814781461) (lf 1720444884831944766)) (node (node (lf 1677893651) (lf 13422805064) (lf 1677893651) (lf 1677893651)) (lf 1540244) (lf 1135028616763703500) (lf 3227943)) (node (lf 1302559) (lf 12953575583) (lf 128108407095464) (lf 3293521)) (node (lf 1876133) (lf 128107668906121) (lf 132507192090799) (lf 3424633))) (node (node (node (lf 40134926082057) (lf 138550008840236) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 52232641372183) (lf 3285391)) (node (node (lf 10604445847) (lf 16913129596) (lf 10604445847) (lf 10604445847)) (lf 67624193466427) (lf 1843297) (lf 3522861)) (node (lf 14966579351) (lf 11806208975238511067168) (lf 62129722712165) (lf 3490139)) (node (lf 31339370061861) (lf 5436448837) (lf 141303419314353) (lf 3408255))) (node (node (node (lf 1207006484530069517) (lf 12885450816) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 62125695672361) (lf 8255152219) (lf 3162383)) (node (node (lf 119307280507017) (lf 16912449622) (lf 119307280507017) (lf 119307280507017)) (lf 4094124077) (lf 6913040483) (lf 3440961)) (node (lf 35736342700049) (lf 581699) (lf 110016382146554406048989228) (lf 3424613)) (node (lf 1044931881915957412) (lf 663631) (lf 25233924152) (lf 983047))) (node (node (node (lf 5435957257) (lf 704579) (lf 5435957257) (lf 5435957257)) (lf 106114751766697) (lf 6510321749) (lf 3375385)) (node (node (lf 2214813717) (lf 1032294) (lf 2214813717) (lf 2214813717)) (lf 1135012671898730668) (lf 129757943210180) (lf 3408201)) (node (lf 3422871587) (lf 56630687899719) (lf 139104127393965) (lf 3244399)) (node (lf 26941055131685) (lf 62128917192721) (lf 1711436586065690684) (lf 131951596797976)))) (node (node (node (node (lf 1220749) (lf 102266124582956) (lf 1220749) (lf 1220749)) (lf 8707709976289488437388) (lf 1531270608053633044) (lf 141304224686273)) (node (node (lf 1243039678253408274) (lf 1695830) (lf 1243039678253408274) (lf 1243039678253408274)) (lf 1368215) (lf 53332690034719) (lf 3375401)) (node (lf 4228112411) (lf 1581121) (lf 7315742819) (lf 3424597)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 62129856946225) (lf 3539321))) (node (node (node (lf 10268844169) (lf 109963645616186) (lf 10268844169) (lf 10268844169)) (lf 16040452267) (lf 1540282755446259734) (lf 3416479)) (node (node (lf 31338296188951) (lf 123159530176596) (lf 31338296188951) (lf 31338296188951)) (lf 94905178124558541550665770) (lf 1585320401457348640) (lf 3309873)) (node (lf 2214846489) (lf 141300197744829) (lf 59930565189677) (lf 3342687)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 9445818464107209818288) (lf 11274616839))) (node (node (node (lf 9961593105864873607174) (lf 116561118134336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416572945) (lf 14967087323) (lf 3293455)) (node (node (lf 972865490711134344) (lf 131956428636256) (lf 972865490711134344) (lf 972865490711134344)) (lf 68723839311917) (lf 6913024035) (lf 3547567)) (node (lf 106113677910169) (lf 46734412161093) (lf 132507057873069) (lf 3359079)) (node (lf 1044931881915941000) (lf 1712335) (lf 8389615723) (lf 94568200896536))) (node (node (node (lf 82209907429036952849055752) (lf 16107044931) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833297) (lf 68725718556749) (lf 3490073)) (node (node (lf 6241345549) (lf 16912449656) (lf 6241345549) (lf 6241345549)) (lf 69823350956091) (lf 1062977070777794724) (lf 3539273)) (node (lf 24741763391523) (lf 1687751) (lf 62129856929895) (lf 3375473)) (node (lf 26941055082509) (lf 101553901350691461298454544) (lf 141304224653501) (lf 94569274638376)))) (node (node (node (node (lf 73735) (lf 13892943916) (lf 73735) (lf 73735)) (lf 7449485359) (lf 119311307415701) (lf 141304157569216)) (node (node (lf 1745045) (lf 15302516836) (lf 1745045) (lf 1745045)) (lf 66524816023577) (lf 69825364451415) (lf 3506473)) (node (lf 6375858207) (lf 35738356228145) (lf 7449960491) (lf 3359063)) (node (lf 11745435815) (lf 876635) (lf 1657386792661942320) (lf 3391869))) (node (node (node (lf 13490266249) (lf 12482953274) (lf 13490266249) (lf 13490266249)) (lf 26941189365801) (lf 123709622395033) (lf 3547567)) (node (node (lf 10330320810210796666888) (lf 14228062292) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 94905178124557991190806554) (lf 123709890896033) (lf 3359035)) (node (lf 53328528793625) (lf 141300197728433) (lf 62129722662957) (lf 3473761)) (node (lf 97318121824421) (lf 6241755149) (lf 1007699) (lf 13422362631))) (node (node (node (lf 1695903) (lf 12885737536) (lf 1695903) (lf 1695903)) (lf 91880723694654925561987088) (lf 53332555817045) (lf 3358995)) (node (node (lf 3959676955) (lf 15301656676) (lf 3959676955) (lf 3959676955)) (lf 106115557187757) (lf 59930162520133) (lf 3260741)) (node (lf 123705863905425) (lf 11953868503918762827842) (lf 139104396091621) (lf 3506535)) (node (lf 58827831877675) (lf 1712209) (lf 8523833435) (lf 109961363914776))) (node (node (node (lf 1543675923) (lf 13893173320) (lf 1543675923) (lf 1543675923)) (lf 132504104607889) (lf 123709890978005) (lf 3391773)) (node (lf 6241296397) (lf 69823216705567) (lf 1612345298024710182) (lf 3260747)) (node (lf 11611218085) (lf 44535120453641) (lf 62129856897071) (lf 3482023)) (node (lf 59927477723173) (lf 132506252353681) (lf 140754468700348) (lf 109962437656616)))) (node (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 118761551593620) (lf 3187075)) (node (node (lf 47830836387863) (lf 16107823216) (lf 47830836387863) (lf 47830836387863)) (lf 1405189058262794264) (lf 105785658228184424664121374) (lf 3309867)) (node (lf 14966595743) (lf 96716463925156082222497824) (lf 15906726059) (lf 3490135)) (node (lf 31338833174565) (lf 1794255) (lf 132507192074449) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 131953878499386) (lf 110512261243017) (lf 110512261243017)) (lf 62125695688745) (lf 123159866572952) (lf 3293449)) (node (node (lf 10330428900450345582600) (lf 15301640278) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1548349) (lf 9445746397716005191840) (lf 3309887)) (node (lf 6509830169) (lf 9445602264933595480224) (lf 68726792429645) (lf 3195235)) (node (lf 128104984289447) (lf 14832771277) (lf 679987) (lf 15033171975))) (node (node (node (lf 1140957193) (lf 12885934144) (lf 1140957193) (lf 1140957193)) (lf 132503030849709) (lf 6241869909) (lf 3211543)) (node (node (lf 50031738707987) (lf 15301853284) (lf 50031738707987) (lf 50031738707987)) (lf 12953559213) (lf 1603340847750594596) (lf 3227975)) (node (lf 1008911880453079184) (lf 14295834821) (lf 139104396091565) (lf 3457387)) (node (lf 129205167038635) (lf 62128917192781) (lf 2072701) (lf 10201251864))) (node (node (node (lf 1812127763) (lf 125357748158536) (lf 1812127763) (lf 1812127763)) (lf 1378133375235407890) (lf 139103322218709) (lf 3391779)) (node (lf 10478164998020239933460) (lf 12953575611) (lf 128108474212521) (lf 3490125)) (node (lf 15369314469) (lf 1477224663142154248) (lf 69826438291503) (lf 3473779)) (node (lf 90673421238059478307651596) (lf 5704933395) (lf 69827243532351) (lf 11274993704))))) (node (node (node (node (node (lf 1220745) (lf 11275272232) (lf 1220745) (lf 1220745)) (lf 130304812884133) (lf 51132995510293) (lf 1720444884026638398)) (node (node (lf 46730922074131) (lf 14227767375) (lf 46730922074131) (lf 46730922074131)) (lf 1343636) (lf 1826911) (lf 3260711)) (node (lf 2214846487) (lf 12819325103) (lf 131957033337000) (lf 3342673)) (node (lf 1368103) (lf 8560262142083443769540) (lf 131407344681134) (lf 3449251))) (node (node (node (lf 9740061028098951421958) (lf 11543756844) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 12819243183) (lf 1540282755446358086) (lf 3293443)) (node (node (lf 1253401) (lf 1032271) (lf 1253401) (lf 1253401)) (lf 34638576115739) (lf 53332555735073) (lf 3522863)) (node (lf 14966841503) (lf 11806208974138999439392) (lf 68727060930667) (lf 3211615)) (node (lf 26940786647049) (lf 6241787981) (lf 9445818464107210014928) (lf 3441023))) (node (node (node (lf 11611021453) (lf 109964048269376) (lf 11611021453) (lf 11611021453)) (lf 35737416605713) (lf 6376087579) (lf 3211535)) (node (node (lf 720660063086346376) (lf 1032278) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570860077) (lf 7181475939) (lf 3473729)) (node (lf 53328528744465) (lf 680003) (lf 110016824881924623630434348) (lf 3457381)) (node (lf 8560081976655523119240) (lf 647239) (lf 25233924152) (lf 16912449543))) (node (node (node (lf 3288604689) (lf 15033172035) (lf 3288604689) (lf 3288604689)) (lf 132503030833321) (lf 68725987057741) (lf 3408153)) (node (node (lf 2214813709) (lf 16107110512) (lf 2214813709) (lf 2214813709)) (lf 1564735) (lf 129757943210148) (lf 3424585)) (node (lf 3422904355) (lf 98530627489893313900199942) (lf 8855504637150434525356) (lf 3285391)) (node (lf 24741897609229) (lf 101553310987325458780586000) (lf 1711436586065559612) (lf 10201530392)))) (node (node (node (node (lf 1351829) (lf 105564659515436) (lf 1351829) (lf 1351829)) (lf 1433647) (lf 12544200348022960848916) (lf 141304224555201)) (node (node (lf 1253525) (lf 15033172047) (lf 1253525) (lf 1253525)) (lf 12752044182) (lf 69825498701911) (lf 3408169)) (node (lf 6375596059) (lf 35738356260921) (lf 7315742763) (lf 3473749)) (node (lf 10846892702916925472774) (lf 8560262142083443769480) (lf 62129856716849) (lf 3187075))) (node (node (node (lf 11342585993) (lf 12482895930) (lf 11342585993) (lf 11342585993)) (lf 16040452263) (lf 123709622493385) (lf 3449251)) (node (node (lf 31337759301641) (lf 125358553464916) (lf 31337759301641) (lf 31337759301641)) (lf 94905178124558541550665754) (lf 1585320401457250336) (lf 3195187)) (node (lf 4362346527) (lf 141300197744817) (lf 68726792478765) (lf 3375457)) (node (lf 10920724715757726105608) (lf 7315497029) (lf 9445818464106941382832) (lf 11543085063))) (node (node (node (lf 1302673) (lf 12885606464) (lf 1302673) (lf 1302673)) (lf 62126769446953) (lf 14832853147) (lf 3326223)) (node (node (lf 972865490711117960) (lf 15033368672) (lf 972865490711117960) (lf 972865490711117960)) (lf 8389140541) (lf 7181459491) (lf 3178821)) (node (lf 123705863954585) (lf 55530505183301) (lf 139104127639781) (lf 3408231)) (node (lf 1400875) (lf 1695943) (lf 8389615707) (lf 102264782405656))) (node (node (node (lf 10805715085) (lf 983107) (lf 10805715085) (lf 10805715085)) (lf 106114751733905) (lf 6241820749) (lf 3522841)) (node (node (lf 4093911061) (lf 1032312) (lf 4093911061) (lf 4093911061)) (lf 69823350956079) (lf 61029808365639) (lf 3162443)) (node (lf 55528088969251) (lf 1646665) (lf 69826572574827) (lf 3408241)) (node (lf 59926672416805) (lf 132506252353741) (lf 141304224522429) (lf 102265856147496)))) (node (node (node (node (lf 188423) (lf 116559775957036) (lf 188423) (lf 188423)) (lf 4228243499) (lf 121510330671253) (lf 141304157438144)) (node (node (lf 1237015) (lf 835663) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 52232909938719) (lf 3522857)) (node (lf 10805829787) (lf 35738356228129) (lf 7181459499) (lf 3408215)) (node (lf 11678318759) (lf 12175328519692063703106) (lf 1657386792527724592) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 123157785346106) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622125) (lf 123159866671304) (lf 3178761)) (node (node (lf 10330428900450345598996) (lf 138552693194836) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104466222637226) (lf 141302345441489) (lf 3391803)) (node (lf 53330676293663) (lf 869299194305052832) (lf 68727060930637) (lf 3490145)) (node (lf 92919941079177) (lf 7315496973) (lf 1007667) (lf 1695751))) (node (node (node (lf 1695919) (lf 131954281152576) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 68725987057755) (lf 3391763)) (node (node (lf 3959644179) (lf 131956697071716) (lf 3959644179) (lf 3959644179)) (lf 12685107373) (lf 55531981545509) (lf 3342661)) (node (lf 123708011454617) (lf 11953940561512800755778) (lf 132507057823949) (lf 3539303)) (node (lf 10994736874783114616866) (lf 53331750395977) (lf 8523833403) (lf 10201194520))) (node (node (node (lf 1812111379) (lf 116561655005256) (lf 1812111379) (lf 1812111379)) (lf 7084346957107568115856) (lf 139103322218715) (lf 3440925)) (node (lf 6241624085) (lf 11732417495893935505438) (lf 1612349146650951718) (lf 3293515)) (node (lf 11611218085) (lf 44535120437257) (lf 69826572574767) (lf 3539313)) (node (lf 59926403915789) (lf 8265082710607389065360) (lf 139104060407996) (lf 11274936360)))) (node (node (node (node (lf 22541666230281) (lf 11543560236) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 120960574849172) (lf 3195139)) (node (node (lf 10256524826167014998022) (lf 983119) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1531963) (lf 105785658223678075989245982) (lf 3326251)) (node (lf 10671579287) (lf 11806208975238779568176) (lf 16040943787) (lf 3539287)) (node (lf 22542605918217) (lf 1925327) (lf 132507057856689) (lf 3539325))) (node (node (node (lf 3020038157) (lf 12483231802) (lf 3020038157) (lf 3020038157)) (lf 62126769446959) (lf 1794139) (lf 3326217)) (node (node (lf 119307280507029) (lf 835670) (lf 119307280507029) (lf 119307280507029)) (lf 35738222026797) (lf 9445746397716005126304) (lf 3350935)) (node (lf 4362346513) (lf 1153027620231053472) (lf 68726792429613) (lf 3228003)) (node (lf 128104447402121) (lf 14832738501) (lf 1666398938913718322) (lf 15301640199))) (node (node (node (lf 5435957261) (lf 13422362691) (lf 5435957261) (lf 5435957261)) (lf 106114751783081) (lf 8389369947) (lf 3227927)) (node (node (lf 10404369013426501148690) (lf 16107044966) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16980123837) (lf 1603336999258325028) (lf 3260743)) (node (lf 2617548835) (lf 15369576645) (lf 132507057627309) (lf 3309933)) (node (lf 128654538801323) (lf 62128917192777) (lf 68727732019293) (lf 123155503644696))) (node (node (node (lf 5570256915) (lf 131954818023496) (lf 5570256915) (lf 5570256915)) (lf 12684927125) (lf 139103322218701) (lf 3457315)) (node (lf 10478164998020239933452) (lf 106115691405487) (lf 132506789159081) (lf 3178833)) (node (lf 15369314469) (lf 1477224663142137864) (lf 110620845065368920025317422) (lf 3252619)) (node (lf 90673421238057828838834188) (lf 6107619411) (lf 69826438225983) (lf 123156577386536))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc231dc77f0c75269e4d3840895ab156c2f84ad3924a1a32568c5d10df311ac2f3466d8df20e5a319c66d0c661712567c2d705112b3605d891d064d2b2e29185f695930f841be4ac780120a1a562c531120d06de14781b7050d2b0e161890a958305cc50c4abf904e09044ea4abd812e0a3a55dc3df0c5f1724317878495731d1c26e4ab787f20d4420689c909b52ad626584cd121d2ace231840a956316d42054a6586a22992557c3df06fd2ab62f48aab9402102a554c18703612a9e2f289870b2d2a961b284f4954709a412d805884ab0954354c6a900992a863a384da939f04f42584747939e1d1a54fc2dd05052a764e3866c953714c42f246698f0e19a2337c78d017a18d631a866e9533092414a89d48c8f191c0264a97852a09245434a9586ca2a4e26284f09523024c547c17b050d25fe4bf885c951b06044134a8b82560c9a4eec5c90d27277434946318c621a4a544c04d0dfe1e3c3224a8782862752542c2e311f92a0e2e0890114312a061fc85c714ff269c20546918f0e1a4253ec17d050529ee0c1828894f3090453bc29313a929d60458a5094e700940d94a7187be12c2537ca6310b91d0e0b582828c5b1d0c31689aa94db020c1434a6b858224aa534c17b1299299e0b582868de71bcc1cb47438e161d0c52c495192a21c2a532c4c509b5298e16f896a9343003c1414779898a0fe420689a10e121e8c3bc4a6186a2138a52fc01d036529760a480b694b7119452a4a5989be16e42064a5786a226ca52ac3510821294e124832694a304f45264a4f86961042526c0250179030606081c2949713fc2d846f5857e0c7a312c3970c4a1bd2523c0250b92291c05c4a498b9202dc523c78b148b1ce4336491d923a19a2521c5e90b661372520c17f0392002c2744949829e252251fc931063d28f626e85b30bc928ee23c841e8e2b1e8c38a4a3985fa0ae251bc44f01c528d60a9826f067d28ce16982829463013417d8a2f8c961d9c35d4a2d8a6228ae2e089030bc928a61c3800b071d289e1308058944b15242724a238aaa2432510c2df0be9287e13a826300b128762a586ef8ab60e8a30ec61d0dde0e5a50dc573091e181a50cc4c509b9285e3c8861e942b0f942cb4a138b961792030c06300c20c92508c50b0a22136a507c3f9085128361bd806506f1282e2de840c941313142794a078bae0ab2502c5b70c09280e459860b115928063cc870d8f0e1c32183c60b1369076e0ed830693ff0d6c27249fd8ae616424fdc53f0d4527e6378839693ef0b5c15c4307860e0ada4fac17d050d27ce316870b08190c06429855510ad0bfe17f830093e3123c30249ef87e210d426149ed93be272a4c9c9730f251d364c9874c93d7060c2b184e68ceb1e5c33a49e98aaa139a4f3c52313cb114c2f849e382ea099c0e649e185c60a0a36fc7670dbd277e3a385c313bb18c43c449db8c5a27663c185c093af172c29f85e493ab1b2c19349d388ca040a4e8c5b50bcd1a8e10086a30bc9273e3ba879a939b09940ba81cc9397131426f46338c661e2a180c30100b127263a387750e1d27160ca89c4938f1ce43ce4227844e046c02c49c586060a3a0e5c25f032a072a33cc6350cf11a8e3cd87750d45270e16f88f8920324043a149c184be01624dfc59709c61dbe3b789bd8f2e1d0a4ddc9af136126e616882c5108126de16f8282936b15742f9462f896218bc39949b387f210324a0c5c3123e0c92365c6cb1282170a4d8c465082119c63c886708d431e5c35049af934e171a49ac9350e8526b64d6826504ce215a4d6c80f04e220824d5c7830b8d26a62b185f28d331e4434c49a792261e0a4d2c9350ce9268e0ba881c93430fe42df499f87e20e3a3a2c7870e8926760be81c8933709c42d746878ece1a1a4aac54f12a926663d08322932f25cc397499581260a124c9c7a30ed9264602683970c8e1e44378498f869610724c6c6c90e6f1ce439b498b895a1e543cb8730931302541434987925e1dba4c2c9730ed9260e0c1828292a70af414147a192a61e823a8c7870ea126061b0841e92ff024c4bec2df050925ee2328143095925e60498977830a0a1a4bac185050525ce3d187a092e30a44192496f8ea21e1c3d3496d857a25ae1418969801e0a124b3c7870f0925962798963924a1e024b0c5730b25257e0a4895d891e12b24adc24112b304ec1934957812a0a2238cc7a70f0e1c624aac5610745254e3d186c092a31e5c333494f82fa25360478286929711c42f3494982aa01624a3c7790b7d2516026802b0c8a1e3c31b464f8dc218ae026862b0c9d250e23584ac928318d43c6493f8696103249ec5590306139a49dc143064124e6319871092670524499493792620c8249ac7970d8524ce19085e712631b0c497c7970f2924b61fa84be925704ec19049298126249e0c08286924b1e8c3a649238b8e2486190891f8f0a24763c386c4923703f406b80d50c470014026861f0f22191a310c0050c46188248cc7750e8d245e31a86ca922b11e424083a292271e5c385491181060a22487c005072e18843bf86f2921b0b7c2f9490b8ba21792484c2bd0bc9241e2f289058b86240e3ca89018f2e1e0a354c6450f1e1aa247fc1750306141247ec175050523ee416883910660d4420448f982f60a0a47bc3dd08d212c247ac459091212b2479c35b0831) (ReplayFast.packedGroup 6 0x6044124b6b8ae618025b4c3e70e0a1a225b3c4af0b1e181a5b2c525098e13725b1c3fb08aa102a5afc56f0a4a164a5abc2f50c09198e41f87e7116a198c5ab88e70bea0af416f82e310b2208c148824102760c9c36186c50d4219a404585f5057a228444f87c510de17c429185550a96156c46c83a302e610fc10081fb0efe010c0e981d103aa19b4314862b013202da5abc663107e1f9c2fa82df10b2093c2fa82bd05222d5a331c66316ab298c42c4663907e1f9c45a8b5f11ce182c46788ef16c6208c5aa86c10d861b1436489730cea19a439b8b3d057e0524148808b08ca29d452e879101fa040c25880d501ae010c1f480a10cc61c1a5b1c2e316c315742fb4b5f849e1f9c148883f05822d5a4c2c9850b252d762a785f696b700442744b59839e07f25abc8ef164623825aac2910dea0bb44774b538ac617da5a8c2ed14d52d3e06b82b2969b0d0419d830515452d2e42583a29693005c00a80b8968f1b044b98606968b0bbc178862696870fa430e86fe96830fac3148706967f022c2328a750cce244c52a47578ae60d941fc86ed0e3e1d5c1be8427085613c41ec849501362ad259ec5d705da27c259dc17309b92ce638a8664966f244c208476f8ede164a59ac08b08ca102a599c18509d12cc61af84ec965f175c4f84b2d857a0a12595c5d716312ca60c189e08347068c1bd4b278c021c6421349bf848a14d41ef89be964b11843364b238bae0bb4590c31f0f422c6258fca630fa12c760a184b0963715bc38e4b198ae6180a58bc18113c12c5631386dd06d12c4e373877094c3131427a49f986a229623d1c55d0bf11e5e245849313211e4600f814701791e3e0e984cd02d11e1e23284ac8eff090c01f82008efb205437788208ef70ff420547758a6a29822bfc5d70c060ad410c8515009a1da42bf477387ba26423b3c02507be29341bf840709611d860b589108deb090437a475d92e6180a3adc1d10c450dae1e3864f06d51d6612485968ea70b04165880c8c9300fc1f086488e7f05cc0d9473d847e149c4c847398b961e043c6878312e6245c4978ad906420c7c2f3810b0882126c033872b8c561cb2391c2fd05aa1c8c19b825b15461c9605180728e47099419b4073832e0a3a017c02f00e51c86263826c8d7f132413643cf8bd6179422f84730b9a1bca1b6c3cf06d90dae1e3836a86d30f1c1b44367878e0d9a1b5c34506d50da61a2836886cf0d141b346298d7e18a234fc6bf0d3d1a2e35f868a8cc71afc331463f8d7e18fa1cbc72b072d0136395804c800b1cac00247058e561c1231ec72b0c791b563b386d489a31dfc26846858efe1a1232fc77f0cbd196e3bf865a8dbb1dfc36e427d8f2209f233ec7910cf91c763c889f88c3f1e4430f46d18f221b42321c7910c8519163c786448db31e3c3b046818f1e1a02366c78f0db10886366822081031b3404046978d9a1a5a352c6cd0d491b9e3c386e68d5f1e5c35746538f2e194a326c7970c991ade3cb86b68cb31ce432c46578e72195a324c7390c911bf639c871c8dd71ce4375467f8eea19fa1dcc775077119563ba86548df71dd43b946f78eea1d4a374c7750dd11a9e3d186a68cf71e8c33d41698f4605a2328c7a30ca116fe3be85be8d5f1dec2df45198eb61462353c7590a3119fe3ae851889a31cfc268467d8e7a1342225c723089519ee390844a8cb31c9422543b98df60ee232bc6fd07710e5e37b839684fb1abc13e42218d4e08820b4c67b02d1195633f81688ca719f40b440818cb20202328c6550101193632b808080db194403646498ca601b2026c64d00991916322804c8c4f192402640058c4e0012314c6290009246e162891a95e31e1457846f187961bc255ac34915692a5e1658a96948f0a5c5234945802a25120c9c0190325063e00c818e813f005c04f419180320642268c34909a116061e5858087d30f141f4435786860d5a2bfc3cb0afd160e1e58582893f0f2424f449b8792126a24ec3c909390d661a1835886ab0d0c1aa402b802a00aa014c0150051009e00a802686d7006c1b5436980360da21b3c01b06cd0f9e1e283e687d70f141f543ed878a0fb2050c01701410fde1e683f689470f44251458787a6161a588c57314112c3e55885e6961b1984325c64b0099285e0028a170cb928be3018593047a18042c9811504a20bde51782f68c3f187c0024b0380ca06ca4a3c46316051ad63d186b4844f01c4113470b8e161702136c7a3128d0976136825d00b11bc61cb857f0de21e443b14b0b886a0fc425d4b0992e61e02555caab0bcd297e52f80ce960f077415b4b058b962c0e2e18b019206178a1dec3bd078216b257fc55909d9147628e82b695fb126424a899095f712a41b8842695f315640bc84ec95ef15ac2d44af58b96179a517ca2f0099192e3b3864a95e7113c15c49a787f2269c2e244058b72101426f49db87f2102a3cac9db0f292bc62d785b10782146c1d143bf877e0ef41c349c1860a0c0c02c426f84de2702577c7150f012bb648285ea938f00dc039478587a60f342d747118e22271c2f5470b8f0a1e0c3c387970f321c2c575c5e715d316d42044ae787f210aa572c53f0a72235a571c009018d267601a899c95c3172c56fc9050bcd2b761ff8489084d2b6e3cc85e295b3172c302461b8f1e186c00246d38efe1b4a56bc7850f0e)) (q (ReplayFast.packedGroup 6 0xbc41278b450c561a1438383e7004a29cc5ed81b082c3198c0b08bdf163d2f860a084b09637165c58d83e50c8d2f7e3f5829305da2f7c3f285c50f1a245c30587df12770b0449d4bdf8fd60bb4149824f0b861e3448b8bdd85820c7a5edc15f03250586045816097b3206c0c188c897af0bb437a4bd5804a06ba5e9c45509592f4605080ba979f005c00a80ba8cfb05ac144466f891a12b226bc16b057a0a220b0c663052e19f40b0801f09ae2f3442e85c9028a19ba26bc2970c661e420b0c29702c22f142e48783179a244c26b885c979b183c4694bc591d6182c46944d7852e093c2e487890df62f1426b8bcb878a0f2c2ca4bc5852e0bac099878689af2f145c4813b09ad2f262cb8b0d874e0e9420844d7852e17243c68635169202dc3c382e9161a135a5e2c13b052e17243c6863516921e2437d824f149a1e1c4ea82e9057a19142fb86ff0a460f9c2cb4161852e26bc0b04ba58ac6235a5c3c6d306ad1e1e12789408d7f259c2e44161852e17143c6878b0c6a1cdc0b08135016e044c3c342a58cda187431486cf04f21afc1ab4161852e17143c6891702c20524152823b05d20c92152c2970b8a1e2c39b81490ae21e3431a8a4d14ba2d243c082a509a915c61e283c9095d13560a48b63176e1914323864b0c4e1b3c37f87290cc2135c5c484d50bb21c7226bc3f907fa028226acb63176e10345c4871d07d20d5c25784c7093e09b404d84d184f21882152c2970b8a1e3431a8149149a2d243c486fb0f0626f448b8781176e093c4ea8325057a0a942fb85230b26165c1e583dd0c8a191c5c386cf174a0d5c4d94161852e17143c486fb16c62edc4538bb1178a08f426881610e3a0f74230859703130ebc208416182c216d459a41618e4e08f414b85c50f1a18d45a4878b0e6e1a5c5b1816107f20ff424f8ba7031113462b885930a4614a42fb82df05c6203a0c4cb63176e19b430e86cf176e0a5c3148189036206ac012816f06ae26ea0b0c23d0f1a18d45a487890df61e045b18bb7081a2e2426a816104da09e4310861b0de61b3c2b885950b260f7c292835682c308f43c486fb0f1a1a5c268818902c206aa26ac23d0f121bec3c0800104f609b4268c4d10a2214342c944d1847a1e2437d878d0d2e187437986cf09a216542c983df09aa0d5a268c23d0aea087426884d703552f1614b85c50f1a18d45a48b63176e191c5e285b50bb22f1e5c4871c978b0a5c2e2878d0c6a2d2432587290c8e191436782970b8a1e043c189bd0f1a18d45a48bb7174a1e2c39b8b63166a0fe424f8ba7052e1e3431a8a7506ae26c25d3c3dd08c212a233ec2970b8a1e3448b8b510cf92e2620583ad08192c961768bad176e25cc5ab8b49174d19f614b85c50f1a18d45928791178a012e14b85c50f1a18d400f80bd00d2019c025878312262edc3c08b490f121bec34b8597036216540d9850b0ae6057c33e827b171119f60af8bb70bae19f45c4c61f0d06064a33ec15f07fa1034136819309b219f43414b2597122c945e2cbc510a2182c42b4bc58c1e18344664b25852e17143c18913176e1e044b9878d0c6a2d5c5a485d717321e2c39b86b516c604f452680b7171a0bcc3018b2f043215ec5e282b50b7a09e413d840b0c522c925e2cb63176e01f4050865d0e3a11844d88bbf874a12c25c6cbb70bae25cc5cc8647171a25cc5cc86270dba192c3308b630e2a2efc05083f9091e109c136860109de0da25dfc647176e00041fe8b9f081a09b41a98b9d898e1c725c4c2970b8a1e0c4898bb70f0225cc3c6863516ae2d242eb8b99137a2e3c3238bbf149229345c6864b0cc219143678647176e0a5c5318bc30142187c54089b317122e725e1c09b109d2efe14b85c50f0225cc3c6863516ae175c5cc8b49171e191c3c18913176e298c5c685d7052e17143c0878312261e3431a8b49176e25cc5cc8bc117862efc30f4bc387fa145c079c0f308152f061fd80d908ba2ea433d4bbf852e17143c0897317321e0c4898bbd07f2213a5decbb7081609b423784cf0e39145e5db86b507fa035c205826d0566117423785170e392eee5d4849a97132edc5c484c907f609b25dcc9bd170b04f45c24bb7868e0d0c2064b85852e29345a486450d9e191c2eb8ba5170e2a045c289b2976b04cc1758320976708ec174831e976321745d7c60d11d52d5e2eb8b9b16ae02da5d6c24d028a0c925d5c133022602da5d4c3fb0882102a5d3c2ed061a175c4b98b990d6a12940a48b3d14ba186452683250b1208ec32586610142000413d83fd00fa2e7c13684c50afd2e965b18b8897470fec22a848b0cf52e861fc83fd142f285c0504b578bae044c5ab4b9f8c8a191c367861f07fa102c2068b9d875a0d5a5cdc109021618125ccc3cb079218025cbc347069209b25c9c27917252e1e05b8b630f22191c32586d1171219845c380a0972b175c2498b56972705bc264840504d92e46294853b0e392c6e2cb859307ba2c6a5c7c5d705e615dc3014b8997122e3613c827b0c3d2e265c68b65171229625c6c16f0c3e0ff413684d708192e2e5b284e317130d4c38e4b8787fa102c2068b8588c20d5a331c663100d2e0e3fc83a2970306041404b7f82d627825beca630fe12dee29986f296f30bb459546638cc623b25bbc305143d2dd6041897696e7093c0d54b7185ba2dbe0c0828296db) (ReplayFast.packedGroup 6 0x197c32387810f06244c5e086a50d6a145c310816d03a62ef40fc82b307f2039c0508a48964b0a5c2e4878d0c6a2f6c3c189130d2e1e044b98b35027a2c925bbc34116ee0cea025c7e9052e22dc2e4878112e623a447885d700960bd430284991189012e04582970b921e044b98b8f0bae216c3c486fb0f06244c3c68635114621c43e3804b0c8e2e1416e8825178209145c84b8591461f1c14b85c90f0225cc5c7804b0c961ca432385d710b61e0c4898b8517722ff6173833a970b0a5c2e4878112e62e3c451804b0f0626f4489878d0c6a21c45c24ba786ce13d234cc66300fe1fa414b85c910822e9c14b8698974f01fc4784b8d801a083226ac66300fe1fa414b88b7108225ac26a85c901162fe447844d5852e17243c68783122618d434b878112e621c43e38ba711d2135442d861105ba23444788825027a022c5ed8b35164b29d45248b8d174205b42bf44d5974e0a5c2e482bd17fa022c474829711461f1c26a8b2497fb17243c68917063e0bb44784ba7826a216c16e882501162e9a09ac297049e04d25fdc1b302be06c25fcc78d0c6a1e044b98b56964b1e3448b829711a2184442d8b5111e113563c686350f221e2c39b87831226245c3c0814914ba08ec5928a4d09a92f260c981b0974f1f1c43888a3052e17243c0878d0f06244c3c486fb048a18d44b98bc911e2175c5c7804b0c562e9c2948bc10cd92f2629d8bc897ef02c42584b8b831a13ca5b2cb65171614cc38e4bf5810e02645244bf38a66149426c866d0c520ff4043840c97e309ec3104a8995120f9a5f7c8a5074504d6160816080ff198c09a87db00fe1f6c14b85f50b921e3448b82bd05be0b8c426895b102d2fb6243860496ff04ec54c407f906601fc45c829705be0b8c42682b5102d01fe419807f0bed1a663c68301922e2d4203fc8b9052e221c43187b90a4601fc4578b5d0ac615542b08817116602ac122843f056a213430788ad0b921e043c489730df62e3c5ca8b1a856b1b2c5eb407f8a4622e414b88870f72170c3c0878d0f061e244b989170d2e26f437d807f102e2f5c0b9884d0afe138c307860d115a22cc5ca82450b2e29cc1ee83e506aa1b4c313407f91720a5c2e187890df61e2c39b8783137a1e044b98523110e218c3dc81e30aba15942a988b3171e01fc426860f115a2e54055843f16360944315874316ca138c33683ad07ba273a055c889074501fe14b85c30f0225cc5c787890df61e0c4de878d0d2e245c38a86b50bae0c34176824f16f218644a08bad0c0a165c5af84a50266191437f807f14e6138c1d283e680ff192c39486470d32189c34286dd0bae05bc310819303ae09ec0d882b5004a02ac06e807f06d210ac24d41358cc604d43e787eb12d60c042e1878d122e0b7c17187d117ae1f32180c29305be1f4209ac1350cc60c045bf4beb869613aa5bfcb7f0be92fa62aa85f096ff0af414b82df05c620a4406864d84820582180cb7f06021932377cbc70ddd0c06045830097cb090c0d94be39696156c42b4301852e17143c689170bea0af416f82e316a2203c18085f097b7007c09c80bc8aff175c17982350c0608740d54301852e17143c6891716a2175c3c0878312262f045db8635169225cc5ab8b99137a1a9435a8523060205cc4fc8a59143213743bf83530b7616e4263871d054a191c06b82f30afd2f0e2ae856517852f1e2aa8561178722741d146ef91ae2254377464d81162dfc3264ba58aba2e925cec8210aaa2072326c5f10a4617d417182df052e17243c0878d0f06245c31a8913137a2d245db8b9d10ae2124407855510a605cc52c84dd13f20d4c2dd85b30b72131c5e082a501ae2f0c3264b9d85c60af409d83270482209a5bfcb7f01160a5c2e4878112e6175c5cc878d0c6a2d5c5a48b8f009618ac39686470f06244c5db87890df62e745dc82ed0bea0b7c1718767101e2f045c8cb91174d2ee65db8b990c0a180c5d4849b0ade0fe45e34ba79692191c5db85d70b2e164c586856f17821c725cec2970b921e044b98b8f0f1a18d45ab85d71732012c3c18913176e2ee25bfc2970bea0b7c171876705be0af40b0885c8ecf0914127880e82c304ec4ea41358cc605843e7808b0f9e2e74414860f106e0a5c42185c50f06244c5b1878d0c6a1e443c58737137a1e044b9860d107a20bc3d882df17b61d9c11e85f716fe191c249813516cd2dfe122880d105e20ac291856310722dfc5c54767852e17143c1891316c61e3431a87890df61e2c39b86eb137a1e044b9882f10561ec45f2856f0aee2f8c24981350c0a12bc5d38767149216cc2da858b0cda1bcc04c840d0c521b4c1ab8be782de13725f2cacb0b252f8e417882b0f622b2c58d4bdb90520b7c3078837052e17143c686350f221a5c1738bdb17c608cc19b4be390520b7c5f1821b0e8606aa5f1c82f0f620bda5edc135022229225cec7cf052e170c3c68917173a0af4171895b10192e763e7884301160a5c2e1878d0c6a245c3c18bdb107a182c41b8149107a2f7c5ce824116c220325cec91316c620bc3d8832505de0bc432385f7137a244c417882b0a4615742aa880d107205cc52c8353173a13725edc297061a162430c84a517b604ec3c34bdb852e170c3c6863517be1e2437d878312261a5c41787b115960bbc12785970b262c342b98bda97bf007c0a280bc97b7))) (q (q (ReplayFast.packedGroup 6 0x1e9c2138c718b6a30da637c9130e2d27264e4840892a304ec2058951016d23ee1fc840311f5139600984e498d70a4463549158be617d42a9891498db1e3431a8a5096ff1d4c5bf4c6b8292093c01283df017a19ac33486fb0d8a1ccc2ca83250bfe12ba59cc429167202da48ac831122931a600884ec98cf15542f94c658dfa1d52631c6c50639317e2fa85f308ee317a39ac6e90e693186148824f14e5317e418895493d313ec4f44c5d826e0c8261ec2c3187924c61248539064624c42f24c5b859220a262cc6db06cd315e11581de944f09cc5134c5586a213141b28ab713661c2438789250dd213c42c5837898a705d416b828298a30d2c1c44c4f81fa040c0868c4d808a190c3234c4b86ce1b74379464f89e613c40c6864f06cd31261f88390988f1064008841a981f14b46074c4587fe10044874c438de6125c3134623813a026c3114c4186aa1b4431c4c3f86b613a24c3ca13130e164a61ec2bd059a2dbc4064c3b986214fc61cc9190f36179261bc48f0c0130d62f289870b212f9e045847117ce2df2619c26b05ba0d02618c53f16752bfe0c18afe985f0d44616c4db0b721022615c291011604ec5264aa78a7209145534c29878a0f1c5e58b1306f91446288826c9823035409680fc9267118c4994c07925e179a600c47115c12f9e3cc870d0821177e1638ae081db1e64386840881cf223c60040b181da20cc07387cf052e17243c1891317ce16d405885df17fb022c20540b181da039c3e78297016220cc2e48783125e11c42f54be781da1f3c14b80b1106617243c1892f1296039a058c0ed0162039c5f38bfd0b96210a5fec2bd0f9e20cc4188c07101a2ff45bb883c981f131c59d4bfd852e17243c486fb0f0624bc3c089730a7209142f1859708c60f5441b84bf090e210c5fe8ad8980f0af44188b4c97cf03b46084bbd8b0a16b2076c0e701da301a28bcb090c0904d64b385c0820f041c08984ac81db02c40738135177a30a414b85c90f0624bc3c086b5110e218c3dc85d1185603b461682bd05ba179c40b83b3010a117c075852f0cda303c31440ed98560a5c2e48783125e1e3435287810d6a221c43187b90ba230b415e82dd0bce205c1d9845f0a5e19b43798be70a2e03b25f3c8870f722f9c45c40ed83a208d415980d701da18840b681f8985b22cc4448b7698570a5c45985c90f0624bc44485d10bca0af45bb4c299852222429c881705ba2d32614c889052e17243c1892f0ba2179415e82c7169a205a5dec135177a039a357c27909921aba613c5d112da179a612c27b07fa1aba611c21d042a06aa610c1070171307e10a86f09837131c26d4c198af213c260ac5b909e904d614b85c90f0624bc07385d1026a11c40734c13830a0a2253ac6f30992188209ac2c90bcd02c609a87cf052e20cc0738c13016229d441e8611106e210c5fbc46315c129d660a8539101a0b7460d40b1982a0a5c2e4878b0e6e1e0c489878d0c6a1a5c15e85e1183e20f43088837108629d441c80b10a860ebc406841103062442058c5e1105e20ac60c852f03e207d40d98025003e2fdc5b1848b016212b25fbc6f30e3a1b4c380835707d22fdc2084c1990720af460c4a758bc220bc415852b0a7a022c53a813d17b62d8c5a184b0983f0af460dc5310a7220e460cc9831019305614b85c90f0624bc4b68c14982704d43e7829701ce304c60d8c18983b05241934c1b88e220ca4acc24f12b130665708842982f08ec177831e982b284c4214c13826a304607382cf105104d60738135180f1f6c5c2cc070b8104d614b80e70ba204d45c288b30b921e0c4978bbd0c2222b44b686f897e32fc41564bbd852e17243c1892f0f1a245c3c08973110e218c3dc85d1109a0b0c5d98bb517fe17942f3862b07662ef4336844111720bb456c4bbd909a0b0c2e885c90f0624bc2f2878112e6142c5de88b8981f09e40e982b2981b1ab412c45458a8a302e1cb875e981317444b685e4980f1e0c4978b7d8ba22df2602c3fb081115ee2bd860298071f24439899098031ef4433899097ff09345fcc145064d2ef61768602826b039c09a8b85109a25b45de4be78f1a18d414b8bdb17f218aa5dec5d1052e17243c1892f0bca14e440b8531115e2ee616e8974972315bc3014b85852e17442e48783125e2df6164894a964b0f141e484a8949f0d1c1a18408925b29341ab8410912713245f346998a46178452784ea8cc72d245db89908aff224c43487bf1321039e331804b01ce1fba26ac2490fd9039e3e5880909aa039c14a857e81cf13543e588090b921e3448b80e70aff28843f844d58ff61f2c40484d5052a2df226ac7cb101217243c6891709aa183407387f089ab1f2c404880509aa1fc4307880b0ffe022c2bf813d08ca2aea2bfc5c90f161cdc2bf83e5028e12bc24787fc8aff17243c08973172a1e3431a87f7027a2e3c4a280bc89ab1f2c2e4878d122e039e5a8880a80ff15b4278404b89aa198c03f87e9116e210434c804b11e2216c14b85c901162fe42eb82970b921e0c489878d0d2e1e044b986b5114a228c43887c716ee0af416e882517822c94468892d067e08cc2bf80e6925b0b9c4e08605090e24b22bfc5d705e615fc0e8860302da0ab42bd85bd04f62e2448740e7852e17243c6863517b6189c073851784f22fc2073c2970b921e3431a8bdb0c4e) (ReplayFast.packedGroup 6 0x2c1267eccfd0b85369e2b98d449b4b24044e54da391b2239c29888ec9b43172c4f84d9f8a62138a6cec5f3078217d2564c02315911dee043877a9b37172468887829b3317243498a728edf15cc3b74b0380d62c0a481c90313ad365e2318b009b2b0d4468646a38a7e05cc3514d938c0a087c3004d91803e02ea3b4c04d0ed13446489892f1a21363e2a484e69b1b152c2f94d8b8c9619840504d89852617226c3c5570a922fba631c69118c5357e2af854d17dd312e01b80c68b1f0f142c7495181162542589c25116252dfe0f18b7e937f05cc4df4931859a24c25d0c34518952bee1a38ba08dbb118c2e585e70f2625cc61b871507f2123c21387990e1a10243ce873715f627c410f8a0f02220f2c00b84ad095201a431386dd06d20e9432286ff0ae60fa2152c343054928be5cc8a2e8e7b094c39e4b9f976e2e7a6a4c3431abd329e1e48ca6997f0f2c65f4623802e188a621c3c918852bf61e48afc9783176c5e0479787921e5a625c3c91895186e1a1861a998f17546634c45868e31125d0c0171741300e4538c028f0f0a4c3c3404b8332012a324c1410c912b461648ad0975b0a445d64bff85222ffa5efc29117bd316e3068a208f1f09e43c74c3d89fa35225e6cc3d18b52e8e2ea8ba286d7006c1b5477d8efa2f0e2a98bc2978f153c5e34ba5979a21725cecba51739361640a83a29b0720c41d14d8191420e8a6bfc8a90745312621a8c4880ff0fec1fe86290dc219b41b3807e92a311c44a84d7d889a128a37bc4c507f20d941a884f50dee103266accd50dc935ee041898e9af3077415d4d778aa617ca3a3c7470bd1247648e80b69aeb0b642fa4d738d8a0c924acc29112b135c61b28c8d8e2a2494646842a9adf0d442064c4b891e122c625499d89fa26726b6c5350472164a6b5c36109d524fe2a785f289d316e449f84e89ab7072c0ca825f1ab535a62b98b269acf022c52d499393262caa6b2c92f0bd1358e1f0814b096135862628aa49abf0d3c4874d5d891e27c42da84269ab700240e24d598b9618026abc7450e1a0d440458d0c9aab15b40ea85189aa70fe4238808b1559354617185f29a9f17a43cc870d0e8a30b2575c913125e2baa6a6c0951159305660a842a8e9b1d342c94d4b85de15f43014d49806a05fe0bf81cc98f7050c2328c7a9a8f0fe455940a9891e02a26a2c531130d34c600882868e23022c238871108152ace0458d3881670b6415c40ad82f60a02054c3f9015202cc0568d311565350e18b898a9a830b344eb4d3f857a1be2054c463015134f64568d3b87f234e62388aaa9a6f123c68c40a9895a1cbc39887151226283c05489da9a6b213412488169a67214c124881c99c714c46718d2a9a6331bc5074d2f888e037a696c2fd067134ae2988a1898f731ec2564d2988d6265a693c465132d31c628d85868eab11ac09e898a8dfb123c2b98a090eaa1d4437e87a718e210a2692c03d039900ee01d81cc9a470b6416f883f05da2162690c8ef091e230a68fc1490522293208fc11f01493476064800701991d762e585731426261c3c983150eb9346e23889da9a3311ac4c54c738b961be2593c365091e31cc2d985b9164d345e306899a92ab22844aa4a1d9142287268ac2c91085344e16282ae9a232ac42f14d0f8b9a14ac2f24d0d881a16e426d4cfb8b7633ec2e34d0b88b2122c2564d09830e070a53ac4c714e9341e2b984f295732ae44eb4d0586a211c43854cd788be335a681c0ef01ee12c2680c9dd0355245648a880c8c37186c67fc6cf06a933f64818a1299f7240426e42098d0a189a0f0c20d041215340f04cf984e2071267bc3f10b5d33d615e8a7c99e7018c032859699e330542134cef8c3e1a0c0c74ced93be2862675c08b150133a64b184f699cf001c1434ce58b9a14bc2f24ce38e8e284a4e8c92f1226118c4e88ab28cd724643354ce18292118c25649978c0a265c2564cdf8a5605bc4874cdd8172336e043861e99b302143104985963215cc4c24cd78b9e179a3a7c74f19ab244c2044cd385ce04ac19b4cd1849a052c1934caf8ae632ba37bc6f70e1d333e31a8c2a999b02541424ccb83062532664c4db0b66178a663c3ff092a15cc1b28b26998b0bbc17889909987149c661473d847e1cf44c88cc38b9a1792660c35d084132fe2bb856f1321262e4c585e6997b0c8448e80ba997704f44a14935926a0c8a65cc095151d32de0bd8a6c996b061c27b4c7b98f61cc2630c16b18c132ce3a38a649627008c1f18cab16261652658c57305de0634657cb1912de13da656c075013d32ae1b2837c952715cc5494a958ae62a52654c5b316032c042e04ca7891e12445184ca582d62622651c093050d32862b98986993f0b3418f4c9d87be12ba3b9cb190b6613c22c7c58f0ee6174c3014c9b962e2032648c5d3192132661fc8426992f24943714c9585de08fc1924b7b8a4a2dea649c5731632181c2e98796992317544c84c8f82860c92628c4df003a3142646c5b909e1322e2ea86008ee70f943b944e18b721382644c92509e1321e2d885a70452161a0cfc4c5033d32161b284f0990726341924c8187be165263fc5350b2531f623c85f498f7244c2054c79891e12a263bc2e3101931d615e874292e305244b8471b811e0a020cfc7170e3626f437486f709be0dec0cf84f498e713c43aa87510dfa)) (q (ReplayFast.packedGroup 6 0x1ede1e188a507a60f340da889d0382169c2d588a117ba184442588a91baa10c421a88890f6e0f4c1e681b5113a169c308884b0ff20a4c4548875859e30023dbc8750b960f4c1e681b5113a16ac1338815059a22643db894f1129375644688a51152172c4258dd50ff2099c40a82cd151e020c0498d3b1111376601880ce9bab212c1198293059e0f341e88ae113aa114c09584ba97bb0f0c1e983cd036a22740e085a70b562e3419a8616971b023c14243c387a60f340da889d0382169c2d588a10c1a182c42583c3171a0a4c6ea4b8d914207040da889d079a0f4c2d585a70c1a22a4425823317ba20c41608b8c97bb22840e081b5113a0f341e985ab0b4e183430583c31122212c1198bdd0fb205242e1878d122e0c9417382b9036a015451b85f697bb06d444e83cd07a616ac2d3860d0c160f0c6ec85f68787224411983c2971b0bb452ac6cb063d0f0e15e88a910960b6441882ed02860c8c3608973167a22320e0c8a1036a22741e683d314aa0f0c4528b8d0c1616b45ee8293052a1fe43ec81c112992f761e681b507a6227430585ad04660e741cf83991152170c3c6891717ba360c6edc2d90be52f761768bdc971b0f0c5c68b17114937661ce8399050a024c2414b8d914229542e0878d102a0b2c5c64dd591f21fe25c6c89d1142295440a8891171a225427d87f9052634161208a86971b22744508a5511222e3414982950ff21f6427f88750b821e0c4898a8f0106024c52d8888971b224452a83c3114a245c0a1839d00ae0e7c1cc832105ce22a41768d8305b22e32651c2d905092e360ef82b690c3060c56743c391422e3452a82cf061622741e187f909f613fc44a889910ea22a43db881502ea0a1c682809511111ede29f8d41120e1e6414a87450fb2299450c888902d6328a1e1c293061622742e18783125e179c45483c30e7311c444443c38526170c3c68917182e0c2c4838783125e179c1d984530f0225cc492889110c21edc1e18dd5049a1ce4178862b0e5a335c4c8850b1bb2126c3004dd98a1a142c295889509f221d464288988e731e0c49785e707661e044b988610f6e0f0c30286030e72142c57e4dd58526170c3c68917079a0f44193812b097610c452087d8971b2e344544db78f1a245c49d4cd38b861e0c4978ad0971b129452a85dd061a06d444e83cd07a6185c2d688a1171a08cc1678a86971b0a4c3fc84fb04ce225440a89038b820b344814a55914206d444e83cd07a6212c66987f909f613fc1388895113221d42d686110c1a22a444885c1114a1e0c48989bd125e37546eb888908c60d446db8a5482ef05dc5c64dd79baa02540564dd5857a0b744eb88149b9705d41404db78ec2272a669c8a11096372c66987d91b6e224444688a9091e17243c58737027a06d444e8cbb095a2294229860d05be17e26dbc89d079a06d41e986110b5a334c3ec8dcb1b6e374e53188a49b6f18442e38783125e1e3434b826b102a22a411983cd07a236dc29f889509f221d401281b302d607d4570845305060ccc25f4cd39b9606d444e83cd07a20f4c669861102ae16b425f826b1152114c40a8a63114a37461688ae099a7372c0da889d079a0f4c66985ad04d6205453188a5115222446dac2d11b69334e2e4878b0e6e1e044b988910b4a183445488a5111a334c6e7c2bd1b6b11ac5704cd38b9627c41738cd31b6a0cda6e5c89d14c622941858dcb0b4a1844454889108d617043c087830f1625cc497873715ea0af44468cd3891e27c466984ac9b970a5c3ec8a63114a0c2c0da889d079a0f4c2d6826b115220541688dcb112237362e08783125e31ca6e5c3cd07a2055c2e084bf0f06114c6034dc98f2a275a0dac89d073a148c45081b50ab22f1c40a88a51b7222a20e4c2cf142506d644a88a1036a148c1ce839f03921df444c81731505371e0b98cec839322544508523114a22644ec830b137a24bc50c816b039137166e084dc9b7f0b3c4834d57937a29925e1ca37057524261268322836b06d4450430b8b9622a20e4c909050506d63fc889d036a0e745e18d5f13b224bc2918c53181220c20dac7f9113a22840da81c9061622942f688f88617212c40a8523059a0c2c6ab4dbb848e26426abc5c1114133d665188888f0b129430b41c98a460e7c1cc860d114a15a44548cf503731e5450941b5839222741cf83cd07320f4c0da884b04e236ec2d78569037226da0dac89d0392228440a8523073a0e7c6ab88950dde361c27d82cd0f0a06d46df8295129a1f626abc39f0732134c2b48d570f0a37140da89529aaf148c27f81b910ea36f441882871152025404788890fb2355c14a86c516a137163c281b504660a1c520808f0fb1290614a8160839322740e4839f073229042b44dc3852a0c7a67cc4fb02fa33e2520c4fb148136fe2e2830b8f0624bc50988a8839322741ce839f0dde36f44e188990a46015c02a88a111520c2c6df828f10ea13fc0e4816b150537064de89d88393072401e80a49b7f13143db83c300ae0154185828f012e22341b285c10f021e0c38a8925191a26f42158a610af2286426d83ff0802057c6a44dbd85b223e26ddc4fb04e21e126dcc7951b6f0b445094db582ae11ac4484db38526241a6d8c111016d36be4058803100a201c2b985c315ae164a3b7c76f143136b649c86949b57020c6884da98a62) (ReplayFast.packedGroup 6 0x52c4ea4e25857a265416788b69b9f230c09b8e230526231445580931b9e0a12711ce251c4622d4049814313320a126fac5c9150e1e0412089731be938a61498d05102d38964618e13052622ac0498a87050a09041718818826f3894714813711da368616786dc826f123c05382931b121e0438a8dfb1bf2283c09b84651c2904de3c089731b4204dc4714e299c4a230c1498e279c4e2fdc4624e27859e2312712ce230286230c4cc8b8c9c470a4c2e287810f1a25cc48b8b8d057a0b8c16c8e219bea050c7054e1f8dba118c70ecad9062612b21a3c345068e219424784269c37192c330809e9c1b383440c4e178596341250dc017003610b209bc3c7068a0fe4247878312261e044b98a1b13e2181c2e985d50afa04dc1e3878b0e6e1e3448b83250616385c11d83650de1386658485c2826f04dc0a58c910c962e243308cac9c2f0c9418584af049a2d0a70ac78b0e6e2c9417887810e2a123c5408a0f095a32b40a5822b8cbe2d120cbc22b032d384e15e8b8c9c230b3c66b8ce51c1619b4097813f0c55381614282e305b2381440d4e0f850a0af41718e0b104d1be62e582cf0df138362478a0e9c170a4c120832697c723443c182cf08e22f8a571cae3050d382616c8b8c9c0f060440c4e0597ae20da701c7810b8138061268b449bff04bc09f862685b70b6c5a94dfd895a0c2c22a871c98bb0bc462e4dfb891e326258ac3c7162937e600b801b15ce1eea6dbcdb70b9137ce6f985f49bef231459e88409beb206459e880c9be717dc2ae86189be304dc2564999857a348c17182d9104620fc1208999167937be0c288d89317123c0a185cb08d60b3c4c54ded902e37ae58b88b695c7046c5714de98ffa1b743fd4de79b261bc43004de585da24ec3d0c7a11679378e48b831e951b05ac0d98241151937860c088229bbf0dec50680268413006410445518aa213aa6eec153029a01626ecc039019d157e411855f0a9a36022abc5570a9236026e9c2db0be510762a983a286bb0d7420e402d805a033a67bc0a300b133d601c8058983f142c60f4be3925e2bd25f0c4ff19ed2f0e2a784ea970b12041d14b77832a01625b0c481169b11e46bf4aa984662aa255ec3e909512a8e12789d4944f215c2a58be2936b26d44094a1f822202ea4e0c0971293061c454c2e7051d22962408b4a91431cb424f426f8962110424f405580aa09ba44cc0551699225602a8a26911b01545bb43a380aa0e8a444c05515451c8e02a8722909701544e0422780aa089a12ec05504b920c602a8a1e902b01544a442ff80aa0bfa02cc05500b11ce61a584208acf11e42408d80873f08cc0e643998bea11fc23b8d771b010c2e25683a7095d077e32f80a082c323b44118b6111cd015645080550b8103ce1a6840880af0b6c2fb40558e72015418588a502c21624079839f07322a1402b883105b217dc141817d0acd015e3c08973053e015a02ac7390f0225cc02a8057915220c4425816116f2226202ac055102a314c079405583c60c2c45282d900ae01541cf81df178519fe3428b448adf15bc33f47d987ca2f8239cc30b1ba51b860c38abc873b18a4370430b915203cc1ce873902fa33d4185884b01e61ce40be8a3310622e14450439d91421f641ce88890b821e0c489808b08e2276c44647398e7222526ebc0931bb11ce6185884b01e6058445085310b9617043c1892f1bae1ce42f14dd58a62365a5b7c79515e90e761ce889501e61fe60be8988873b2284185884b01e61e546eb430b859e0c2a079c0f30ff10c2e1cf839d07320c2c6c188a901e61fe40b08c53113220542b98a39849214e44c3430b9472225407987f902fa0a1c041830b012a222469d888c9473058418585310bca1e4c4b9889916f222a24fbc365084d224629b85ea81e703cc51c884b059e058451c884b049e03cc1858dd5112222842e189070f1a14e448b8815063e0b9c4fb883105da22a251cca3901e60c2c6ea8161114225ac16e88150a72241a51cc89101e60af451c8831058e2dbc40a4dd591420a5c3ec808f114203cc1858161050a0af4149884b05ba205429c8a2a9b5b14dc23985ea91230e744484c8f8a721792565c2cf12b128de14b85c887a3114c56540f781ee03bc25640f381e6374c425411f823e0a3a079c8a501e60b9c1cf839d073222a41768d8307a20ae4448c05501c50f461cf839d07320bb416c8d8281e72294450816101e61f641e6c13b0f0d0826104819281e72284448829302c2093c2e487870f1a1e0c48b8913063e0f342188889111a0fe407780f2879b04ac45083cd07a212ec446845308fa36b4444489191420a4c0b0824f112217243c68917191e224418681610b120e741cf839905ce22a430c82ed1b0628dc450829302c2093c15e8a86946f0ae402a8a370be936b60778a80980316d45b54bdd93322caa500c3f9091e31ea4f4cdad13b5227650085e282d313240b4419f86ca067c21347b7812e10b21e9c2d716dd0f0e0b5808313f107061668c3a836b05f44f44161914206d444e83cd07a607042d587b70fb2058414b82950ff209c44254161878622941e983cd036a22740e085a70b5622840b0889117ba20546da88a897bb09ac30b4161836a22741e683d3038216ac2d38611109622843db87d9046605840e083c3114a0f4c1e681b5113a169c30882cf1095)))) (q (q (q (ReplayFast.packedGroup 6 0x38e09080e2968f093c2b98b4706491df60478b808d5b152c3be431b8b960c6c1878d428637172c56c89970f4a0c6c603458f80d601342c786ad04ad004e009838c9c4f01942584e2599da272c1a98c0b9816151a5c2c4791709320e1278c831939388e07584089c43093409f8324993f0904165831e926f0b3c49b8af494f30b2c53c439d922e327a1b4c39d06d1327e1208c9e9c0b0d4c4d38e018766138a6fdc16b09bd37de0338e229b4b20741a888129a3317141a88da482830d444e5413782822a440a0813710ba202c4778093050a234c14982bd0b922a1c3c18241125e209c17182d711e22b444214141826e22e40478a8f0281300612489d4828304dc0a04be38dd21e22591c92512e613cc2d98b6a826f29a409b4ad3980210a24bac3650b821be43c045bf8caa16fa4a4cad309ed1ede15e89748df31c543db89488503093c5914137826e0a043ff8851119e0a4c37c8be311a2170c0498285057a0a1c3c1892f15ea114c4bd4be381261ffc1498e050d8a259c6c487fe8df30a4c5f188ac85030a0437c8854914b11e44524a7f822210a237cc28111c2023c09b86f90ffa123c53f8d19101129fe3fe848f19461fbc14385d705da050c4cb845308ca1fec4bdc01308411be614985c312f61e043c6878312e6245c4978a7f0df237da53fc285057a0b8c710497b8526170c651878d0f061e2c48b892f0e6e050c53f848f12f6250c7128e0b050a37d616b882494ff23141678e2685030a0442888cf011e1ffc14988bb14fe20dc2eb82ed0b922cb414987810f1a1e0c4b98917125e352c30286031c0a0c7c24a84990af223441268af508e6039a53fc7ff05261ef4433888f194623442e585c30f021e343c18973122e24bc6a58b2d120e2bd41d98e111036263e16b82849093305c6ff83211c020c9a140c28110b2212442780830126213423283f914fe1702424c28110b2211442481371bea20a44278dfb109a0a1c0b5818510a617043c189bd131e272a6fec30b11ea26426fdc48f0bae029c2e087810f061e2c38a89730e6e2e546fd8a0f186e13bc04b8579184a032404f812b1bfa19726fac28110b2328c142885b1ab30af46e64281850238c46ac8807012620fc4618b3d0f4a24bc1428e2915a223b26acc281012638c46fa82851c7a0af41498e331c5e20bc3d8882b1ab22102719c293057a38ca6face31050a384c1718df51c7b1fbc3fe8e3b9a4e2cf271cc241101938c614080931c6138ce4828e269c6338c44618ca31c6623b271bc4c5186138d61ad84f9070d38c66518e310ffa2024719c48f1a33172c68c4e31850a0af416b82930b921e343c1878b122e24bc39b8e27091e050c4a18e0b1049389e63988c49b430a4c2e18e071c4d0a060478280868f0b641414281868e0a0445a88ed1b42230a140c2810ff6221c3dc8863115622dc1498e251ab10a0614087fd10122cb436e4281852617141408e07891e25ea140c8c517ee0af41668e0705010d1e6518347100e0a144618e29828626621a3c285057a0b8c1a38e290ff50d1e6fa87ef0ffa175c17683469beb0a4c6fa4e2f9c322cf2716c1431c570b2c7054d598b96123c2e28ae10f021e343c5846708ae25cc48b87371a96356462e85791322052c1938e2380d612ba5e9c48b17a5325e64b837a9c3f17446534e1b8ec61602707c48f1c3d25264b98948994f1e542f34c7b8e6e1e2a5bbcd2311d925ee3c5873712f504de534813695ef382441949498e2a249421385b50b7218144a484f495df061c1474ac9941e2bbc2e24a1b96ee0a3a4e4c6031a9615e43cb45178a2e171209bc13711ca202c42e88d30f9223bc14985c90f1a1e0c3c58917125e1bac39b89c9117210cc0498285118e221415e83651592286c478814315a22a1c4a183210476329a50dc2bd05260b8c6828826939304dc0a0c80b11de217446982930b921e2c39b8783125e244c3c689170f92231c1fc814111e2050c1678ad11286248c1938213049a329a0a0c14308ca102c0418e0e826f04dc42c813710aa21443f88141109a10cc049884f108e0a1415e89c910520b646e6885a93932c9c2be848f06ca349c3d98849014e2e542e087810f161c543758427085a2b242008e1a828304dc42885c10f161cdc3c189130f0225cc38a87b3108a21240538465109e123c1fc8a0f095a12a42058409020e32b40a080e5074a19743308ba30e3a192c2e98d9291ff023c4bb48cb830a232243dc4c506a2272426f4137826e1ffc3de8867111e232c46782930b921e043c68783124a25cc48b892f143631ec46886170b96352c71188ad0866024c142828710f60af41b28af5142611cc2918e1110362f6447f8205152a13144668af709e1388e467829317c717243c6891718f62f8a6e7c47115e931ee0478e04943722ec09bc137100e04dc63d87fb01261ff4142848f057a349c59e87ef05b2286c4044d27826a1e9a63dc137080631ec40482cf1bd131ee09b814308ca1ff424783f9095a31ec397808312e60a1459e82d90fdd286e2e58a1a868f123c0a18d26826f04dc7118dcf091e0d1c47688b50b96024c68cc285057a286e0a18d18868f123c1498d890f021e343c5871512e6245c39b83471436389460b8c5d1c56024c14281431c16250c41282d71bed38ae14988b1116e221c6ac8ae10af2119c22b8991049a) (ReplayFast.packedGroup 6 0x260a287c0171b150dd629c859283bf118c398892f12da2bd20c8c5590b6102a60ef813703220dd4187850f052a23b405488c28a1f1fa43f384e188c62dba1bac6170a1e163c0a482950522227c43787c511da201c2e58463059a265c4988af50926239c3c9879f0f3a25cc48b87370c060c8c258856b046608dc12383d509c20dd42d7458f8a1e04dc3f487e708c60b345b7450f8b1e052414a8291113e21bc3e288ed0b96118c4cb848b0926194c287883e8ca7208c62988068b1f04dc3f487e708c60a4c18d848b0926050c3e584630b961f343d587d30fae314c3e7850f85862bd43c9879f0f3a25cc48b87370c06163c1914191826e077c53889370322078c11582cd17ee1b721bac4fb11b108ae47685c31c0e23120c8c2ed189a0524319822b0322208c629883e8323118c2e5814905de0bc40cc85c517ee251c3c0878d0f061e2c49289730c6a244c39b8b991c3a383c527877b1cba17fc0c88463173d06460a484b107522f4c489877b149e0bbc17885450a1a143c1ba80651ac602f405d80a10cba19843688cdb0d0e1b7c1ab836703210dd6489877b149e052417782f1168a1914323865f0d0a1bfc05083e9017629741bb837519b6064620484f10b7a0644329422b88ca08aa500c99709160f243c0878d0f061e2c4b9891712261cdc5278a0095b7244405e4a71826e077c5388c4d15b6202443a8806973f2f4c25884e10a7a14ac0328bd10de52b6e0a4863305de0bc4045846504560b3c639887513a21e6444f886f0d86199c398870d109233444ac8c2b14ba1b4c32f84e1173d08ae0a48633045623b2270c62b0e0e118c2e58bd3096213844c883e90a560d4472185e289c314f42708ada989b1fa443a87e694e304dc0ef8937989a05243198465126e29c44764c4d99aa1fa2500cdf11c81247648e832483bf280462688cf052a170c3c6891703be0b645a8883683bf28044678c4d052a170c3c689170276077c40d8e2b11f21ffa0efc8cf052a170c3c689170c6a022c3c189130f0225cc3de888f1be6114c3bd840b1562276c1fd81df150a1ffa0efc13b016e2f6c72482f103be2d12724c3250c0a08ec5d5872b8e56126a500c96b05b231340a4846514020a54691883f0bae34844cb4a01857a0b64232808b05c6392471382ed140220d2713c465011605247134e49829218cc411822b1245263616085d7029211947338249131a0c8c36086c30d8a1b244b98675122619a439b8b8f02061044725803f068639244a280170169389e71e8e2716cf1b2439b81491cce2d9a6b9c1490f2209343348d729c4f1b1436486690e6e389c05e4e67892637c44cb873112262ac25b3c4b117a61b0436186c512e6244c3348bcf1c7e02f42088ab1161a0d0c5b34e6591f2201a4d2c2cb064e269407e422b85e205242e2878d0f061e2c31a89130e6e1dec2b884ad0962123c04580b7017a0284032822a96cf0ddc724857a94e3052414a85c50f161cdc5e9878112e638fc3c189130f1a245c52784b114e20f745b34a7182920a542e2878b0e6e2f4c3c089731c7e1e0c489878d0c6a245c5278df1096229c404589b1161a02f41bb857a97a3197c5e84e6382fa2362270c3a507521382730c083182515ee1f487010dfe1c7432285d30af5397e120873e8c671f143198bce9cbb0bc40a482950b861e3448b8c950f161cdc3c189130c6a12b4258877b1576123c1f28b450cbe02844a280ba96cf0c941298b66845b08b42c34e1581160a4433386690cea244c362810308220c9c1908c1717fe0ec41208c4e989b04dc3f38c4d026e1f7c14987cb151e119472e8a850f9a23e415e827f028638543f282491cb30c8c09a86c49c2b020c63487e11c2a1f8a634c55509f631a270ac5c10f1a1e0c48b8679137a0c8c08181f31431313609b87df0fce313472c8e149cbb0bb46de87ce9cb3119404185c50f06244c72c4e15826e38541768ca30f9d385609b87df1c2a396e15e81431245385605687ca989b04dc3ef87e70b8a1e2c39b878312261e3433c89171c2a396c17382ed05e20bbc3e780b301a2119404187ab0fae10440a180fb1c5612c41d8805f1899396e70a81370fbe1f9c23285c50f06244c3c587370f1a245c3c0897314e22c76041840b0b6a18143d587d30fc627245868b1c9c2b04dc3ef87e70b8a396c23287e70fbe1eac70a87dc9cb704dc3f387df0b8a1e3448b8e5b0512060471e87cc9cb70af4171831f04821f324d0c2d91342328a72cc40b07f21f7255ec62b0f2e1c1c55e4e57843613ca72ac565169518fe31f87069c93180c72486049b7733946dd4e53827639462388936973f2e7c00080a1091e26cc18583569c9f1b4c1aa46a983e603e212bc6a904ad39361a984109c9711841ee84b096cf3254192812109262d9a724c493197d391e2b285f69c8339043014e458baa122c3024e01875a38023b9c573124a25cc3b94e318ab638c2721c79909c31d1438684e108111b76476882311860b3436e47598a6a0f7c3ac4df1892637c2720c3250b1f12c410a858e94e3052c192806b096126361248a71131a0c8a71fc3cb0792181a71ec1431c670b2c1904e318a960e8a678c36519e138be4e58854972f21c42e58b969c530adc07182ba9a87050c167832099ab050c235893698170ea46054b238ae62c8a603ccd506f1048665f8c910c05)) (q (ReplayFast.packedGroup 6 0x5ac4f08347050e1fb43f7808302e2150429685d7178230944874041834a0c6c47688ff0345008e1b283f90e2a25cc37c842b0c06352c24a8499013e15e432e86610cbe1c743258dff00820f6c1a68023141a1b9c03641a3962e208c4038b1d098a0d440b984df0e821d2449286eb11860d940d18d60834b0c6c33b80a914da069414e89fb1309267e1b688c109fe267a4c2c88111ce1e7621a803d09fe0fc41b6838e853b069418d894f0b961e7414e4657930a1e0a14ec1a50332172c33b88d9053a1acc4a5889f10de172c3c9879912e61d1456c860314ca15e429e8397092a230a0d2c6770636069453685cb173e195c3cec7951295195e2e5880712960fb6473888109f2332c41185cb0f261e7c3ce8973122e180c6a58579059e24242388ad90152239c44083f1086a227c3e285cb094a09041918b9b0c561c1c1f687c510de230c1b68afd070e150c021834b0cad2e7e2e5894b0cee172c3c9879f0f3225cc48b870d12ce2b643018d4b0b8215e443787c5100e230c5b3c2cf08e2242407941a5963a172c4a585cb0f261e7c3cc8973122e1d144b38ad90c06352c2bc8b670526230c14987c510de0b3c0d289090a7a2bf2484c13f1211069614987c510de131426d84dd06a60694191813f15fa230a5b3c5c1100d2c76400829311b129c62e088d894db172c58c87a5130b24bc4a543198a620c624a5c2cf12950c662e5875d0632261252ec24f06ca280424c8cb11391282e1a2834909e128061fc89f686371f8c50087e906361f2c52e87e5141606d43f04a0b81521f9c5008a5d0fca19dc3f4831b0f962a143e68a0b0faa0fc427f860b0b821e044b98a6d0a46169c2f9856b05b2180c2eb87ce94db1f9c2e08783137a244c3c08973098a0c6c3e587e9150a1f343eb87d30f5619dc26e84db02d605c41a98931050e175c61280830c0618845e085790de5282e1a885c10f021e0c35a8913137a272c532816b03ea07a44988287140e020c5054a5d8fce0c6c3e587e9150a1f3433b8a5d0fc205f44988d27165529761248535130a1dbc2eb816b126128063f389fb859e274a4f1c03513c5274e2e5895293a3116c2f340f387f203cc57e49c986ca15cc66385950b2613c41d483e3099626424cbc97506ca17fc67485c0923714e465046778cee0bb448d8997107e05ec14987ee932f003c65188ed052605ec404498d8f9e1fa40078ca2923719dc176894d1235260e1b28ae718ca13da4a3c173126f14d43b7491b8f9e0d1c3f446b182f6201a33bc5cb0cee0c3c18a82f105de246c49b895302d6201c14e87c5113e05f435888d9128e192a4a9c471194d251e01f89fa926f172c187829308e2179c3cc874511c238dc6f7491b929a172c33b830f08e2179c3cc8745123605ac18d87cb02fa1f8429f8a190fc5246e18785cb0cee11c42f387990e1a1e7c33c8a6d0fae1eac187831705e20bbc176810301fa00fc32386710816112622483fd01bd19de176867712d61a1e33e8c77108119f616c8df48cef0bb44b5857b05da19dc41f880d05261fbc0ba894c8cef172c18782d708e2208c149881907f22aac0418633826a0a1a2bdc7cf05ae1f3209ac17b03021fb2054c0a912d60c3409b87df0af618cc09a881b04561b144b385c5119d18ce15e82ed106e0b6446885cb08e2022c2f387990e1a276c45d413585ae04d417688368af71f7c14a88ce845704ec71941df828a191a09ac2e31ca62342054c1df01520c3409b822b026a0524343857b123624dc319867d015118ce041813502920c3409b80a903be08ac343857b0c66389c23289470cee17124a3c13504560c3409b80a903be1a1c2bd8e27123624ce4038a851045246e0a4863302d623b42e289230f1a0af448b832503d624440a484650cef1e0c4898ab1140115ee0a4816b0dba0a54498886f0f8a227c40385d7150a0a1c141882301060af42328e67132e122c4c688e718d223640b8867706461b0436186c912e619d448987370206359c258804300be15ea33bc237048e191c48d861f0cee1c343bd4687826a052411581df01520c3409b831b12661a1c49bc2bd05c6248c71388228d0f02a41158135061a04dc18d816b0512020c2328d73029218cc34380bd0cca199c3348a4512e6244c399878b1562104425884ad0b860d0c58689c911c124ce0a488ed0b8a1e3448b863512e2069c04580bc826b0c3409b822b03be24cc05487cb0fce1fa40b58347151e2a143e68753028639642328143010607b408181350ced24ce18681370fce08ac054816b0636396c14485c50f161cdc3c189130f1a245c3c0897308ca388458e4617950a1f32115c1df01520c3409b82ed02d6185c498822b0f9e20fc3f7884102921714542878d050e0a0c40689170cf2020c15e832703da274a115c931068e08aa498c6dd068e1f3c14a883e8dbb1fa414a88ec8c2f0bb40b5831b0c2e1f3c41f8841029217143c6828313c2245c15e8e0b1019185e0b583471b4223b218dc29105261f9a0efc0a902d60c6c0ef86168d0f35cc0d38b6712e1077e2e581de8637185c14a84631a420c6a30bc30d026e185c3f3465392260af448884108c2f118c1678b6e83bf077c4a9893283bf052423185cb05de0bc40ef8287050615c467084b101060af424789d115561b0c33383fd183a2974035850e81530c34054458f85ae) (ReplayFast.packedGroup 6 0x4bc09f8c17192226445b5849511890a060ef80af0b960a041c388e6850315cc0578281100e1ac42e187ed0f02163c4b98b790fdd0a062b985cb015e1ac414083878cae170a140c8230b1e0b3c140883e83bf0e1c2bf80af0152129440487c710e2228c47688db11d2093c2e185730f021e343c18789124a25cc34b89130df62c445af85950b2606340c583a90ede1754379871d17e618840ef8bf513251dbe1d48b9f16d60bc44c984d917e60fec22084088aff02bc2bf8c348ec311b429e85e28aff0b3c2e580af18ca23644008907062e2b8455185270a6e0bbc178845b028a15fa1c3c503015e02a43b7880911da236c47487e9049e170c2b989470f021e0c3c4892512e6244c4de86fb16f2165442083d50cfa2314549836307f22a544418435070e0d2c4e5876108191dbe057876e98cb15cc6a2824f02bd1dbe61a8875100e2364127876e986b21d4473467f8276022c48e423f9bf60a1a0efc13303bd057e2b985310b96284c6718da7186a1e4c129823f078a24944b98b110c0600640af867e98ab1a140c747a986021ea2626ca690fc925be17189a88d2b2c644b78a948c7f05cc12082ed0a6a1bd436186c50d8e1a8434886fb0efe08040d98597075600a431f83e68d1f156c1d1468d85da175c1a88025015e02a4252824102e61cfc346868f0d2a1a4448989bd0dd61b144fc84e306fe0c745c98cdb0a82051438083ea883b10744094c3982760c925f5c2e310252f7616c85f30bea36742a58bc988ee0e8a5bbc2e3060d1bb637687a906f6109456c4b738482245c31a869717fe2fec323862319b91d7609d808b0eba252a590cbfb17912a7609d84711c2a30aa544c3430692136a51cc0250361278e396849a9327093c5b981b3031a252600f8025151124de00d8015003225240d8493585ae2e323b7c5311b4e31d43b7475d953a02da0e0c4c503811ac61668a388cff19fc0c74317849e2c82057c0a900720a4414a80af11020c5c403875d0d611dd62d785b10a96161a3aec01107e213fc01a86e986da0e2a18bc039052a0c5c3ae88e6815f00e414a8291100e0c5c3ba88e7036a2364045835111c2230c1b28a570e121c3c38a86e915ce02bc1bd4775852a0a444038a85104617741248937050a0a1c15e8b7702d605f446c813b126a1dd249bc2950522201c54288230492177405380831186238462a88d902fa24c409d83188ebb0a444038a85104609242ee80a711c204ec18c893102d605f449b88d886330bb41608bdc862f00e414a8291100e029c36e85cb062e01060be828701060104461431786320c5a395c4ff112a00ec0ca81c4807713fc44a803b00b11ac63588286862f00e414a831711ce0a44403888109fe278c01c80a70dba0a5441182cd0072029c36e82950b96351c461431980720a5447080a70dba00e414a88d90522201c1a88beb1046314c5f3883e862f00e405386dd052a02a4252831911c20a54148880702fa0a1c041896d0b96227c3e2875d0bca1e4c3cf879912e619e43868b7916322dac6a5883f05e20c5c629882308e203f408189db088e00fc395475d8b96264a18cc039052a162405386dd11b2368c4708319061e1d724c9c5391046163c41f894b05da264a5fbc351098a1adc4de8bf7055914662bc85189833136c68685bb0b72388c1574bf794ca07a426f43d987b22bf25f5cd410a7e32ca4f9c037019d19761248c7e8637126424a83f90e3a2bf432e8a0d195a27cc3724039863629a401c8beb0526200a5f5c03911c12f4621a88150192033c0518cf4927b244c4de83f913661024041808908de11741438a751bf5242653488ff127a201c46c88ed162e208c0b9824105960d4444f87c510de230c1fc8bd109be303c27185bb0b6615040478ca3107e2f4c38487130d6a25cc48b8a070c061814484821915f92f4e1a884df13f21024044845d14e92f463a58749122e24e4191840d01e2102249ecbd10b96230c49e897697a3172c46c835111860fe41e8493d810601021e8c47101da252a0d2c009019d068e1a885311872367a020c2cf1a7500e618d867701520c340d2804103460a4c1e88a690fea20241b68a1d0fde00e42eb8b9f100900e621a860b0aaa0fc427c8c87127a0e3c2d885a70072161413b4b9f9a4e2c621e8ca6907a12c7616c83470bee05ac2918a1894db11bc1a98408813f0b2c09f809e87a302a40d182930fea202458e84350ffa29b42e085d70f061fbc48989bd05b20d1c651816b010628641e88ab094db1fdc3d687f507f217043c0878312e6244c3018605163215e42438495100a182c1f884b908a6276c204808301120d4c65182a50fdd068e4768a69110223fc0d14a1d830a0d1a0d1cb171046201c12082cb086a2c742628173128e239c1f8822307b60db40d143db8c16175c41f82d9053b17d42f984771439088e30584b9098211fc23b88151b0228742c285ad044614820d1c3f10c1610d424386050f521e9448b8697137a0c8c09589ef09be11dc1a584a30712028c093801d051e061c0d64041863629a4020409f848e0c8a036c8d906a2131444f886f07f20d94047828702d6137c43d874108de11744928c190e3901060d2867700820a4c40487fd0b821e043c1806d1002244c1b28773100a15544bb8083136606145f5406d937a244c3fb87f30f5a13141a889cb14ca))) (q (q (ReplayFast.packedGroup 6 0x38414a85c50f06244c0458bb70f1a18d409d8bcf122e325431f82d90f0225cc14085890fee1ff440189db0ae6114c22e85f70d62148c5b58daf04a617f21c3c175159d0c4e05788c301c218fc140880706262a144118249027619fc19286c1124a25cc47085731656181c41f8425068e2a4c731431385da36f441f428181c20a041e688e10502230c0708291049e04ec0458325123a2d1c36084250ee50a0617680e105220c4c41f87b11076170c140878d057a0e1a189c2e70c7e0b6405980d101520384148824f06260e6426984b70b8a1e043c687830f121c5431a89130df637e45e58281117e0fe47308bdf081a2e245c38b448503093c07082910b8a1e2437d8bcb0f1a1a5c31a8781124a0bbc17880a9094a15cc50585930b2a0a041d483c5192205ac4888bde896f18fc0708291049e23842b9813b096e022c2fb845308fe11dc4d28d81160e208a25bc24f0a46158c2c988230eee0b2c1c3439986260664070836d05de0bc4148824f0b12140c1cc88e1112e22fc46a85c50f021e343c187890e2a18d448986fb16be022c1fc829117be2e243b78b15084d0e6631f82ef05e202a425280e10522093c2b98937073217143c0878d0f12249431a86fb14162f2c2c9859505020ea4648808b17bd0e6616c88d91102251c4118399131e0044003838b096e0e32189c1990c7e0b64070824f0b120dbc2838ae313d61d5c0b58bd30f8a0c4c470475796b60a22189c57301c2093c0128c2905de0bc4148886f1186208c3ab8b1316e618d434b864706262fec66d8a4c95c703841488ae316b22382571c0e1004a0a445718b598b8a333c3c64ae39186236454a836506a2325a31fc5890afd0aee16c813f007e18fc041828902d61dfc0fc8523039e17dc15d845301a203fa31fc10301f2114c06885f70576148c5ac412186a6269a077ce13063d03860908a690b1215fc0778c4b01c202bc31f8a550b122b8c2bf4c4b962e1d4a571c24f04921fb4484c13513c118fe40380af0b1203bc41f82c101c2048405484a50afe242422588ff0c7e2362090cae30f9e0b043f3858901c215fc05785c302421e341278de295c71624077407f87f201fa4a4c23715c50f161e28948802b0f1400a4bc9848a251a551c29315452c962948bc8957b2c9455e4ae3859a36ea4c9c5711bf9252614889928247048c5714015802a25224dac60b136930d63058bdc98170f146054a75869229d25e9c2971b312f262ec8d5481630664058429d8c160a7258ac01b16292b4e0a98c4a93930b746e5498d8aba357a3ebc5551b0d03be2bf80e101de38242bf4617826a0d1a225cb17104503be07787cb02420b2c30b41218f9602bc3f385c30f1a245c18f82490c2d03be05787e70b861e2437d878312261e3448b878112e60a7c054824f1c42327c18f83250af61f34077812f024211dc22581dd1c5104863eb87d30f5617dc29185650aa6164c2cb83a30aee10fc586812081c330d417882ef05da15fc05780a9094a03844c6882f10561ec4542880d0ea620d441d82490b8a27543c08789027e249437d89c8931b0bb4534898c9393191437f857313920ede2c9859507520f9a070cc3505da15fc05780e10fde170c3c68917076e04fc7158c9a876f02bc2e187890df61e0c489878d122e0bb441a824f0f6220ac41782f105de2d141db808314ba0a1415e8326876f1ec4415882f076e326a52ec65f0c76170c3c686970f021c5452e40e1986a15fc70480e094bb02240788cad0c42269c5738bfb06e600a21dbc3f915022e2422e8cbf132214a42c940e185ce02a43e582d90166319418982cb0f9a2c1c0ed83b700b6112c2fb85650746038402c444b88fe2f221dbc2e7015e170c3c486fb0f0626f4489878d0d2e19e43c08973124a1c544b380b301a2093c3eb87ab05e20bbc05484a5168a29743428b2105b21f5c3e987ab08960edc1fc89db1712114c22e85f7197e2b4a225c63b0fae1f4c3d5808301120a2443080290c4205ac3f08893080a14cc5e943b78c961ca42fe8bbb0c02112c65f846f161a03ec1db859698cb02bc3e585c30f121bec3c689170f02249438a824f064e04fc52e87e288970fec22e844a931b17744c6834694bb1f5c3d582f105de191437f824f0fa602a425285730b2616541d48c9107ce29743ee4c358afe2ea43f34bab827e0c9a2fec5b50bf92ea66918b8c95a7148c2c945fd971232422bfc57f11c615fc47481df0bfa23b405785c50f0225cc45187c70ae62e7c30385d50d622312370c13b011602da2fec8ed015e17143c08973124a1c5445187c711c615cc46285fd0c021254358c3f90b8a1e0c4898781124a04ec0458a491712026c2128ab509e1077e0ef857f14d21fa22fec57305ce16cc2fe84f30dc22b4a2bfc6b10afd1dbe5d58ba90cc51ac605786b11ca61ac40ef80af10ea0bb42e580af107e04ec167894b0f3e245c193824918a6208a358c1df0b9602bc4a5879912ce170c53487e6870f245c4ac41df870e077c4714657950223122bfc9fb11cd0e1e2e581df015e0e1c47042818ae6093c2e287890df6164c2ca83a90f1a1a5c31a89170f0225cc5cf8d4b05e225244c9816b12b20af41898ada83bf077c057828110121f1c43888a311da23a412785c50ae61e043c6878912e6245c37d8b790b2a164c42083a90b1e209471585290596) (ReplayFast.packedGroup 6 0x201c46182d9053a17dc4738523049e238454a85730e991a3640388d911021f144378041004622d407080a911ce182c14e8bdd057a0b8c41f868d1045104e16c8ca3082617d2372c2cb03510f1617187a283530904631873e82cf284c57a83b30882307a075c7f9116901061e280eb008222d41e287f901d5010647685cb008223b2075c8ed035220fc44088071186008c16182ed004a0a442e5889f0f8a21bc09d8a6b197a1b0436186c501361ad44b9892f0cd22b6430180bd092a172c5098af50766142c075866d05620abc0b386288d63150c297866c8353201c35883c50dc6208c47682cf03511b8e04a88608353090444080231186009414888ed113e1f14437813b159a0c9c04d86c30d8a1a8449786690d2202f45098af519ca335c2a180f50cda18a40b681a902c607e2358c881004622d44768807113e1f141678a9c87a3116c1fd8aaa879b02bc33243c591da0f14467898b11850f1646c83c5107e0f341e888b5061a19fc172896a8cff05d44c443d191da2204011835117cd0f161e688d907a2066447685cb1102227c43788c318a6208c29f8d410f261e6449289730e8a2b64301849511c213146a58d61143215e426d8171069e0f121e8c8ed11020f444614665997222d21e8c8e1098a0d9462988231a821e4c49283d10df10f3640388e11102236401188c3004a1294476889f0f8a21bc1e683650cfe1ac433286c10dc60dec1be834f02760a4405d8325013a08ec126867c8d63230c44088ed11b2129433f897315b212542628365124a13c42bc8d610316227c3e2802302760b3c0128291064232f448b809b1a921bb233fc8c306ca1f1443783cd0046009444f82f105de19fc36086e306f60df41a7867d059e2ffa33fc365098a1c544928d6109e2062c2ff8579084e0ffc2008d4906f61b944de84db0a7a311233ec6450dfe0faa32fc4cb09e118fe01286690dce347c6bd837a8bfb12bc39a837c879b0d942e5824f19620f34549422b8bfe08aa28ec53d1989135629f8ab8896f0244660444b8c162fa21f6c24d175500ce27c803306be31221e8c5ff09e10f362b985cb124a1d443b687a70b2616545b585270a6e0f8c57e43c598aa1bca016c091005907061718b808047008c0e087e7116a2a4440341c180460c340e087e7116a23b40498287078a04dc23e897a878b10c409b439d8f9e025465141c191c2172c01187e7116a024c1438929104607046f7434993f6238a140c78d0b89077e011822303be0a0218dc7fd10f200f44cf428193f629a440441df83be0af416782cb0efa20920efc281015e17143c68917182e1e0c4898781124a077c2db85b30bae172c5cb801b1082228c424858f104a090464f8e2b05e204fc64888c508de29744ed41df850202bc2e2878d122e305c3c1892f0f0225cc5cc894b0f8e21240ef8ccb1049077e05785c50f0624bc4a587c710e21e044b98b9912261e3448b892503be02a41208c9f1c560bc4095813f118a0fe452e8b8913b6114c22e8991099615e430084f1090e0d9418d401b8036006427a4281815e17143c68917073a175c2e588410f8e228c46d88490c760a041a4439d815e17143c1892f137a1e3448b878112e603845cc894b10e21f1c46d8849098a18ec140834910820bb461286030c4215e4357816f07f638921a4c8250cfa1df218dcb0b11050a062e28783137a1e3434b891702e609047158141036604fc0144223804627ec3f4406d8d161daa011c281069220fc1ce844b189623842eb87e701c2239c05488c3004626140da806d0c0a1c64500406d91b20d441b283f90bae227c43787c50fce126403686c10d861ad438a8973122626f460c8ae71a9610241d9852d063501b644f87c5015e0c7c04f823700da191a011c5d70fce038447380a9015e201c37a86c112e61814243802311020fc421a8222804702bc40386f50d861b0412088c30bae1f9c44f886f0f8a23fc46c802304f62fda1cec8c311da0d2441f85d7050223843f3886f0f8a02a405780e11ca2252c1e2813f0f261e7c3cc880712e6245c38687450c0618146a5857916ce2bf41f688d9098a0d4c1ccc53d09b50d2607088e701520d2447682d905390d2614087e70b9602a405780e111860e644a583c50f3e0e7440342818cee1f9c5d488ed0b96252c3cf89170f261c5416788c3113e1f1407080a905e223841e2880710920a0432f8348878b0fe44c283d106a2253c46c42818b96252c3cf8917059e227c3e2828110910e6641182d71bc21c6a1a4c3f91a7232b421442818b9617fc4a58793124a0b3c1fc886f0f8a34e40448621099a062c27942538276256426a832681c3094c18980e1052a17143c68917050218fc09d8b510fde2a14406875314a50c461a1834909be21a2129c0e106260a542e2878d011604ec3c189bd1226245c31f830d06220c941248253150a0e6440c845313b50e6616c8a85103e0a0c58e817d1a65094e0708313052a17143c686350dc20a043fe809d04a50c460708313052a17143c686350dc2025c09d808b0c7e0b6433c82e705e202cc15b80d104a60f1418880fd08a60e642fb43c585e2094c31f82d905ce0adc0708313052a17143c686350dc2025c045813b0f06244c48b80a9064e0b2c1e285f708a611fc23b89db0746077440c43c585b20adc1ccc51d150a315c14742538626)) (q (ReplayFast.packedGroup 6 0x57c0908a691001048601185c50f1a245c64f8b17103903c618b82bb004600e40af81a90b8a0d2401c83c30f161bac3c689170f0225cc3c1860b004638fc01c80e106d60c7c1908233025604fc09780f107b60f144f7843507e208dc229847709822bc424384ff0c0a1eb43f9831b024232421edca690fe90dae1658617189503c60118e3f137a244c01c80f10f760dac48483da86d704bc09f8351047e08dc6ff836b0c76377a078c35114ae03c44d343c38f1a245c64f860b0f0225cc07083c3078a0af42fa847f08ee17cc183854b1b090f0e3c089730f1a245c3c189bd193e244c1ae83c30f5e0f6a1e1c2e313c20f0c14243db86a238fc408893d10310f161f884350c160c7c1908233025627bc2608477090e181c2b586ad0b590d765f589b48693057c011803905760c5c2e2878d122e00e40708349193e29a44024349962e208218bc2bb02be06a43f080e10fca182c0118039186a2ddc3e787cd0bae0afc2e187810f1a1e0c4b98917137a180c18f8bd70ad608cc3e587e3047e2f843ea423f94ca07bc0a0415f85da057c11f8af70fb508fe0af82ed03520c5c01180391c1220d42e28783122626f41a4823f10710d2601185c50f06244c3c689171c12312c070883d0c160fc421a834908a611fc23b89db1b06020c2a58bd100a6161425185ad098208cc545434981c2382441e80230c160f144f7880d025638ac3ce87ee847f1ec4417882d11f60d4452b846f08ba020c0448a75047d0c5e070815f061f0bb40d487cf186a1f920efc2cf15e9057e0af81a9861a04dc05487da82bf057c01181a911b621d445741a983520b3c45b81df11c506a60af81a905da0aec3ed8833126a205a15dc02303be0d220d4c0230352008c0ef85c50f0624bc6a088e2835322dc0b0c5cb0a7e241a0afc023052619dc18787db0ff622bc45b88ab116213140af88b30f3a21dc1b289750b8217fc020cc890f01008e4b5804102c206a401182bb057a0c5c2aa831389f227fa15dc47d085e23ca011c8d9062605840d48023104602540e0402387b6008c46740eb812a0d72011c2cb0b12008c09d8161113e21bc020836f1186123c0758de5107e0b6447c8807048205cc19386c10d861b244b986750d421cdc15d84af1a160c2c25683e908a61c040eb871d0a46174c0fd85150c010f6e0b081a9061a18641ed882305c617d46bb856687b70b2c4b58317919e239c0b08317004604ec46181611a460b6419187a1107d0c5e127824912650c4e0208161035210bc23e829d812a33020ebc2d90bed06a645a80e111ce05840eb82bd0351075e45a81d7015e038447381610082008c09d808b06421b0436186c50cd202dc054891312e6022c44f87c506de0f6c14e88c30c060b641fc89db1366026c41f8b8908ba0a942bc88e083af058445a80e111ce348c0d4c29d0151058647680230352233c0a485cb1186123c694831302c20bb441f86e3104606a446780411186123c0b088ed059e008c0a4846b12861cc449785eb0a4614e447384f9079906a64768161059e010418985cb004606a40eb8807052217f4473831711c117f6217863e83af23b40b082cf00820c4c21780230bfa208c09d81a9100e0a4412083270d8e1bec0eb88e70c7f0fc4268c36d1c69075e29c896111c106a627e817d187d058646c816110460c4c0d4867f100d06a647681a90626058441185fd0c7e20fc161868d0b96008c5a886c10d861ad44b9892f0c062bd466b8d0f08e6075c437889f0de61f14378821905620ab406b84d083af23b4161802316a21b0c4978af508e621bc44f8d0f19ae0e5c34e86f30da626f436089730d6a0c4c20185cb0f8a01041b781d68d1b093c51f83088c7f0c4c0b0843d104517f6176883f087b02544c7416191da0b344eb879f122e06a4189802302c20b344ad41a9804606a418943cd830a2cc2189c8b511da230c1fc80230b960b3c55943098b962a6a0ebcd4b098a0d5426f816f03ae2fc2172c1e305c909762eb80d50926281468941a98522058665c880681d7008c14883cd100d010607581a9107e230c0208de5119d0106020816104ba0a744738313116a11f41848b5310450c2612e81a9107e0afc1848e6484bb008c020813b05c6208c15e80eb035220fc2eb82ed02c20c8436089730612201c0da825d11cd0c260d4883f05da008c09d80eb06421b044b986c50d2219a402081611102230c3e2886f004a09046158bfb197a22d404d847d000a1a24184844b11cd0c262eb8b19171e2c82075c16100460a4405780eb100d097658c88e08353010450e816182c232e40d4883f05da23644408023118622d4057808b14ae1c4c48b8a6a835301046de8161804606a446788070522230c0b08de5107d058640381a9119e0104011814911862664440868d091e1a5447380a7087a236401282910bba18fc372882302c215742b3848f1102201c01288e10a0a0d9459385fd0ad60f542d58b070612097231fc8c305e20bbc40380230292123c44080250f8a21bc4708365164e18fc2fe85790e660f844c94695804605244038291110201046358c9d1906020c39d8d2305121a5c63041a980821a344408023100e236423e86e7107e0bb434a860b053a0af40128291078a208c09d81a88d2b1b9c41f85d705da236444088c311ce1a5447046e780821a3423e88d91102) (q (ReplayFast.packedGroup 6 0xc1e0a48295059e11ac3658ae1183a084c183878d0f061e2c31a892f0e6e2f3c5688cbb096215c408a806b146114762e18783125e1e3448b85cb059e0fb466b851d120d18fe29f8a3c8c47214c40781730fe1185e6878ce51039046608c80a48bfb17f43f882970fa117f614a82930f9516160be84fb0399159e0aa8ddd026d04260848a1e8acb15946b0434987961da42c042238a6222ba0bcc1791785019e4068a850fdd01764b680670446017213bc5c70f06244c4de834880bb09dc09d805c8acb258c2e344cf8116346a20ec8130aca107224ec3f3149510364d7840c88972404532405d80ba248a224c4611c990fbe5e386ef0a96235a1a4c3511b2a279c20842a9956a13cc28a8654854f05bc30f41cf82261272088c149124503ce1278a5480bb017403381cf099e23c202ec06711de0a540e788f10276159c16c82e31086209c1748c0111d601742298465178a2fa42f888dd052a11241fc808b022204ec03381cf11e2229c2e28a4107de1e343c18635137a02f407988e480bb0ba414a844907f2022c088813b00ce21cc45387c913b61c2438986350cf21b8405e844b02060aa406c82a700ba010c1a4826c8acf022c09d844900ce23bc14a83f9039e23c42c285670b8a0fbc3c1880b12262a1459a882718022f122b3c067039e23c422482950ace17d22c2c5f70acf114c54044cf85822684421444b8276022c07e444980ce231a1f7caa311d6157455f43db8116119454043c587f6102a1e1c17303550ed60b6818b0f1d0e7e59b878282230454088436b821236c21aeca5718de28021a4c991099e188a088c10902222ce2114c88b04510c6e02980a4839f073c13b82950b92019c3c1892f16fa210a183c2950b910aee14a8ce512922fe44c8427780ce23ba0e7c1cf00ce229a0e7c2cf0276073a114c8650f7626420e7c067039e088e14a88ee839f11c40458229053e019c10982230222073a114c3270d86244c4978ab11295088e3ae85b512a1073e238808b05f61aec0e78667179e02f4031864a839f24bc06f89130bce17ac5758a4f0b9a0ebc31241a98a62136a090c46d1121037e2e789d080cf25b401182950b8a1e3448b892b00ce037c176884100460a5443a40df853e037a070ca7509bd037e033896d00460a542e28783137a244c3c686790c6a245c070813b011621d43708321064e2f3c05e88a3012e0b9c17882ef00c62d1432586d30ce6048406f8257051e238c46281871366265c079835681bf008c14a85c50f1a19e43c1891312da04ec045891706420bc431a8bcf00ce21d445182ef064e02f4031864b0ce604843708e0b01bd04862378b89089203f206fc6450c82192c3398c4f008a117407c807d01bd02a613c81d3140d019e0548067033225b401182950b8a1e0c4de878d0c6a245c070813b01162d441908327179e02f441e882f05e20bbc03181b504ae20e441d80f380c608fc4a240a99b7a019e4b68023052a17143c6891701520384079806700460a5409d8b51064e38e43f7406780460a541718b5100cd03ce07982d912da008c14a85c50f1a19e448b80a901c204ec045832105ce02cc06880fd08a617d430588211c162012079c2d912da008c14a85c50f1a19e448b80a901c2078c18387c3113620145ff8c170276022c19082e705e202cc32380d10c8603e407e83b50089019e183883c8073048453a84df19be136a019c15f004600e407080ef09a60aec03380330b861e043c687830d6a245c48980f3063e0c8464f8233173a208417181830416073c2c7883d0bae281c15885bd01d2039420540f385da382441e4033804600e42e281a901de0aec019860b12de088c114806700721e043c6878312e6245c4898c1707da327c1ae831b0bae180c30287af1022207c2bc881904ee03ca18dcc7718bd088e011803900ce03bc15d81a90c1608a417682f105de20bc3d8882b18be20d4171880d048229e409f8dff044609de229844a845306a407782290575088e52e8a808067019c15d815f01c203bc0d48033044620f417680230072038413b830f8d96327a13bcb291041019e07782bb004600e4070806710da1f0c40285c50f021e343c18973122e244c0be8a85143a208441e82ed0bae0c7c3028603013e08dc46f857911820a1c1fc8afd01062e22102c0310399019e10282bb004600e407781a90aaa182c18d8229036a1eb43f987ef0fea0bb42eb85c50f021e343c18973122e244c3028603063e0c842b582150466019c2d683ef17061424225845301e61ff2114c60b0aaa376a102c2bb02be00e407080ef035208144028223107a0bb401e84fd004617143c6891702fa0e7c18f422381de287415d4205886a0c342aa860b07e213e42d385b118ce139c1148205036a09fc13b88151bb1057e07080ef03521f940af82bd0446155430585f284470b3c3f4415f81c21f9401180390352088c0af830f0f9617143c68917063e09045bb87cc863711dc225430f844603bc07081b50fc9057e11180e1061d03be07887db01de057a18bc023049229520afca690ff503be01180f1115e218c3dc88870fb6057c0d482930b861e3448b8c9f102e0c5c45b82e30636093c077431b860e22ca18bc0230526170c3c689171c421e0c49785cb059e241c6878321182e335c29e812f1321048622d8c0481e300e415d831701e2) (ReplayFast.packedGroup 6 0x207c2e580ad0b8a1e0c49785e3081e207c467813703c21ffc2e2878312261e04492847101ce078c44788670f7a1f7c04584cf08220ebc36d8bd9153d1b6e489840b0b720f14208892f0d2a0d443ad871d03161b6c5d34837915a233c40f89ab026e11c4073892f0cee2df4041898f106d207e0f087ff119e0a5c14987df081f214404786e101cd078646781e1081d03066ee819501822712207c13701ce21441678175131222b42e084710f06329c33b85d101062b3c41b41e19006039a0d4c351081e16e40d4406f80de078240dc26505ba0ce2401c2dd11f11fde08b82b888b713fc69240e7815a1fdc3ef80e710a2233c09b82951036200c22d883b119214fc5338cec9007039c42887f70fbe01746a64711852a1bbe4828d4088b71fdc3ef80e710a2233c09b881b059a090409d8a7681cf02b440f80830dde22b409b881b01ce232429f880308b61e0a073c81f01ce1c4413880070b09039e467881f01061fdc3ef86ef115a04dc40d888f10ce1ef43ff82970b8e1e043c68783124a18d433c869712260f14424852f0a8625ac15e82d3106e11c45ed877b08163044073816d0b72063461184f29093206c09b88cf0fee1f7c37788ad052e171c3c1881f0106116e497891305a211c422d481f850a233c3fb87df103e1ffc14b86ef115a04dc16988370e6a234a40fc287026e1bbc456847110360b440b5817d119214fc40f87990e8a205650c80ac8ddf26243778137103614fc46546ef812a206c09b82d1119e1bbc46488490b8a1e0c497881490931fdc3ef88cf052e20ee4fa87fe8ddf206c09b82d10fee1f7c46786ef151e1ffa388c71102f6206c09b87ff05a204dc46787f70fbe1c4441d881a8d1b0e941aa868d07cd20ee37788ca905f16cc6e24711826e233c466881b0a721fdc3ef82d1131222b423887110b6a329a377c2970ddd1cf62e8873c82a7054c4f9481f8bd604da40ac1370bca174441b82d305091cf63ca873c9007170446747f7826e1fdc2e588d28fef206c09b82d1119e200c143817b0ffe06143fb88c89007206c09b82d11176020c0498d3c8fef17042148782836f27145698ddd109606dc06347e38f2a17aa272c4fb0a9213946c747c3843e16023d3c0a31a391e8e238889d099d1dde122891a826f04dc467414d8eee05344184137826e1e8c4284137826e206c58b88d0826f1e9c3ff8293026d1f060478c12826f0c3409b85c30fbe1e3448b87bb827638aa3d3ca690f4d1ede09d82cb15311ec614a86cb14d51e9e3d188510fbe017465c88ac8f47298c46847a1970a311a3cec2eb025e0c823bbc88d06720c0c6ee476f90960cfa3b6c32f00aa1dae051828e8b0724942b98365196a160a3b4c09b01711d7638a89251829035616280d48eb7244c1e2877b121d088e11188b2802f005c50b40d189262e6c25640b381a20b9c059458386ca15cc6b8809711521dca22dcab10bd10f1622d83c480c7340403181ae8aa3060c2a8403380ba00ca036c06d0b051d5e2e8873c8ea708c42c3475185fa0ada3a6c3e504a2165a3a3c2e11aed173e6ee80c3138904c6232813084d30d0419d826905fd0f462e783d084eb0cec1a0827505fd12761f9805109fe16bc638849c82ff00c40bf44578b9e115c2f1473d858e323a39dc1391b21005600a80bc8e6b11c41648ae08e6700fc09c8102826304c4256473188ca273a31fc17b146502b631f883b015a1c6616989691465065e70480b3056e36f40cb811e8c7f18fc0568a6311c51bc61a0833b060a0152356c70d0d5918fe47087950e32174431f85e503021bc440f471996fa262445846f18a7e1bc231fc2c70c7d1be605480d48ceb0b7c66642bb85a63332078c2df171902b64728855015a22c402e80f10f6e00ca056c09511c2215447280ad0fc60a141438a91057a06040c28803103e235414985c30f1a1e0c48b842917ae238c651883a815b238442a88e5052a0aec47186750f1a245c05646758b862382056c13b11c20a545a8883b05b20a240568181100638ac40f42bb90aa238414a88e5112e21ac3e085c30f1a1e0c33a8917125e20ec167813b15c227541908cd714260ecc10982f10576263c40f42ad85da0ab237ac295060f0c1c3658d428de3061446a46ef885226aa12ec2f504b918fe0c0881e86c32d741b08a3b074510a649789bd02e618fa1b4c429084e026c1b446ed937a24bc5214147828e007c258806b03651b9665484dc82db05b4487456f8bae07542b742af8dca38da06ac5d7055e281c06a80d70eb51b9e61886e58a7e1d1a370c2dd17011b5e04980c88d93330c66b8dad13221cf45d546c38d86170a360c6c1101d1a7e1aa81d90d3e1b5a363c7f110b21f4442a8853052e371a361c90109b50ec62a082010762138a2bac575031a13da32cc4950cb11b062a98e5489571c041f484aa8d77160427946ad8e662572350c09512ed1a562e6852b0bc51a4604584710cee1e0c2e088588d1b1b4c3814677922624bc587467585da0b0c0b3c5cb0f021e343c18973122e24bc56c8603063e284c2c681668ce7057c011830d0cd332e42fe46678bfa05ec498415f82be1f6a32fc2f5055e043c30246558ada197a325c14305960c9a156c0230d9638f210cc2f3055a0864301439b87360e842b443c3848a0f0a320c6010c0e084c648457188d6329a0c8c4fb0321)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24bc6a088b7045624a24a7c8b912621f6c45a88af02ea205c2e0878d0f06245c497894f109a0a546a088b7045623e24a7c1c9115e05d440b827110960ce415e82df13ae22da498c0a701aa21dc0e488b901de213449887fb09fe09c40bd8d249263029c077884d115e13140e48175102e05cc0a682bd05be135445b492b82d61caa490c78d0f061a5c4de8c510365242e163890a81ab0354455422b85b224c206ac8b906ca22d445784c502ea205c06a8921109a17043c0878d124a245c2788295045625d2490c8b5115e05d440b865f0d470b446e4465f94c622da2ddc48f12e9035645a81c9115e05d440b87db01de21340a682bd05be372445b405f92e61ad416385cb0a6a05cc1228aa718761a8c60788930762261c2dd85b900be197c65f80d501b2117c2ff867a839322d40e48833115e22cc0ba8817124224ac17e8d2d0676046c02a87fb117224de5e480ac925722cc4578175102e213449587fb052622e40778a97062d24ae4268175039220cc4578817117203bc14a85c30f0624bc6a08dbd116d24860e48833115e05d415e82d905a622dc20788b3015a369c45c468d99da02b20e4c96b116605d440b81c905be1cf445b41c9916605d440b884d0d1a072445c468d852a24821bbc84b02b21bc206cc0d701b2235218bc5c30d7e1e343c187710d2e26f429a8173048a06cc271859719e60ddc34641c9857e0bb418b41759bd622d40ba81c9106624ac16e8bb91132088c135806f029a0ce43fd87db10960a5c66981589257213445a89370b861e3448b81c9106624ac5a888b8926f22d414a892b8fb624dc45c492181de22e2444c295050e023c3ed481b8592335a0bacdeb039220cc0ba8183116a2a7c42685d1058628aa0bac17516e2213238dc5d1145905d60e488330ba20b0c45c802301de0a54483406f84ce05d416e888d1036212c181806e83930724426826985fa0b5c1348339023622220e4c1c90159163e01182950a3a120e167892a839322e401182d7053e23f43fd858f039222cc0c0871b0fb604ec55182cf116e253c24184770be9163e45c802305ae23f43fd829305ce163c14188af01de05ac67685230276374c49088b6839322e401182d711fa1fec1498181159e1c6c3ed813b001a17243c1892f0392374c10688b704660b3c4ea41c98a4615740e488b692430b3c4908d8892b305440ac8058929f0b5c4a74951961218024a7c8b70be636742a980aa925322cc50185f30bea36742a589289297270c45b49498a7e33b21c7c3f1071d251e1fa80e6903f13fc40f49458766142c2a2493d852a1f6c49bc8ff01dd120e41985f51b3a2bcc241493391fe1f6a28ec293059e343c28e493196a220ca494c4770155249e56380ce923b23fc46e491b88ea23ca488c47b08ea35fa487c85d11d62ec4511490985962752480c05d1762017442e82971442114c47dc08b1502231a472c35511c71b4c379402b988200aa085cad9063e0c84220810b049a229a37cc17d03061fbc3fd87ed057e00ca1e3c3c70df108261e3820891c30f1c5bd4641878e190206ac3c701a9237e1e38b428d930f1c364451d878e14720b6c3c702d90aa61e382a880730f1c01c46b1878e1ac246ac3c7121d19f61e3867c81c30f1c07048d3878e3312468c3c71291095e1e382568a1f0f1c28748cf878e3842466c3c71921232e1e38a7485ef0f1c17b407f878e01fa12ac3c704a923261e38d48917f0f1c64948bb878e3112327c3c70c9d22c61e38bf2915b0f1c58d48a9878e2d12453c3c713210a961e382a48a8b0f1c2a248a3878e2d92331c3c70cc50e5e1e383968c3b0f1c30e4625878e189238ec3c70e3919b61e3866c8c570f1c3154647878e191a026c3c7009919161e386448de70f1c3794627878e189a1e7c3c7079d227e1e38a3090a3183c428489d82b2212a44dc24517a5225e42687db0c9a205a448c08b052e31b42e3414d829a2232447c7cd00ba203a445c17d1345135e26b85ea910f31ec2564875802227d2435c2970db5219e14b8a4c90cb11d4623485588ea0e8a3adc75b0a9617c23dec47f0f79214623f85f88fbf183c16f8d8d0fbd21260bd871a878f227c44580ad078e380a41dc60f106f0b7c3d043cb8e2a380a1e4c29516a10f1e1e483c70795207e1f885b08fff093c5e947f7911a05440ac883110960ce225bc47d096d1f7e2fa8d9d0f7b11dc1d147a188fa17d23cec43502ae130a154c00105511be616286f88433175c10c465f8bae197a00cc01919dd1d6e21787a08c330b043ce411b82361fda2b3c0510acd184e27d8af8896f10cc25b44a5894a184a21bc4a5086d10e6252843882bb12940ae4483894a120a260c4a50c310fde25283f681cf130407344bb8976039a25fc4bf01cd12f625e80e6897312e407344c38986039a0aac15501cd05660ac80e6829f053c073415182a2039a23bc47701cd11d623a80e682af055c0734435886a039a25ac4b501cd0fd61fa80e687e30fc407344a18942039a23dc47b01cd11fe23f80e6896712cc07346118c22039a218c43101cd11f623e80e68c17182c073460f8c1e039a217c42f01cd1b6e012837d17c6171a1e5c715124a109c2dc83c7079613c2207cd35116504de6ce85f50aa62d32073c137124e039a09bc095026d078616e877c826f234c09b8837059e214446788ad08e2) (ReplayFast.packedGroup 6 0x1e0438a8123037a22140b584d310e61f2404b8a8d118e00741fc8ac91c0a2b9c248848906c6004c05689ed19da140c1a5838907aa168c1f98059041e06fc453871d19a2052c03180610d7212c40c582fb0546101c46a82a10ca106fe2918c0f0a56209c6a888f0837b05ac47782931a3202b2091c0a300a601cc0478122837700f421a838e836f0aac2db82b082ff170456b875882ab128c226884b07ea130a090c3050ed5037e0ab89850c22251c42540c182ae10c4067404782a610c201bc17b006e011c06080de807715cc5cf85c10b66259201bc121008e00ec01b81bb0edd054e2e08b09165d0306090819500760302090c03b008e1bc40aa805506521daa060c0a3051628d402c4091891e2c8a023c25f018100ee02381950076023c6ee815319ee0322023c76d097900ee048803d00761db40e1403b808e024446180ad086a00f42e78187032a037c04b80a30076015461e88e711b21bf447740df811e031a048c09110960cbc01b81c30516023c569409182420a3406f8091086d037e02380ad0c2210c43078881118623bc47388b511da0d942e5857303921c2406f8121030e260c04b817f010606da0bfcd1b116904863b6828f018a070a06fc0ad05ce212c1978caf006e3422023c5cf008e0484308843501be0cdc4258037039a29f428040df8242183c21a86110b9e02b402a876d065e028c0c381bd0376031c4cb808316b602b42e087810f0624944d389131a36037a090c121008e173c1388999109600dc0e181cd0516168c063800d138d04864db84a481bf230406f88c6808f0cd4023843508b60b7c25240df962222f2023c32d066a0af40238403086e261430780df110a274c44140df857a02b42e087810f061c544d3892f1b9e037c46388eb10e628041b2812119861c745738727039d011e1968335057a02b42e7817f037e028c06281c3039a061c0ca89a30a02016430685a3138e170402387810f061c54492892f136a10542f6887d110a275c40945ed9ac216ec46e441598e6231a0dfc32d066a02b40488437130a183c4cb4091812206da0bfc33502fe0cb42e780ad09f617b44d7828f132e13ac0df860f018e105421b49af866a26ba4dac097118a220c1b28aa50b7210aa2f6c4fb065a0cd405685ed132e26be062828d0385265e14784a5030e10c445c88b710ee22cc45585cb132e2e7a4d3c9a711d119de2388676934f23c444189a58b0623124d1c985086a140225ec031038505560e180c1006e1dba0a7c155029e016221dc4bf097a0fc421d49a1885e0fc4261499f8862375a4ccc271066d097e12f8ddc86c302541b04987930e12b2277c9730e2a123c2dc84270b6613bc61b49938a962e124c8c60d1445263e16c82df1051262e2aa85f6930f01a425449858c22055c19f4963891e37da4b0c0930862106a1bbc60f0de20ddc0a880550671256e138895b0c220ce24adc61106ed253e3128728926706044ab4137826e17ca484c1830ac635aa446c06f1015200e286850b008101be0bd8a690fd601bc02e8989117101be42e8a6f11e218fc42e88ef10863454446880311d6184403788c71086200c47588271212174453487eb1aa632e445c49098a4614fc49988dc9007200c39e8826911b17442b888ee911314fc2f54773920a242a372c6111865162e1b284c506a21e043c1878b0e2a24944de86eb14022b9c6b084f114ca28341bc8113043a28442c583488cbf13fc1f8839089af135c372454f8a8214b42a7462986a2136c6ca8c1b0b72132404484090c521174237866c880b244c4de840908220fec1fe84050a9f05c446a44f7922626f4616440f8e3a386a15ac47d0be107262b98925191a1dcc4e084f68083171c1b2804082eb0fc41c440ab856a05d432f840f109a205c05588b7059a222445940ab8cbe213445a82b5116607240ba881712121f6c44682d91bb617d42a78a970155223648487db056a05d432f884d116622d45bf88168cbf197c45a82b5116607240ba8817111a1fec0be8a33129d22360ba881705a222324a7c73d106522360ba8817056a22cc12288898a7202b465088b889cf14e46dc42b5917207240ba8817056a288c45a88b70b9622243fd84e709f20b4408d88ff111925262e585c1194e15c43c0845307ea25cc5f684be9263114c25f488d90ee1f6c14b8a37004a1e3465386350d2e114c058812b10ce02ec0418097050e0a140b5832b15de06ba08dc2d3111a34b408d883089cf07240c282b5116a072451188b709ce072451188b702ea0b4440b4889856a22d40e48a23116e05d440b817d09f60b44273c4e70a4606e215ac1c9109a008c4448931015a05d440b87b910c625243fd82b51066376c45b82cd0b9633f42e185430f021e343c18973122e24bc6a588ce856b0ad4011494983922224499c17d09f621d643a84ec92630a544994889839221340ba88170aaa22dc16680230a46172c6d987fb02fa22240e4884d02ea205c2aa88b7059a008c2918cfc921323fc0e4449d9b7a20ca115c8df0961072605680d5916a05d440b89310fb6035414b81c9109a09041158149121108ae0e4884d045622e2055c47708fe02aa0e4c9310fb622d406a829702ea205c45781731292197a06ac7fb01aa21dc0e4894f04e709cc24e422b92621f6c45a88af039216240ba8817052a170c3c68783122e)) (q (ReplayFast.packedGroup 6 0x244c060804705be133c41242838182011c17e827f901a0b7c5be8824834b184419d827f0671003e08c8047086a055c0d2800f023109fe0a88830835f030404b8e0c82330a0c4118047136e2094169880d0ba203042388105857a329a060c8171312011c15c80c1015a209c1478105102e05ac0c2881d035e265408c8336835f208c15e82df104a172c67185711042261418d81828183205c4c4882306121fb4197881312d6061c0b580c10f9a0a5c01289dd035d030613f804705be2094169880d0ba2208c15e80c1102d0cbe023896b05be2094169880d0ba2208c15e8817065e1f340498287018315c400480c0865f011c4b582df104a0b4c40685d1057a0c243f6881710460a5c1978821158a2b7c40e845308d610bc479432f90460c243f68297065e11ac5708826865f208c18487ed052e041415c8817008e060c308842f07e208bc08d85ad101a148c2e38c470ba21e0c2298d64820b205c4c488230572011c197882110620414131823306121fb43d7816b00e6025c05187cd030a0a5c40e8d010b8e1e343c186350d2e26f4056873b14e6272c50c818d075e191467f432f808e208c197881d066a0a1415e82df05a6209438d880c866b025440b432f8d42205a184c817008e0c3447c82bd05be0b4c412880d0ba2070c3c1892f06120cbc4d6430983861e0c4978047102e23e416f882505a620342e882bd06122084197ca9b0ff22072184c04711f20b7c41282d3101a070c3c1892f15a20ae401b82fb8306014c05289c48573011c15c83091096209c17e880d05f6070a184c8171046265447c87cd052e1fb215cc047104e0bf4406884b057225ac17dc2e70bae1e044b98605090e180c3c1892f00b620443d782bd05be0cac19688251426179c568850b08a60ecc25f83f5104220645c78afc8573170c41142ab8c22207a151c3af07520dfa035c06b04a90a860c38a0901590a2e2c0821f042a370a0dec4f109ea08740c74047901e011c409828b104a06f43e688270546208c14a87ed12da170c3c1892f0f1a18d448b88110f5e0a8417882ef02761b244ea8257004232dc05e42a3808e204c0de87cd05162094407882710460a542e1878d122e0a843c1892f10221ebc28e8823052a170c3c6891705420bbc178802510460a542e18783125e1e3431a89170f0225cc40887af059e04ec1838cd715962b8467e8bff13aa219c05d8473128a021433e86410a1e109436d42a190460a54241428d842600941268109113d06f6407828b104a06f4413881701260a1c146818510390a3640b84d310460b3c04985c10f0624bc30b828702d6172c65389bd1c021e3448b878112e620443d7810b19721fb2145c80f037a205c02388131046209c056881906ca0a2c3e682950b921e043c6878b0e2a249448b86eb0e6e0a3440682d911f21fb4012837b06fa0d2c1d282a1103a0a8c229895f08f90a8e4c5850716650a8641187af098a159454a8041031620842bc88bb13ee123c30587a08517208c04982870b7601820e7c1990269011e40781bd102e011c14581ce851b0f24411428b9046205c3e682950b8e1e3448b8823052a0254651880d16a2209a0e7c1bd102e32e40e7425f885e311a0e7c80f104a06f440b80470f9a0b3c4118295060e04ec3f688110f5e1714551878d0f06208448b892f039a20742c78826839b0fc421784d0808f024c4ca828715220af4023882511fe208c3f68d890f0624bc3c68917137a1e044b9816b10221ebc40e8617147a14f4413810b85262bd428e8c170215011e41187ed132a0b64023880c8387170441141bd911e06f45c641bf8f06244c14288ff0106295c40e41bd901e0af42018033104d066e0cd8592837711e420c40c7857a2652023c2930126265414382bd1032209c1768047124604ac0d2405f858e0c243c9879f0f321a943a2805e80b3201c0bd80c7100e06ec02c87e7118623bc4db88ed0b96262445a83f9037a0af455941bd91de26dc47685cb131222d453e895b1b461e8a0ddc8ef100e031c02c88c3091e270c47685cb138623b43f388f9057a1d520c1c61112b20cfa0bac84b065a09ca0a5c2d5023f047c15c40f38c2213ec1fa85af0b62032e28d8752818f201c02c87e710b2017433240c590b2008c47740bf94c623b2031c4ff0375016653488068027202c4778293002622e40498995050e0af402c88f105c6209c1208a8700c310c423e897a80b305ac15e829310e61f242e0878d0f06245c4de892f00b2209c0c182d711ba210c6878a3d10360fb45d986190a7a229a02cc5c10f0610a448e4013923a004c4a64029852603ca009c8ef10160a4c43987c90246029c186816b037a22140098435118e17243c0878d0f06249448b8697137a381405684c51432148c02c8061012e02fc5648a8d092212240148b2d19a100a601486390c6e1c74322850b171501860478061018d016600e8cf507060e1406281b3035e08cc127818711d60a3c11885aa8027202c0de888502d623bc149805900c6025c46385c70f021e343c187150d2e26f45738a8d06c6007400980ad09a6272c281834b02e9018e40588ef0526023c065801d0b8e1e3434b8a8c80b3202c47782930b921e3434b805911de202c1498123061a018c00e8a8c80c70334030c56702b9016640588ef052617243c587370f0626f43c68697122e) (ReplayFast.packedGroup 6 0xd0c3c587370f0626f425684af08b20dc445381bd0a5a05c450c4001828617043c587370002116433740018b821e3448b80491c7a0a5401f82370596050c71580dd069e0d441a1878b0e6e1e0c4de86790f02249435a84c500f213c4279836506e212c4257846b021e00042968a1902d607940db81f680031c7437986830cb6063c0008171011a1aa450c40798b821e3448b80491c7a00fc11b82cb028638ac06e834f06861e2c39b8783125e26f43c086b502fe07c403c836506e212bc249810f081e14b4289851514320ac40b581f680f305fc2e08783125e03741a1834f007e08dc0f8878d122e012471e82950596050c71589bd0cf21e044b989250e2a1ad42698a6100f614b450c817100f2034c00c407b8e3a1d8c2c0825d1aba03bc03d839d0fd101ee53487fc809300fc11b82cb028617043c689171c5603741a783430f161cdc3c189bd0cf21e04492817f098a0c540b1804918ba045408684af06e229842788079143214b438e87630f8501e60b881ed031e006407c868300f201ec0c4871c82c717043c587370f022494262839902ca1012024c4c50b821e04492801b01ba0d0c01f8237048e189c34281430f1a245c7158049069e1e0c4de83f3114d012626285c10f02249400d803f048e08dc315872d062a050c3c689171c5603743c5873714c235842798371064a12bc2ff849e807f0b2c0a185c10f1a245c71580dd098a1e04492801b0f161cdc0bf832303ea00fc5308d6109e60dc41b98165095e192408a85ff071d00fe26285c10f02249416581430f1a245c19181f5150e38ac06e834f0686006c3c587370f0624bc352816302d613640b8818f0d0a1a2c1e780490c4e00fc32483cb03fa0dcc336851509e1012602482eb056607de1c2838882c713142e08781124a0b2c0a1878d122e0c8c0fa8e2b01ba0d3c1a1801b0f161cdc3c189bd0d4a05fc50c852d03ee1c743418763068a058c0fc803f114e234c08a87c3095e10161b884f087e714b450c8171031d0e661cc84b086f3122c645432581ba17043c189bd0f1a245c0bf8165064a07ac19041658b821e2c39b83cb072a13143c0892500360fcc3428379069217fc2fd84ad095e110c1b8826d14c205940de43798b821e2c39b8781124a13142468379095a12bc222844306e209b40b28a6087e71d9445485808797358c1f08399888212ba1bcc11506f212ba1c7c62b11410de61b881bc83e3078c269853f1a820b3422b8617081d07ae0f881eb14310ace2e08781124a1c5410ec36509e2087400d81bd00321a24200804d0856044c4fb40dd8286037210fc40907fa0fec46a41f5843e395a06ec4c50b821e0c4de84db0a5a14fc26f81f503de05c40b9816b0f0224943c586eb0f1a245c0bf89d506460a541bc836507120374341876305660e121a2c21b031d0ace17682e9031e1aea06ec5c10f0626f426284df02e6136c29f81f503de27543c089250f161bac0b8829506f20d941c483450a8214b40f4816b00361ad438e861f070a176c13d80dd056507de22c81f68713202453486dc870b0d1c41a4379837a377c31e8688868b14fc29185c10f161bac3c189bd0f1a245c2628345068621c426f837902e607bc0fa87f303ee114c25381d7064601bc176882a83ef17043c587371ac614b42628781124a006c3c189bd0f1a19e448b817f02860b2c25884ad03ee0d141a18a0b14c2137c10e81ef064604542ff834883ef150429684c500360e0c1b884df03ee03fc081844700ee153a1c1c4c500362984278821d0f2e16041a48763091a1c721a0c5410a5a244c1a88a4f08090cd61a884110e261c3c33c8919028229940b8854103ee0364080431b8636214c2f7809513010c6e2f7809506350cbe6e088148637299c6e08e2f0696107a184c24b14290ae65848c36850714ec2c8427f96c623520dfc46b139d06be2c489ad09fe16a20d4c42f1235062628985108263024c210411980ba03ba060c60f0bf101ce2358ade807316e41fe8399007101ae2c9806b0b2101561f8843501cd011e2368188801f04c40d4882300e6003c409811902d6030402385c10f0626f402a87ed12b60ddc4458821104a0d446cf40559046209c02a82e7008e0bf440685d70182003c40985c10f0225cc301878d0d2e1f340d480730606256408c816b08060a5c0588a7308a608cc1a0860f0c222094410858d160904c609881a980aa208c3ca828280ab208c06080470b821e0c497805505a609fa02ac0550f9a04c640c80c11046003c40981bf0b81015602a8827001e0464060804710460b4c16f880d104a1cd45f382971b4a05f43f64055904601cc0078813023205ac02381a510420154307882502620cdc1198bd3026904c6060800f1026208c2e08783137a244c3c68635023204ac045847110ce06a4098405590460cec19c8151046601545e987ec80e701cc413413191161fb2048c29717a901ce0078813104602b42dd8818801f209c02383090f9a208c40c82b9001e0dbc06088110f5e01cc41183cb035d01ce232848f006e0fe41478073030e02b410785c10f021e0c3c5892509de0244489873709e610242548987026215e41d28abc8613030440c83f9001e209c09e84650d5a2cd215cc00f1046011c41382fd101a0b9c0a9881883872e7c056400f801e1e0c0e1400f9032003c3e6811912d2))) (q (q (ReplayFast.packedGroup 6 0x215c08c88ea885703c43f2441588261f9447f88d68827104c47484151165106600f8be4882b017453188568827012440282970b9222cc3c18913099e2302200ca9f001d012602480ac879f0d443854049809231321d6c935001d012620c841511ae1314473841311d21004436842b10ae017409d82cf0b861e0c4de892f11f20b5c007804915ca136c1e785eb075a393a215c63f080110664738401052a18fc42b44158802105442b82d314f9105602e87f91165104e6de8401951e025420040738ba201ca207c6d50e511006473883d1166100420788eb0bae298c4a988e8881f0b14164800f150a23a2200c857197222cc02e8c4c81af0b7c1bb408184f6035c042840101021c7c21544079352003a202c1d503fd0ffe53487f081cb122c2e087810f061e2c5d189130e6e2d8c07284ac87e715cc13543eb8ba62e42171c09305c6018414443e38ba20b2440d85e50bce142c239840e87bb055c1e5c6e5001d0e762aa82b484df09bc25743838a46158c1c18592872b21144368a2310e10e3e0268c0c8713022c5ed840b1712117433143858c561c1a1c1c245001d0df64e187ca86e7042c3e843719146191a1a2ca85001d0c961228c7e864705ac4db43218fd6027e04f8b1e85c3183c3f5809f0fa1075e5b8800e837724bc489835315d21d82085c67302161f3c176809f1276057e48f81ba8217057c08581c28377170c011410b8046027c085829f0fd20c940eb85c30f1a245c0a18e0b0375075e16581d705821f3a0ebc15f038710f4007410b859e008c33985cb00e6027e0af8023061a070c007809f021619fc2fe409f8386003c04f87e902be0b0c21e87ce8217008c04f87e90b861f4c08581678f0225cc2e58d4b05de059a085c09f0fd2070c01185c30f0624bc509878d122e075c19082ed0f9e042c3e5800f0af623f2085c783125e1e3448b878112e6070c007809f0fd2057c3d587d302161b8c3f041d7813e1fa401185cb15be117c2e18783125e284c1d981c3001e1eac3e9812f027e229c295850b05c21f820e1c023013e1fa416681c30b861e0c4978a130a861e3448b87ab0fa6075c3e58c17119d075e04f87e900460b340e185c30f0624bc4eb83230fc1070e011815f061a17f43fc89030fc1027e0af847d013e1f841a287e500460dc40eb87cf0bae0bb40e1437182be11f404f87e1068a1f9401185230ac6003c12485c10f121bec2c9857301590d163058be8813f027c056421d88fa097a0ddcdbd0f95027e011815f098a17043c087830f1224944b989bd0df6027c3f2857316f219743e7800f05b20d1421787dd152a1f5204fc0230b821e0c4de878d122e1e044928715098a057c3e9860b056a148c2a5855d0ab6286426d800f074605c41a58173037610bc3ee84130faa1f3c55282ed013e08721acc551001d042e295853d00460b3c0854349801e2a143e5434588fa0ac472385230aa60e8c26d834b03750c96011830d0ccd0c8e3fc815e862b0b8c00742e183c6057c3c089730c060bb42bd809514f50b562ac800e85670b4421442b188fa17da10ac597042a1642145c0890a9d065e1f8819684d725442e0423f8ae60f7c1f283dd0e2a24944b98379047e2c8c3038601031a16cc2da85d3119a13c438e81eb18b108fe2b983df07ca0f7424784930c9e132c3cb8ba10ae9087e1f8879c83fb172c09e8d3683f31adc3d2860883ef11dc23f8d8083eb01743f041f191ee229a0f7c4cb164907ae2488a7e832f053c0734189878a253c5dd40a18932145a00bc0a1002e1984266818b0dbe2e9a0bfc4cd0316341a0b2c351122626f401cc0390811058e135800e828f0b54007410d86ca0fe43a784f081f3261c6c98abc81bb051c46f40d585c2003a04ec4c506a20d4c03f40798686238c1ac4027898a0904013817103de17043c189bd09b613142e08781124a358438a83430439009e0698079069e0d0c11b824904820d9426285c10f021e343c1878b0e2a249448b89bd0dd6006c2788a1903d60df429680d5004e027457e828b06921d8c24b803e813b0d944fb842d07fe027445340d58a5a0d3c1a186390c7600fc62183ff13ed034e2628dc109bd01e60008249069e0fac37f86d90e020d0c11b8365098a17043c08783124a25cc4de801b09e2286433e852d007e160424b85d505e21812024c0490b821e04492878d0f0626f448b8e0b00f2034c2628d61125e1c5406a89d51802091c474886d0a7e28f40b8821c81ab0a5406a880515221f9206ac4c50b821e0c4de8781124a35843c486fb0e2a092429a8a191512165c0b883e30439034e45c800109a62a546e488b3116e182c06a4079898a1e04492801b080600cc2c540498002131403c840306a201742e080330f021e343c18925122e244c4de801b1c16050411f8a6502e22754291853f0a5a150429a80490712087c5e289e480f300042e0878d122e382c03c89d51246092446088ab118e058417688c5106a182c046c2d90f4101ee16c819680f30a5403c817b0ff901e63fe8a6913121f6a024c7f314d21f4a01fc52d0a821c72000c17f0b821e043c687830f16249448b89bd0e6e03741a1834f028638ac01f8237048e00040248079072a0e641b8838280f3131400d86270d0a18ac39688a70a5a28640b8818f1ac213cc2bc849e809313142e08781124a006c3138685069e) (ReplayFast.packedGroup 6 0x9404c88f1146e1e3431a808d025603740b2885d118e06c409c812d0f0624bc3c086b5079603a407041b1810a1da2074c2d110ba184409588730f9208cc11a804d0c561af417c811b067e210c182884b0ba20fd425f84a3087e1ac42f480e908e606dc0ea8c0282cb04ec04641139226276206ec0dd0bb503863e488730d2e01bc4058bfb0c4206c4313818d015903764888549030a13ac20b8286813323bc2c48099117224044464099811a04f409d8ba5106e2172046c87311de1624037880b011a03842e087830f1626f439b80dd01320e4c0b288f1062a240445c8469022623742588c0b074a138c0f9c16b12ad059606e809911de02342e0878b0e6e1e0c49789bd1226119c25883a9074a17ac2f182bd0b6a102445c81131992237206ec0e101ba22e40f9816511e107ce2848315087a2d842fb416581ba22e4477808d0b821e0c49785cd02ca2374235869482cb23bc0468581022503762c488ef011a03842e08783125e01bc405805d1202217447884630d2a125c46e40998b1223bc04685c10f161cdc3c189130f1a1a5c31a806f10160a5c43987c903e61bcc3698099120223c423184b10ef6235406e808b12590376231829702ca05bc06e411381c20254265409991de023407088b90132044c121c1d710b9044e037880b052e0c1a05bc113093d0266439858911de023407085c10f1a18d40f983970ebe1894394878b0e6e1e0c4de806f10160a5c3e488f10a8e144c46e889311aa021418e8791149a02dc46f809904dd07ce477808d00de202c14b85c90f161cdc47a88c6821f020c2a840e180de202c47782b311e228dc3c587370f0624bc3c68679011a11ac16881bf1976335c67285eb07520384121823503e6300c08780fe81c3023447782b311e201bc4058a370f06244c235892f05a2179c2da8b35117217ac3c58737037e0ea4672887319ae187437f85230f1a1a5c14680e111ba0a5c3e4858905d222141f484f906b610640b584ec85d30a5c4338a73010a05b2159c0e111ba23bc046806f10160a5c2c48e17121d0a364778a450f161702070c8ef01c229143c582e881c30a3429f88f111de038415986310f120ba2070c8ef051a14fc478808d0b1214b42a0806f10160a5c480817310e61f2417487810f1a1e0c3c58715137a1cdc463831d0d2e106417589cb09be03842dc84c909120da218ec09b010a02da175c35511ca1b4422c848909550ba60378a3710150a36477806f10160a5c4ef806f101623bc14688f1052e371c0b98c0f1676138c44985b90b8e1e043c6878b0e2a18d434b873705661624037880b11de240404688730f92231c1b4848911ca11a45df42b380de202c14b802510ce397c041897d10b90a36037880b11de28dc100c2b30f050236037880b11de02344788a37051a1e3448b85ed10ba1844100811b10850806037880b11de02344788a370f0624bc4de878d0c6a0a3416885db0ba20ba446e853f0bd211cc22f820085d323bc037880b146e1e3431a85db039a22145ba88668403100c43987c902e6303c59d84e30de61b4c1aa88cb010a219a046c28d0bb623bc037880b052e21cc3e4860b011a11f41ce82b50f42210c51088dd0a46156c2a582bd10ba05cc6bf843f04021d2c40a42018482245c352831d0efe08040fd82eb05d2191c02181d50e390a362ed828d11e2182c18a87a0851b075c42e806f101623bc14b8a370f1a245c16783270bb6231c037880b047623bc51b878d122e0b3c5ff8783125e335c14b848310e61f242c4828d113e18ac2e883e315be1794239866d0a56143446e81cd015a0104442428d85ce1e3431a891700de202c3e48bb506d6210c146808305ae2214246842f1222106a2f6c2cd1c15176e45c82ff80de202c4778589120223c451b87831226022c68d88c684eb09c427d8d5b030500861098867017a0dac010825682ab0bfc0ac827481bf055c3d38831130a055406f45cf85a605322dbc7e900ba22da2d1c7d500ba21da2c6c2b510ca38c22c5c083149916062e08783125e34fa2bfc04910090a6604580890532001600286b2802f041c00b457b87fa0224205456985ae0b74414456394c6236a2aec6ad13b51566047854c83eb07d44574553862a14522a8c181051107d60fa88528a9f11ec5a5454d83020a1a28ec3150a0d0b8e201842a801f0b8c007414b8296003a1c3c387001d145e4b7800e8a2b24cc0074137826e003a134c269001d144e484800e83c7078c44b45118dc2003a283c77d001d140e3a3800e8737078c1cd41918322003a280c1e30c4513d66e5800e82f305e400744f191fa003a277c613001d0f4e1e9800e89af35e4007425383c6094a16dc2db001d07060e0800e80af015c00744d19392003a266c861001d132e53d800e82ef05dc00744bd931a003a254c899001d129e57f800e892f2ee4007449383c61d9a248c723001d1236583800e88ff2b3c00741db83b6003a223c9cd001d080e101800e84b7096c00741dd83ba003a222c1e30ad10996132800e8417082c007420d841a003a221c54d001d10f62ae800e886f158c0074207840e003a16bc2d7001d06060c0800e84cf099c00742dd85ba003a215c8e7082722cc209842b10ae15fc475442b8b821e0c474892f12d60b4c5be883c83c307840074415937a36ac26b4413882a134c20988b30856)) (q (ReplayFast.packedGroup 6 0x4c30585090a960ad40558119021a211c2828199013217c42f98453043a022c1ff83208683036424a867a821b004c305854b056a0c1c08c884706a213142a5860b0682169c2b585f108a60434427434186a2152c30585f107aa114c42783f906ca301a183c853023222ba156c60b055a0be62a5890c85d705cc68c42e992b212d45de42a586a20d4c15242e5898e14b426e42b381162f02156c68f05be21441d1428b8fe201743fd42438b46211a10ec2bd108a1ecc4c7833510a50696120849310ad0416011885880e725ac030c80700c21fc416987ef05be202416e81050ff61a8403941a186ca1d72039c2e91001018603087ef05b2202416b82bd00e620040d088ff0f95068609d80090f5a1fcc2e389d512461e0c123892f19ca335c00988d30a8633f2039c0610fde0b6440482d7001217243c1892f1a82004a030c1050ff601cc0d081a500c2182c2c64061820a1fec14f807303420c542bf8b7f0f96024c0308286834b01cc08287fb0012171c3c6891708621f2c0048b510025068614f8009061a04143fd880905ca069410e84830341087600486ca834b0bb400940738026002415e807310120ab418a41a18f96024c31941938b8e1e0c4de891306a218a413b828b09bd041608282bd080600cc00941058fe20b7c40482d30fde17442388105100d0576418898481a70d0431440af8106296a004c30d0bfa02bc3fd809302ba02bc3fd830d0bfa024c0048431132a1ff42e08783125e034c4048ca30fde38ec00940d388d6309c06940af815e004a0aec9771001048e33b89d880130c342fe808f0012004a069c7ef05660b5a004c0ad061a17f44bb8801098a00240678123052a03bc2b38287050a05ac09a82bd09aa20240ae847d08420d2c0694009861a17f4004894c821f166c04640f1898a02b2063c5f508ee1b042f940b7910635a4462408d898635f4073406f8e3220fa036c3d7114d004e037880b11de02dc47885c10f1a245c036885d0026031c3f5406d91de02dc47880f10fd6023447585c10f0624bc03681d70eae068442140f1816e01b447781a512f222e205bc0b700de03c4009885c81e303c405bc06d09a623bc037880b0fd60a5c04688eb021e064c30785c90f1a1e0c3c5863512261cdc10e8465027a022c25688f716c62924540892d081e02da10ec8ef021e01bc40587eb011a23ac14b81930c1e17243c486fb0f161cdc375806d09a622e42898245027a23dc10e8885004a2aec1ef8c81155e11642cb850b00f10876036835b043a2d840c28bc2843b01b40c982df0bee15841b0419391de1fac04688eb00da217402e88b90f6e144a087c8ef0fd60234475806d0a2e043c3db885c821f23bc037880b052e01b416f8a21127e114c5b088fb117101b6477806f1016237410e888500da090c42e82df021e0d440c981e10fd60a5c480802505d6140c2fa8d9d1afe2cfc23b42eb8c1e17245f18aae8327237410e8885021e0d44121885d00da01bc4058193175e26fc307419380de202c46e817300da043c10e888506a2090c42e82df0bea17cc229852309c61d2449c8411026f020c4be410f80da01bc45c810f03261faa087c21d110a2374477806f10160234475810f02e6226a087c06f1016087444288ef052e01b4121885d05be04dc30785c90f1a18d414b810f14a1090e036821d110a23bc037880b11ba0a4c17587eb011a23ac3ff85c902d605cc3c683150c6a0a2406fc0830276219a036c06f00da217417c88ef11e201b442e806f101617043c68917018f023456588ea807326f44898463007101b6477806d034a22e2036c8ef00de202c47885c10f06237403681e1018e10a2036c8ef11e2037c037880b11ba1fac14b81d711de23ac037806d1015037e477806f101617043c189bd11ba02343f5809303c230c42d980df0b020a1206fc6110862037a10ec8ef00de202c46e821d04860c1c478820184021702183c8dd043a090c42e88ef00de202c16f83690fd60a5c046830686d30da44ca88b886d3087442e88ef14c60692183c06d11d50bfe0c089b6843b01bc46e821d1172017417cc0130fd50876037880b11de0a4c17587eb011a23ac03688ef05d61fac04688eb043a23c42e085310f0624bc56181c31085087617587eb011a0c3418a813709820872175c06f0025069647885c10f0624bc5be87191085064e009897e80db091429a81730d7e33b43b885930b9214d40b9878d0f061a5c4de83c31846303c449806d03250556308815503490ba629f879512150ace16688888553137426d81710c350a360c0847e84eb284c2e5860315b211044a2426f812a0e1a0d0c185146505960ab84908213176439040f38c22087a074c783137a244c3c089250f121abc5c9889304f2062c0b783fb14b20ebc3c782a90a8e0e5c3af40e192e6249414b8573162208fc1bc818d0b2a27f412881a10a4a14cc45f8109114d03761f0809114e608441c74099887a0c542f9408d811a04f4477808d013223c406e806f101604ec42e8a370f06237409580e108a6184408d83cb1a2a05cc29f86ec81c323bc046809911e20374037880b027621743088a370f0624bc3c686970f021ad446e8297025604b409c82ff11722684442802510ba04ac1e580e90e7d03760b2885d01ba202c138827501e6212a06ec8ef05fe22e40e68297110a) (ReplayFast.packedGroup 6 0x1ef40ee8520802b22dc088883300460a4c00888af05b205144948317030222dc088883300460a4c00888af01de170c3c686790f0626f43c486fb00ea0b640a28929016618d448b8289010604ec4a08c9505e20052059c2d9004614cc2cb83a7075604cc0b58289010604ec4a080b301f5051603a8111106622dc16c80ab00460a4c00885c30f161cdc3c686970c6a245c07787b9061a052426089710b120bbc17881e30176051418541e38b861e2c39b84af028b123c45540bb852602ec0b582890106347c5ef81b4817729cc0d9801f036901d60888833116e0b640558023052600442e1878b0e6e1e0c4de878d0c6a03bc45787b9049e090411d824d0826280c21e81490bee114c4ae8df10962191437f80bb026601d41f440bb82d6069c56d4075804a293405d80750a1d04ce1d283a909c5004618688b7022220cc05580230022130409982cb05b20a4c3e081e282670b6416d87bd08ee07747144011822220cc45b82d90156018c2aa802305260614144800d0022050c2e484ed0f1a169448b8e2b0419044608882bf1bd9044601182ed0266051414a8110828b0a7c08580ef028a1be44a64145804604cc1498d051bd904ce45b813301de02ac47f82e0826722dc01182950f5202ac5018b79015902c641982ed0bae0b0c49e89050bce114c10c80a7026602c409589228267086418680ab0bba18542c4883305860bb443187b90b86248c3c68167028a04cc48b82571b85086618680ab1066175c16189050bce177430a858905da218c07784d31c3209d2010c4130026018c45b85cb0042148c16a80ef052a36fa010c2d700260084283810a80430a542e284130276018c45b82cf052a0b5c00988630f721e343c189170c6a24bc2418327043221dc0108083099a13d4457858f0ff508662098063116e004c2e58783125e0fc410c88af01de0a5416785e50bce0b5c0098783125e1e3448b88630f72178409d858f09060c9c3fd82e7046613fc0e7848d0b5608b41054219882613e41af84a683ff0fbc2f940e588aa0392091c08b0245077e03188db0b960c1c30888af0b9e0f742388839058e329a0eac627114e18840ea827b169d074e1a88778836b0e141f4419f90960ca41fa85b0832718443fb415b858e20fa0aac3ef0fae23a20a7c4531ba104762e582b90b89045e0318882821b114c0ef40f585a60552078c5b710b501c630880c480c71f7c03180a7021a182c23b85f10a4617d404c8013020a2fa421f80f5060e02ac08c898f109e175c0788487087604ac03883f90f66022c05385fd0a02171c2068cfb0f021e340848635063a0a92038c10d08ee018c05380f1090e03d4305843b17d2004c0558119109e022c18385f10a4601c405684c5156e045a078c0f50c16043423b8be9002602ac08c884f00c6022c18380a700e20414078843b023a17f4056835d022f211c1f88116823b018c05380f50c16043423b8be9002602ac08c81050bea263c42780f1087604ac1fc85d70f66022c18385f10a460264038843f04ee2ce4423809b07e2045c280862d0b8e0d4c3c088cb19f609b208bc4ff0eea09cc0da40f1821a182c23b8be90026041404c85f10a46018c07a83070156046442781170942022c03883a1023a1c5c507809701e22adc42383f109fe09cc2d787531435047648989bd14ae20544958846822f029c2fe85010d1903d6031860b021a11dc2f885231aea2fa4009810501ea214c41c82ed0f6103d60098105194a0cba031c10d08ee0c844b08321021a182c23b85f10a4602640388013020a2fa421f830701de02ac42287b301ea0664427806302d605c422d8847015a131455b82990325018e07a860b021a11dc2fa898f057a17c42918099087e213c08b884706da018a08bc7b3108a045a07ac0130c16043423b85f500c202645f48501131e175c3d98845057a17c4291843f109e0fe440a87410e961d243a286a5127229b405684c506c209b413d80f5054a075428c40f587f226cc20480f5080a235208bc3f906a2138c3a587490d4a24e44d98a6d0812022407a81ff0187074c0ea88d480e3004c305810d08ee2fa403885f10bea168426184bf090e128444a806101860c842188435060e03bc0cf80aa8187182c08684770bea01c42f885a1097e128444a8061057a148c04c8013020a2fa405382970c9a1b1a038c60b021a11dc2fa8071021a11dc061815b022e047422840c3821a182c23b85f10b3e16842918099044e004c5f480a7029e09841128061018612e424382190126106a10cc30701de02ac0b9884f033e28a41b18c990e2e26f440a419f909e0fe442380ad06a2067a061c0c3051d06d6029815a81a7244c4de80d2821b02b408685550c1617cc15e82ad00262fa423e8105036a02ac019884f11fe027e229809f0bfa33aa086c60b021a086423e875a8433182c0868013055a16240558119144e086410e83a28433004c30580ab02320864183436184f2074c0c585be86830fe42eb8913081229b41a082a48433004c30585f3131e175c2f884530a121ecc42284c5020a02642ee858904320c841b6884f00c60fe403085c10f161e043c180e9127230942048a6d054a036432c4219857a022c2e087810f1a1e0c35a89730cf2244c6088bc108222ff41a985bd0cda0864399862a821b0ab408683a30c1608763de8ad4821b)))) (q (q (q (ReplayFast.packedGroup 6 0x162408c88db00e2216c088802f101213fc21783f1007a0e441a580ad098a1b0a017c2cb02e609042e18ced13aa1e343c1813f025e245c34b89bd182e06ac4498208804f018c1e0805502f62fbc2c4811911b603ac25e8013000a148c017806310b60b2c03188830b861e0c4de85090f8e02b42628a1909b605c41a788c5098a170c3c689170f021c5401388bb13ee01042ff831e80ab004c07580050a46114c0318475014a0154308821c80ab05ec0a7801308ea0294226806310b604040ab805482f703ac00980050a46114c5824101802603ac002852308a62c1423a801301d60014291845300c6040416a829b005e216a0a7c4750156004c07580050a46114c031814f160a1fa20a7c01301d60014291845300c6022c13941298216017602e80108203220c46d88b706a213dc4d540eb80260414038c0a301d601c4017801280e301c416a8611000a0f04291845300c60fc405184f9015616bc1318485089a064400980f504ea053c15c40eb8782018c11882aa8147004c017842f01d500be080802f08ea028a017c101005e09dc1ee80ad000a148c22980630b12081c47681191b8e236a017c3dd078209c4017806307420e6c09484fb040904060568611000a148c2298063056e02ac23a82bf02022c1402c410180c6114c00280ad0c220adc0558475057e0f04291858911da1f1c438811911b6220c5f78809097a131467685c70a1205c43c0878d0f0603d435a8679137a210426d834f01b2018c07a89b902d6114c143817b01060b9c08081e7036d0afe2918589040e23b408c88db1b8e12f2103c5230b96081c58288d90abe131416886e6840f148c16a82070aad0ade002852300c60adc16a82bf11da0b16168826c857f148c229814d05731fa40458656856f02b4002852308a6018c15b85c7029a1e0c15c88da856f148c229806311da236444085cb06a2353c15e819284630e6c242420785a233f2052c11100660b2c16a407180e2146c6388053014a161c118822f051d01c628d83c10b3201c442a80aa80e3100c1e0806300e2081a14dc2cb0065081e28d83c10556081c6c0855910b20a6c23a801085570b740c9420785560adc0498995040e0a1a15bc2b705aa044400942b99aae220a15bc0050a46114c03182b68557018c28d80050782148c22983a308ea0aac15bc85b160a004a155c5b7059e2bb214dc7e700ba216210ecb0510b504a60be8445039d00be0318a910909003627f83f10c22266a002c005033201640318129001a00bc291845304390a463f0829510a50876009814d8b962c02017c6dd10b500360a68129000a256c0bd884b06560fd4138802f001a0a1a0bdc27105f505360bd8004825329a4002c29102520012016c61102ae018c42583f501ce113401684848253055c0518431005a1e9c0ae402d8862055c016884a81470f0403183dd00e301c42424005800a00241e0852308a6018c42d80a305aa110c4298b4b08ea03f4062c21d13b1028e002800900c6216c22982d116de004a002c005018901c603188ff073500161488157061a01c43e2886f00c623b4053852308a6053415e80a305ce004c42582fd0606172c1fa883f025206440738881086222d446183f90bd22ab43c987990d6a1c343a28c2f11b20b540548089000a0a6a094c0a3060a35f2051c07102ae018c1e0898502ba1684051812909663472094c0e7025210c422784848523148c03182ab08ea0adc14c8807116a0a4442c80f504ea004a14cc2990bf90ade22980630fd21f9c2fe80f503261f3c15e8e1e855b212c181832907ea161c2d742ab87820e8c221854908a6018c15688ed11b2201c3f382d10522216407a82ab107d0ab622980630bfa184414c87e90f961f84168811b0f9e0aae2e882a5855e02b214cc29704ef01840c9427591da20fc164826c84e72c1432b426d91da230c3f385cb1aa5056e0ad88ec84c331ec4ae42578c1a0532129c4af0616174c46f40438a8211a4021834f0771044e0898a5a80d721642e087890df625cc5c789250bae21143d9857316560fcc5888115031e1a24342804d109e1254470806b0496164a11dc85700c6216a0eec78112e62e3c3c189bd12261e3431a808b05662f6c5ab8370813f2e9442c80a7013e213a071c1dd0742135c07182b6845b0d941bd4227997203f2112c025184229320f1c2d103c5087e1628334843b24bc20a4189976e062203fc5b900fd043e2ce810e84330b2c129419f865a067a106c9d50045020604d8080837711b40dd4027848e009a0f1c05d0d21065e1a188e4832310d40cb414b85fa052a0b3c5cb0c050556294856e828b09c41554133929603f2098c2670321008623b80208233134c0aa400985260022088c119002100ce019801081fb004442640ef8b5a169c44a8504816710c409840b18bae308c179860280eb036407e40218c1e288200ac071043d004600980210022008c00a80ef0e2222ba00ac02300220b3c00a82950b96218c3dc80750ff628dc3c6878302ce241c48b892f0bce0ecc4678021861a00442ee8023015618542c48785004202c203ac30d0022177401180ab0c2a0b3c00a82950b9613ec0be89070a4621d200ac8ff0215004600887fb116e044424e4011916e044441980230526004445785c30f121bec16c8075028a24a418b80150b2e1654291856b0bee) (ReplayFast.packedGroup 6 0x170c2ef87350ee61e043c6845308e6117c45785230a5e2b944b986350d2e040443e8025117a06c40b680b10832229c17a80a082030fc421789a109720ccc24385ad0ad609aa054c01301fe25ac40088d90022214c169883905ba0af44348b6f0b82117c3c1892f0eae284c46b85230d6209c440f868b10fa02a4173832b1292212a054c01110a6200413888d90b821e0435a80ad0306083c4e28097117a06841b28975031e32342ff80a881ff0044429896b05a620e42e882bd0ae2236207cc2fd107100b619c833b04b62562008c8d9061a00441838012802332e401687e10276004416588011c161b14075c967146d00b6075802d00220b2c0498cb910020904143897b150e10c2075ccb90011039e17888d0805b0044165845301ce11f446d80eb005a039c23e88db08a600441868291059603ae570801281cf039c65c880081cf00441498e168023004407381c31071039e07387e111b21ec417688dc81cf004406fc0930a9903363cc896714e1004606680df10721744161801112a6236206fc30d075a07d2066c30d019a037c04781f481bf0254066c1c111b502ee0ab861101cd02de3c089730f161cdc06880f880f707440c682f30afa08d411040678b821e043c587890d6a25cc39b86fb04ba2e3c3ec88ad0c8e14ec294871c80ab0a5c09e82610b91010e27c835b094d00fe1eb80428067009414b85c70d261cfa017c0090b9100a605b8012804f065408f400f874a065a000c001004600cc0044001800200bc0138111004600fc0078055062a17243c689170c6a00a403b8550805320b449d82c100c600a443f4055861e008a007c023001e1b2c02a400f8046003c03185c10f1a245c49d8066801f0c540118111061a003c2608db71229003e0118111001e042c2e4878d122e2d44033403f8002009c088803f0386057c02ac2cb1c7a0c7c03182490afd00fe0008023061e070c0884001805e009c0008111012a0154704810b02760b64144816b03020b2c01f87f50482083201fc02305020b2c09d8023122e18d45e78e2b019a1fcc400832700c6171c12387830f1626f439b8d0b007d015617681110806008c41687ef0b861e3448b863500ee0a1418a8e2b0286018c02a40778046024c06f810a800300bc0008026807f0bc41778647007e0b94271834f11a5000617682e700460d14056807b105a20e400085c300c61e040248583106900be0198027004602ec2e1811100ee018c011802f02161e3448b8515019b04ec10c8e2b0afd02ee011802700ee00bc085836f061a170c0a4878d0f16245c31a8737179e02ec247895d095e0c2c22985f50bee13042c4843d0c9638f44b1823705e206d205dc02f0216008c2e1878d122e2d44017810b0046170c3c68917029204443fe8835004638ac0e14077805e042c01182bd062a1934030402f804600bc03b80bb0193385c03040bb932a044203bc4b70221015641c8317107900be08880930381009e011811111b600cc40480090b861e043c68973122e009c02a8403004601dc18b802e80ef024c03b8687050901de17682c1063e093c017c02f11d1009e0138023006600242e187890df61e3434b8635122e1e2c3c0880911b604443f480770176100c011831716a2029205dc0230fd200242e1878d122e032461c87e90012202453580ba8193220c40480230012170c3c0878b0f1a245c31a86970f121bec3f4807711d20fc421780c90012033415e8a40819b07cc05684c506da2482064c2ed0177210412081c280ef1cdc4b988710f8e008c0a4807705de0bc4462848f095e0c2c06480bb049a06d205dc14913aa0af405d40c985e20bbc011871501c2093c1f28b5f162a2b7446940778292008c39b8871175a1e1c4628e45091e094c4f840278046044401988090012170c3c680270fd21a5c46d80251cbe01dc052c1c3108101de01180330012170c3c6802706021fa2013c023004e044401180330012170c3c689170f0225cc40480558126008c14288c5167a38b4343403399720442017c063004e23b2016ca910011009e013843101262a444ca82871012002415e816b16da170c120878d13aa1a5c0958a5e804f384c01940058c22018c229880902e6009c0ab800507e210d407388c51afa049c0928121130a1b5c06480cd030e08cc45b8083003a27a40d6400580c6009c404819302e6114c4418005086222dc46283f910f602b2002c1570c2200143d3883102ba00b40cf810f0779009e03188ed0fd20a64013806311da1fa414c80ad101205cc30884d3000a220c28282eb0b8e009445b878d08f611d434b8bef036608cc0c982e9033e0cfa013c0ad06da018c308880902e6009c45b847b08ea2fbc21783f1098a23b400285c7124208cc17480e709460c1419f40278026100c1f880ad09a6018c00284530222216c3088145101205cc26984030222216c47688710f8e371c2e3852d0a821e043c189130af6009c2d68233106234040c3818b0242046c46a87e905662102013c9130af6249440484d30806044442d84c510e21f1c2b584f30236062c42083411189001622980630b12148c00280eb002601540bd87c710e2046425e88db00e2216c0138373027602b41658ced0b86248c4ea81710f1a0bbc178824703da19e431380ff020601dc3104027804e05ec0318523000a03ac0098055097a)) (q (ReplayFast.packedGroup 6 0x16a42b580411189001600d8013000208ec027811300320044002825e809f02b400d80630032202403e80110016029c14c80130b8e1e0c4de8c0f12261e040b988710f8e000411d8611098a33b42a0811b1082175c07482b3184a235200cc01b0026000411d8019020500c600d861100c60fc40a280a3085e0e6c4d084b902a2128a00cc0ad0036004c000823b04e2002c045806301ea21042eb89b9033221c43e380110062220c027884b118a060c1b281d30dee083c04082790031013e0088351098a184402d8051009e05641fa818305ce024426d80890a5a121c498821e8123004c00887410e921ad449c83c70b7a35ba044c011098a004c2eb84db1396148c2a0852d02e207a407780d90ad607e40db403183261844138808b028a13fc0ba852303060cfc02989c5039604ac3958097003a05ac05a866b1431002e00d8013000208ec008809902ae022408984310126033c0188005001602ca044c0130036018c000823b013201f40088037000a20240798173015a018c44180111b82050203ec01b0026000405f823a8037004403e808900350026009801100121bba00dc07d0036104c009800111d219d442b401b80fa006c022c01105a23724009401b808a01f406580d3020e044c09180ad052e00440b9813d002613142e087810f1a1e0c3c589250c6a1a5c4de87370036342c4e583430121048e4048c5b08f2048c62d84811705048e30682f8822702ac30688b6820f034c065813d00fa029c0098001008a004442287b30a021fc42fe8a370f1a1e0c3c586350d2e26f439b8d0b015a02466078ac1139615043798197012229440c58cd881a701140698a630285040e0a1860d02d9034e02282268197011406580d30226040c08380ac82271f6c3f4860d1442264c4864107808a041c12b8995116d041e008817300fa011400982d305be1f1c43888b71082024c2eb88c5091e16ec13585c11506220c2bc87830a8210cc05b89bd08a61ce44e5410382061fea069c0cb008a004c00080fd10b60dcc28080ad00fa004404987b3108a004c142898f0636213c2eb848f0b7609ac2e08a830af2148c2a089e5016d032e06580d303320b7c424837c81a700dc3f440cb802601140998a9106e5011603e804501960b4409140cb808a041c03e80110196298c438814e819701f402280130022034c09e84650116157408981070b821e2c39b873110f20f5427f88c504e2183468b85b101960ce2069c013008a034c083414f90120a5c0a740d3827a1194045855d05be2312022c07d008a0b442708012808b041c0228a630fd10116083846500fa004c008803714c61f1c438880901a617043c1878b137a011439b8c0f118a123c63c80b7130e175446f41078026100c088807d0022041c351885a820f004c2018111020e04f4232808b0aba213a083c01306e62e3400984030222004403e88450f66034c232898f0bae041c03085c10f0626f40228c0f02bb02dc247884e820f0664009840302220ffa069c4650b82034c3c140fb8026008c05f885880fb004c008807d11da172c168846b054a016203ec01300462d52022c4610a820572007c2970b921e2c39b81bf027a250c2358783125e309c4de878d0cf218d452887911492041c007853d07d21c043218671008a03ec03e8d2e80730d4401c417b83c21fa201fc2dd09e22022015c5350f8e1fa4438813d0056170454183df0f021e2c3c4816b02e21ad439b86fb007e28cc64e8399061216442cb8215137221042b681e501b2229c08a81b682db32e40554143997222da04ec465011615ec13f409b82862162015c4c50a6a04f42e08a830f021e343c1878b0f1205c44928635122626f439b86fb09b623dc184809d05520d5401580850d9e02d436686810135027604e8b34811314fc168816c80eb1884044807482db11ac3f1415f952203f204dc1bd01360d9a0aec35309ed031607e84630189054e07c8010829f05cc045862d06a6119459f813d0b921e343c1878b0c6a244c4de873717b62d8c172822a82870f6c427400f88ae12c434a800f19910286235813d0b921e2c39b84b10f0624bc34a89130f1a18d40458b3f014206ec1e28bdb11bd040e08187ca827f0af428340a1852e11c4050412f8862024c49341278ab21f9a092c19900b1043e29f810e81db03b42f441218ad60a8208fc783122626f4314411986a217041e786530f05043e23880c48143022c050410b83320ffa081c061132904060e1883c81ff11cc29e8aec81f311c429880c4818f0c5406340cd9502213a050c5311b35026619087e8804f00dc17e81470132009c4ac409984ca0cda047cc7d03fd00b6254889d00590236306809880230044429856301421f84047801110a60a1416e808d11ae2364169873d10710236008885301421f8407c81570c22033400988d910960c141fa808d0862077a07cc01110a6033407c80cd05ce236400981531179033600980a10fc2004442980ff130a040415e80cc820302843f0801110a603fc4c28013066e04ac23588bd091e221c53840ff81421f84008885304e2098c3928830819b033463940a191b2028445785c10f06244c26788bc8143004442980a101fe004c46c8ccd057a184416e8ae5037102a62b985c115ae0dd2050c0ff0022214c4b582d31072174416e88d910d21efc00980a9052e) (ReplayFast.packedGroup 6 0xac002845308ba01c44fc801b02de22c2038c2dd1106008420e80c0807f00fc0158005002203e4038403f8056001416e803f00fb183c0164071855615fa037c5030f7900fe002803e80d7148c0bb405f9126013465f85910b260f9c11e838480af0d441cf85c6809f00ac020c00503c100ae00180fd0026044401580050a3a216c23885cb027e329a018c51d10b500ae001801302220014015885b00620d143f8403180260dcc00180fd022200ac002885b018e00c40cc809e8063004c1b9800301fa0044088802b047617043c6863501160a5c5ed87830f121bec4de89130f0225cc42d87b3108a0014018829f00ae148c36088931a1a10fc1a98041009b022c096836b17ea0fac46a40418f66211465f8a2f0b2608f4466403180260dcc07e80110b821e3431a808b052e1e0c3c486fb12261e044b981110f6621140258829025607745c78b57017a29240b781a715f62d7c1c4402b800603f4009837302220014008847100561fc40e780f9023215fc4d688470b8205341f884ff0f02148c2d581c5124a0482015c00301fa11c4009808b02220a5c0664003802600cc0828013009a00c4019819900be10c41b985fd0056004c00885c10f0624bc3c68635122e1e042ee82cf16a204ec2418bff182e03fc6878cd7179e0bc411488d30c8e0c74001827d172d00ae0188033009a004c02f843106e600442e0878d0f0624bc3c586eb0d2e18d43c089730e2a06642fe842f009e172c00288450f66213c42380250362010401582bd0ad203fc6878cd70e3a379c35588d502de2fec35780b104b2108c39d4041804a004400984c5008215941168579031623241a788bb092a27da02fc05f000a037a02fc013009a00cc0188199000a17f42e18783125e311c229847508f604346138b4b105215a4071405b97b62d5c453405385e615f40b3404f809a00442988013006200cc0cc8005009e114c58280df0bf9013e4b080110062013400985cb0066066400285fd158a070c5e6404d8066004c000885b000a154a022c0930a2100f600880130ae633b40cd8b10806b045c43f4033800a075a018ccb900c200ae00285148047213c1e488348033001400c813508010066003846300b2004c2bf8011022200143f881cf023200140e78013022226b42ee878508c6172c00888470e56031465380530a460af40d7820b0a3e161a003c007116e298c07e40078afe01640098111000a001c404808d0fe1001e00385c10f06244c0028011001602bc2684007800a15fc00c8a63110613fc2688007088d0066002800b868a216a004c2bb0f9d00160028045001100160028013002224dc00580050012004429a80190f8e21c4404801b0285006653180188037047c2e0400b8022001400989370032002c53188088017002c00d80ad028600442628013000a15cc00485350b821e043c18789150624944de86fb02e22c4426d85930b2235b40c7835304962da200dc0190016035a00cc0090b821e043c189bd015a004c000885b000a004429a8a1902e21d0c035898e802b00d41c6400b802a002c00c8a631189006600a800b0026000442740158026000400480050022005442d8809015a00dc015401594c6004c00080050012004429a88450f661fc408583730b821e043c587890d6a25cc39b86fb061225ac4c7813d04ba00545c78d0b03e1002e0088009000a004c5e481730a6a123c2e0882f0f021e0c3c4826b0e2a25cc4de86fb0aee27c400584dc802b00140098011098e0552005c3090b72109c0f58b148013004c0118859000a004443787c50012016402f806e801323b40048013004619d442c4009801222040028013002222d407d85cb00b205cc16881a280130dbc00880050a6a004c43787c501f6172c1688a9b0f3e1e643cd86a50e8a1bec004840300b205cc122805f11260c940fd8c0f09c60ec42bb869e801303ec00985cb000a00441688a9b0f361bec3cc87450f3e1a943c987c510de0dbc29a88b500b205cc122805f154e1dfc449832503f60ec4172857703b21a6c34e86210e0a01341cb80db17460f9a002c011000a00242bf820111ce002600880050a7e004c6dc80ad000a0b4400a88810f8a006c00586110012004c2e58011098a049403980251c6e0abc3a0874908be046c49286eb107e0ed44618365045a3214040857911910056008800500261a8c05680050036002c00a88b505a200c4039842f07e2184400985cb00220abc22989a10972054443284a2802b00240538013000a004429f85dd0589002e00580fd000a004c0828009014e006c00882d102c232e414c400b80260044082810f00090026004801300221a8c0024009803600243f38157001604bc45a400b80361844005800500e600442ee85cf02b6004c2e584710549002e00d81570016267c45a400b8036005444080050bba18442e7815b0026172c008853f06a211c400588c2802b005403881448013004c1b980090159002e1fc80ec801300140098105002214fc00580090a022a0a005c013020a004426280050a7e002c0af80110026100c088884708961702005c011000a14fc00d8013086a00f4168865f13ae0d2c55040058036004c000823b00fa0014209883b11d10016056801b0026000411d801100c6006440481730016029c03e82990c22131400288830a0a33b401985230466))) (q (q (ReplayFast.packedGroup 6 0x21c43e3848f095e0f5411f86e9006623a2060c28505a61f3a059c0330165019e23280e500cd015e1a58056807b244c2388d11007a19da05bc1d705a23732025c28b0f950086307802100962432059c61107e2058c01385b0816314e43f1400385be000a00fc01f0091010e03089568003010c000408f933a0002001c003011d02be0e68000814f25e400040a382f20002050c3950001027e1c18000813b10dc000409b880e0002049c359000101e6001807881232644000408d93160002044c1a90001021e2728000810b2894000408191fe000203ec313000101c62c2800080df04c4000406b89de000202fc3cd0001015e5e18000809f33e4000404d89d20002025c9550001011661e80008083129c000403f97d2000201ec699000100e60018544806713e4000403186be0002017c00306ad00b62768000804f0b54000401f89f6000200dc555000100660be800080230d6c000400f89fa0002005c6a10001001e14b8db4800b0614000400389a6000600080050026075c0824001800a000400381d7108900060018013061a000437a82cf06e631cc3cc896714d200ba003c00b001e001c02080fc801f002c0078003000a004c049851d050a356400c400f80160014022400b800e001400780fd05fe001c00780fd000a0b7405580030fb6004c45b84a508d6058c00582970ff613d4035814c8017000c235800701fa001416e801300162c143fd852302ee13d2007c003000a00cc007885b062a00442c484c10be631f4360401190ae003c42d801306e6001421e801300060d143f88315109e015422985f6801f004c1b98669000600140058cd30fe209bc414400b8022004c00185c30f161cdc3c1892f08d606fc0a686950752004400180130b861e0c4978c730f161cdc3c686970c6a1e044b9846b0016172c0038005027a003c3178bcf1a16034404288d502de037400d40198026000442d400b802636a4008400780060014009840302220064013800b000e007c42d84650a3a0dcc015c055109d007e00f8013004e000c20180190016001c232802b00aa2312015c019000a05ea00fc00b000a0234171400b8032001400f800b10e20d143f9400b804e17043c087151bf2002c00980270022000c2e087890df61e2c39b878312261e044b9840302220394232813d01162cd44d887d9156223dc2de80d1005632fc30182f70436084c10b8b5f0b26027426c81688057004c0138011000617043c08973172a2e3c072801f0f121bec2018111000a09545af88a6803f002c00980270006100c08882970136002c01382970b821e3431a80190056007c3e38137169100ae01385c10f0626f400c887106460c4200fc589000a007c17f80190006001425282691081007e00980270022000c2e0878d0c6a1e2437d8781001603840728783052e26f4489869712e62e3c5ca801f114600ac0b788b107fa021c13d874d02121124331401f8d06191c00f82511641002e00c8005005a002c1a487e8801700b400c8013080604440028041001500b60098027000617043c1891308ca293c3c587370f0200b43d580ad047e31e43ee402d8032004c2018111000a0104018402b854e228a005c00b0fe1009e00980050806044442c801905fe23b200cc0270032000c2318011005617043c18913149e00b414b80a0805b000c00985cb08c6006400885c10f06244c527814d0a7a14ac6ea87ab007202dc24787dc8057009c3f380030026022c231813d0aba230a013c0190006118c00985cb080604440088041108a1ecc42c8dd50b8205343c1852b0a7a00e40ae40198026172c2018003002201646ea80188037000c00980f71a06122c58188de8007006c00188b5000a156401380130006044400d88590fce172c2ee80050556368c3d188c2804f004c0018111003621640028027028e23b430781db05fa1d444ac833d091a080c0fb80c0804f006c41f80270592004c2eb8005024e00ac6a988c28057001400d80130006044442c82dd004e17740c98da2804f006c00980030222216400282dd11da183c28181f70be9006e0138003003600ac00280ab0c1e184445b88b3044600b414b87db02ca20cc60487930f3224943a280ad002600442b98d2b033a2822016c01b000600ac055860f116e18444598223004e170c3c486fb0f02249401e80ac804f000c00d802d116e00ac05586111166004c2e587fb002200140138833059228b2016c02b000a000c00d87fb01aa0dda00dc02b0006001401681530056000c002801b005b0aac209401b809e0264045803f052e00ac00d8a81000a0b7403e88c4803700ac00282dd08a6006c29180c10059006e237845d0026006c1b7804f0132022c008803f052e17243c18913176e1e3431a8bdb16921e2437d89bd0f0225cc02f402d88a6004c02780990116004401f8003052e17243c18913176e1e3434b86350f0225cc492802b000a0b74292802d00ae01340258337029608cc4628187035613644d9404d88de1174045829717b62d244ac820f015a229c0bf804c80af0bf4198804a8037013c04c808b002200fc14b85c90f06244c5db878d0c6a2f6c5a4878b0dd626f4015800500de0d4401289f900ae36546b7837f054605bc00d83fd168101be44180710c1e01ba00dc04f0132022c008803f052e17243c18913176e1e3431a8b49137a) (ReplayFast.packedGroup 6 0x1e0018105000204a42c4800504760dcc07e8471000e0b445b74007800601ac1a58be707a620a2002c003015a00040948845020a03f41b98005009617f42e287810f061e2c49289130e6e04f4448808b08ca0f6c2bd8017149100160018001000a03c400d85890032007c698802c800b000c00080fd06e60414002804b0bfa36d4448808b1376090c1a580330081001600185dd0f0a000407e83730032021c0f18589003e009c035826700de16a41dd8587001201440e3838107ed0006001858906e6041400080af000a0a5465c85c90f1a245c31a8007006a013403b87bb000604141b982950aa22d443434007800600140828373052a32e42e48783125e1e3431a8917000e0b345098543027638ac2418cd713aa2f3c3f980e6800f000c0028373000202bc65c8095000602b40828295059e2b8423985c90f0624bc66b8a130f1a18d409d8bcf122e120c5a88551051a0184011882d10560fb440188d2800b000c056810506e6000405780630806216c42385c10f061e2c49786eb19721fc40128005109e0d94116807110d500160568003197204142fe800100c6216c05788470b821e0c49788450b1202542a882bd15c233f466b84730072200c427400180060dcc0828005000e0a5465c800100160084064808c8043000c0008007000a0dcc65c800b0596006c08282950292114c24084790746142403e85c91c2e2a1c3c6878b0f5a1fcc3fa8237048e245c39b8c5d1a1601b4258400b800604141b982951c2e2022000c00306e600140038cb9020a0a540c080010aa6220c4048a370f1a245c31a8b5100ee1a1c1444007800600141b9810510b6002c3f8800700060414229802a8017000c04388a5000f023418d803e800b000c1b981050dea000c1b98105197217f43f885c51b6a04f4669878d030200042b48635108e162c14440038102004c0018007004200144764007800a000c04c800b008a001c2098a63000a00a44044007815a001400181d7000e270c31f8a8f009221c444188b71082020c2b988ed0bae17045cf826b0f021e0c3c4896705ea160c48986fb03de2eec159803a808b02b40058005000602640eb830d0b1202440c9861101ea01a4089805f014223b43e382bd1082202404582990bae00942e387810f1a1e0c35a83b50c6a244c11280b917b60acc57d8b8900f60752014c0ad000e00144418a37134a1e02002c0810026075c1688045000a02b402c81d70eee239a002c045000603d441f802900b21f9c43787c503ae00141438083001622d405682d10b962acc5f38b7d07a216e41fe834d0f26030c1da88d50af214bc3534045808a075c16889d3001602aa022c00303ae1844022805511cd011602280030c22002c2154029815a000c0eb800710be1ed43ea8881008a21fc07a806905a220b414c87f516de170c3b9845f07661e043c6852f0de625cc1da863500a6336402d40038026020400180bf00061f9c09e80071102172c23588c312ba013c397400380e602dc03a800314c602b4003802880eb02dc2c480910236017c3f488410bae01a44048a370f02013c4624073816e01cc53184a480e702b42c4809100be16ec462400391d2000c2094071874a0b446728cd700f101a600c827119ce01c202fc0071106024443f404f815a0d942478715124a25cc678842d138227c2026c57f00c6202200ac0ad004a15cc4928a0b06ca32ac00a8b130caa15d41ec403b801e253a01bc0ad0a72172c0548b9f07e6053411c824b022a110431589e2805f02b41088213007500762e585391b2d00560568715124a27dc2dc8c84801f2c34141400794c6001a006c0ad0ae604f42e487810f1a1e2449286350df6282c5e7823f0b29001e00980ad000e00340ab8435002a21c447687c7014e07844b588b7001e0af4169842b108215cc2eb801d1012091446285c1173e09ac3c0878d0f12259c1798487092a0ed433c86fb03de164c2ca853b07aa2bf437984bb00d2114c03a401d806e0032007c00d06da013a006c013015a00543f488ed10e21f1c003836f001622dc045800d10120a5c2e487810f1a1e0c3c481d7124a18d434b89130df62f6c007842b0ae609140bf8593076e14ec381807f0da600bc206400f8116001c1f886110066064c1b688c513660d2c042838b055a007405c80bd012e04ac1478aa9067d0036056801511da1fa400588b70116001c0078019001a01242b985c10f021e0c4928913009a13cc0c3808e802b020400a404f800e10d407983f100660efc05d844d09090056009800b002a013c0eb8055815a0b443bb8058809f002c00a88b5000e10ac059803305a209b4291805e802b0054022842a806302b423885cb173e0fcc2e0814d022a1e0c2938537122600c2022c4e703ad00c604584cf0311005600380b30c220b444e980aa801b021c027800d001308bc2c340078102001c47687e9118a00244048013052e0f6c45b8011027a01542e484530f021e343c586350e6e031400e80bd0106107a004c36d001e32e421c80310029001e022800900e6001c3ed87dd0b821e0c489892f1a362df404180c0800f004c0eb82d1000e37a2004c045001201ce46187e703ae0b440fe8012801311ac03985c10f0624bc613800880e701cc0eb82971b6a004a022c19900b232e400c846b08020b44058842b04e20112062c0ad0022)) (q (ReplayFast.packedGroup 4 0x3f4002808b0b8203c43c0878d0f061e244b389730c6a244c37d800f068e20a42eb82b3171e2cac17a81ef16d6229c38e824b02721c9c0338595093601940e484250169002600181050b9614e41688906800f000c0568001020a0dcc004805d052a04ec003855300160044404824f06320292008c003020a0004004837300ba0a5409d800b0302001c16789d5049e010a005c0030aa6041447482cf12460bb40804009800600040828373108a1ecc42b80070bfa1fc40c0800901fa022c2e287810f061e2c4898737001603c404e83150bee026c22984c10822015c3de400b800602b40828031047e06fa004c003020a215c2a9885b0b8600243c0878b0dd6002c0088089085e024c2a7829c8017000c3d98847002a213a003c003020a00041b981cf197203f404585c10f06244c00580f1013a0c542fb80070135002e00181050b821e0c045803c801302b400188570ae6041408e884e800f130422987bd08220d2c0514005800602b408285c10f0624bc3c089730f6615cc2e5801d015200dc0b3875704d600bc125849905ed000600180ad06e604142c4800101fa04a442287b3000a08ec2e58007009617f42e287810f1a1e0c49289730c6a244c04584710e6a19dc5ed83c5160a102c1688047007216e42bc826b09e6059c08a818d05ed) (q (ReplayFast.packedGroup 2 0x69442d800d001603f404585c50f021e343c18789124a18d434b89130df605fc5ed85950b26003c2948011148e089451c8afb031a0e22008c0ad07ce01fc380840b08ba1c72005c0ad000604142b9800b013e03ac3b8400b80060ad418d82b0800b000c05681050002215c2b987b3108a0dcc00380191972) (ReplayFast.packedGroup 1 0x408013000604141b98001000e001409d82cb1532000c14a857f034a2752002c003015a001c0008373020a21143d988570ae600142fe87f10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  intro h14 h44 h52 h58 h64 h66 h90 h91 h92 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3993,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1102,(R u57 Z2080 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z410,(R Z4111 u124 124),Z410,Z410⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2372,Z3498⟩,⟨(R u14 Z677 14),Z1582,(R (R Z2694 u115 115) u124 124),Z3690⟩,⟨(R u90 (R u66 Z907 66) 90),Z1857,Z2830,Z3858⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,Z1151,(R Z2169 u122 122),Z3321⟩,⟨⟨(R Z519 u27 27),(R Z4127 u124 124),(R Z519 u27 27),(R Z519 u27 27)⟩,Z1448,Z2412,Z3528⟩,⟨(R u71 Z745 71),(R Z1629 u64 64),(R (R Z2748 u113 113) u125 125),Z3733⟩,⟨Z976,(R u101 Z1901 101),Z2901,Z3880⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4063,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1193,(R u37 Z2278 37),Z3372⟩,⟨⟨Z577,(R Z4143 u107 107),Z577,Z577⟩,(R u14 Z1503 14),Z2486,Z3614⟩,⟨(R u14 Z773 14),(R Z1658 u92 92),Z2772,Z3775⟩,⟨Z1009,(R u101 Z1939 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3929 u115 115)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4082,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1215,Z2340,Z3427⟩,⟨⟨Z641,(R (R Z4159 u115 115) u124 124),Z641,Z641⟩,Z1541,(R Z2566 u58 58),Z3651⟩,⟨(R u1 Z821 1),(R u66 Z1758 66),Z2796,Z3818⟩,⟨(R (R Z1075 u69 69) u81 81),Z2029,Z3178,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3997,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1123,(R (R Z2138 u44 44) u58 58),(R Z3237 u59 59)⟩,⟨⟨(R u14 Z447 14),Z4115,(R u14 Z447 14),(R u14 Z447 14)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2383,Z3505⟩,⟨(R u7 Z713 7),(R u91 Z1591 91),Z2700,Z3707⟩,⟨Z918,Z1866,Z2859,Z3862⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4050,(R Z163 u2 2),(R Z163 u2 2)⟩,(R u71 Z1165 71),(R (R Z2193 u44 44) u59 59),Z3327⟩,⟨⟨Z549,(R Z4131 u127 127),Z549,Z549⟩,Z1463,(R (R Z2456 u44 44) u64 64),Z3545⟩,⟨Z754,Z1634,Z2757,Z3754⟩,⟨Z991,(R u37 Z1908 37),Z2907,Z3886⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4068,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1197,(R u37 Z2294 37),Z3385⟩,⟨⟨(R Z595 u92 92),Z4147,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u14 Z1510 14),(R u57 Z2497 57),Z3618⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),Z2780,Z3782⟩,⟨(R Z1020 u92 92),(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1222,(R u14 Z2344 14),Z3434⟩,⟨⟨(R u14 Z656 14),Z4163,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1555,(R (R Z2591 u113 113) u122 122),Z3656⟩,⟨Z833,Z1788,Z2804,Z3824⟩,⟨Z1083,Z2034,(R Z3183 u58 58),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4003,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u7 Z1135 7),(R (R Z2143 u44 44) u58 58),Z3310⟩,⟨⟨(R u66 Z481 66),Z4119,(R u66 Z481 66),(R u66 Z481 66)⟩,Z1411,Z2389,Z3510⟩,⟨(R u7 Z722 7),Z1608,(R u37 Z2712 37),Z3713⟩,⟨(R Z942 u27 27),Z1870,(R (R Z2880 u52 52) u64 64),Z3868⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4055,(R u66 Z181 66),(R u66 Z181 66)⟩,(R u71 Z1175 71),Z2262,Z3335⟩,⟨⟨Z557,(R Z4135 u115 115),Z557,Z557⟩,Z1471,(R (R Z2461 u44 44) u64 64),Z3585⟩,⟨(R u14 Z762 14),Z1642,Z2764,Z3759⟩,⟨(R Z995 u52 52),(R u37 Z1912 37),Z2911,Z3907⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1201,(R (R Z2325 u105 105) u125 125),Z3394⟩,⟨⟨Z599,Z4151,Z599,Z599⟩,(R u14 Z1520 14),Z2511,Z3633⟩,⟨Z794,Z1726,Z2786,Z3787⟩,⟨Z1025,(R u101 (R u71 Z1999 71) 101),(R u57 Z3112 57),Z3945⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4099,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1226,(R u14 Z2348 14),Z3443⟩,⟨⟨(R u14 Z665 14),(R Z4167 u127 127),(R u14 Z665 14),(R u14 Z665 14)⟩,Z1563,(R (R Z2615 u52 52) u59 59),Z3663⟩,⟨Z871,Z1819,Z2810,Z3828⟩,⟨Z1091,Z2054,(R (R Z3205 u122 122) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4009 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1145 7),(R (R Z2164 u105 105) u122 122),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z494,(R Z4123 u115 115),Z494,Z494⟩,(R (R Z1415 u26 26) u27 27),Z2401,Z3519⟩,⟨(R u71 Z736 71),Z1617,Z2722,Z3719⟩,⟨Z970,(R u101 Z1889 101),Z2887,Z3876⟩⟩,⟨⟨⟨Z185,Z4059,Z185,Z185⟩,Z1186,(R (R Z2272 u107 107) u124 124),Z3352⟩,⟨⟨(R Z570 u44 44),(R Z4139 u127 127),(R Z570 u44 44),(R Z570 u44 44)⟩,(R (R Z1496 u89 89) u125 125),Z2482,Z3608⟩,⟨(R u14 Z769 14),(R Z1654 u92 92),Z2768,Z3763⟩,⟨Z1000,Z1931,(R u57 Z2926 57),Z3921⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4076 u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1206,(R u14 Z2333 14),Z3410⟩,⟨⟨(R u14 Z609 14),(R Z4155 u124 124),(R u14 Z609 14),(R u14 Z609 14)⟩,(R u90 Z1533 90),Z2560,Z3642⟩,⟨Z804,(R Z1737 u2 2),Z2792,Z3801⟩,⟨(R Z1049 u5 5),Z2023,(R u57 Z3123 57),Z3950⟩⟩,⟨⟨⟨(R u1 Z395 1),(R Z4106 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1253 57),Z2361,Z3458⟩,⟨(R u14 Z673 14),(R Z1578 u27 27),Z2685,Z3670⟩,⟨Z903,(R (R Z1839 u44 44) u52 52),Z2817,Z3833⟩,⟨Z1097,(R u57 Z2067 57),(R Z3210 u122 122),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3994 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1106,Z2117,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z440,Z4112,Z440,Z440⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R Z2377 u78 78),Z3500⟩,⟨(R u14 Z678 14),(R u91 Z1584 91),(R (R Z2695 u115 115) u124 124),Z3691⟩,⟨(R u90 Z908 90),Z1862,Z2832,Z3859⟩⟩,⟨⟨⟨Z160,(R Z4014 u124 124),Z160,Z160⟩,(R u71 Z1158 71),Z2183,Z3322⟩,⟨⟨(R u91 Z525 91),Z4128,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1450,(R (R Z2434 u107 107) u127 127),Z3531⟩,⟨(R u71 Z748 71),(R Z1630 u64 64),Z2753,Z3737⟩,⟨Z978,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2902,Z3881⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4064 u127 127),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1194,(R u37 Z2281 37),Z3373⟩,⟨⟨Z579,(R (R Z4144 u107 107) u124 124),Z579,Z579⟩,Z1504,Z2487,Z3615⟩,⟨(R u14 Z774 14),(R u37 (R u1 Z1666 1) 37),Z2773,Z3776⟩,⟨(R Z1017 u92 92),Z1958,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3931⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4085,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1217,Z2341,Z3430⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R Z4160 u115 115),(R (R (R Z647 u69 69) u73 73) u78 78),(R (R (R Z647 u69 69) u73 73) u78 78)⟩,(R u90 Z1544 90),(R (R Z2567 u52 52) u58 58),Z3652⟩,⟨(R u1 Z823 1),Z1765,Z2797,Z3820⟩,⟨Z1076,Z2030,(R (R Z3179 u58 58) u64 64),(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z3998 u127 127),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1124,(R (R Z2140 u44 44) u58 58),Z3304⟩,⟨⟨(R u14 Z453 14),(R Z4116 u107 107),(R u14 Z453 14),(R u14 Z453 14)⟩,(R u91 Z1384 91),Z2385,Z3506⟩,⟨(R u7 Z714 7),(R Z1603 u127 127),(R u37 Z2703 37),Z3708⟩,⟨Z921,Z1867,Z2862,Z3863⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4051,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u71 Z1167 71),(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨⟨Z551,(R Z4132 u107 107),Z551,Z551⟩,Z1468,(R Z2457 u44 44),Z3546⟩,⟨Z758,Z1635,Z2758,Z3756⟩,⟨(R Z992 u52 52),(R u37 Z1909 37),Z2908,Z3895⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4069,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1198,Z2299,Z3386⟩,⟨⟨(R Z596 u92 92),(R Z4148 u115 115),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u14 Z1514 14),(R u57 Z2499 57),Z3619⟩,⟨Z778,Z1712,Z2781,Z3783⟩,⟨(R Z1021 u92 92),(R u37 (R u7 Z1974 7) 37),(R u57 Z3106 57),Z3940⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4093 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1223,(R u14 Z2345 14),Z3436⟩,⟨⟨(R u14 Z659 14),(R Z4164 u127 127),(R u14 Z659 14),(R u14 Z659 14)⟩,Z1556,(R (R Z2592 u113 113) u122 122),Z3658⟩,⟨Z864,Z1791,Z2806,Z3825⟩,⟨Z1087,Z2035,(R (R Z3184 u58 58) u64 64),(R Z3959 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4005,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u7 Z1137 7),Z2156,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R u90 Z482 90),Z4120,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1412,Z2392,Z3512⟩,⟨(R u7 Z723 7),Z1609,(R u37 Z2714 37),Z3715⟩,⟨(R Z943 u27 27),(R u37 Z1875 37),(R (R Z2881 u52 52) u64 64),Z3873⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4056,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1182,Z2264,Z3337⟩,⟨⟨Z558,Z4136,Z558,Z558⟩,Z1472,Z2462,Z3586⟩,⟨Z764,Z1646,Z2765,Z3760⟩,⟨(R Z996 u52 52),(R u37 Z1913 37),(R u57 Z2923 57),Z3909⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4073,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2329,Z3397⟩,⟨⟨(R u14 Z600 14),(R Z4152 u127 127),(R u14 Z600 14),(R u14 Z600 14)⟩,(R u90 Z1527 90),Z2541,Z3635⟩,⟨Z801,Z1729,Z2788,Z3789⟩,⟨Z1028,(R u101 (R u71 Z2000 71) 101),(R u57 Z3116 57),Z3946⟩⟩,⟨⟨⟨Z386,(R Z4101 u127 127),Z386,Z386⟩,Z1227,(R u14 Z2349 14),Z3446⟩,⟨(R u14 Z668 14),Z1568,(R (R Z2616 u52 52) u59 59),Z3665⟩,⟨Z877,Z1822,Z2811,Z3829⟩,⟨Z1092,Z2056,(R (R Z3206 u122 122) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1146 7),(R (R Z2166 u105 105) u122 122),Z3317⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,(R (R Z1417 u26 26) u27 27),Z2404,Z3521⟩,⟨(R u71 Z739 71),Z1618,(R u101 Z2729 101),Z3721⟩,⟨Z971,(R u101 Z1891 101),Z2890,Z3877⟩⟩,⟨⟨⟨Z186,(R Z4060 u115 115),Z186,Z186⟩,Z1187,(R (R Z2273 u107 107) u124 124),Z3353⟩,⟨⟨(R Z571 u44 44),(R Z4140 u107 107),(R Z571 u44 44),(R Z571 u44 44)⟩,(R (R Z1498 u89 89) u125 125),Z2483,Z3610⟩,⟨(R u14 Z770 14),(R Z1655 u92 92),Z2769,Z3764⟩,⟨Z1002,(R u101 Z1932 101),(R u57 Z2927 57),(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z334,Z4077,Z334,Z334⟩,Z1210,Z2335,Z3415⟩,⟨⟨Z612,Z4156,Z612,Z612⟩,Z1535,(R (R Z2562 u52 52) u58 58),Z3644⟩,⟨(R Z805 u78 78),Z1752,Z2793,Z3805⟩,⟨Z1051,Z2024,(R u57 Z3124 57),Z3951⟩⟩,⟨⟨⟨(R u1 Z396 1),Z4107,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1254 57),Z2366,Z3477⟩,⟨(R u14 Z674 14),(R Z1579 u27 27),Z2686,Z3675⟩,⟨(R u90 (R u66 Z904 66) 90),(R (R Z1842 u44 44) u52 52),Z2821,Z3835⟩,⟨Z1098,(R u57 Z2070 57),Z3226,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3995,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1113,Z2126,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u14 Z441 14),(R Z4113 u127 127),(R u14 Z441 14),(R u14 Z441 14)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R Z2380 u78 78),Z3501⟩,⟨Z705,(R u91 Z1585 91),(R (R Z2697 u115 115) u124 124),Z3694⟩,⟨(R u90 (R u66 Z910 66) 90),Z1864,Z2836,Z3860⟩⟩,⟨⟨⟨Z161,Z4015,Z161,Z161⟩,(R u71 Z1161 71),Z2188,Z3324⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),Z4129,(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,Z1451,Z2435,Z3534⟩,⟨(R u71 Z749 71),(R Z1631 u64 64),Z2754,Z3739⟩,⟨Z981,(R u37 Z1906 37),Z2903,Z3882⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4065,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1195,(R u37 Z2284 37),Z3382⟩,⟨⟨Z581,(R Z4145 u107 107),Z581,Z581⟩,(R u14 Z1508 14),(R u57 Z2490 57),Z3616⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),Z2776,Z3778⟩,⟨(R Z1018 u92 92),(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4087 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1219,(R u14 Z2342 14),Z3432⟩,⟨⟨(R u14 Z653 14),(R (R Z4161 u115 115) u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,(R Z1550 u78 78),(R (R Z2588 u113 113) u122 122),Z3653⟩,⟨(R u1 Z825 1),Z1773,Z2799,Z3821⟩,⟨Z1077,Z2031,(R (R Z3180 u58 58) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4001,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1128,(R (R Z2141 u44 44) u58 58),Z3305⟩,⟨⟨(R (R Z464 u2 2) u26 26),(R Z4117 u107 107),(R (R Z464 u2 2) u26 26),(R (R Z464 u2 2) u26 26)⟩,(R u123 (R u91 Z1387 91) 123),Z2386,Z3508⟩,⟨(R u7 Z719 7),Z1606,(R u37 Z2706 37),Z3710⟩,⟨Z924,Z1868,Z2863,Z3864⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4053,(R u66 Z178 66),(R u66 Z178 66)⟩,(R u71 Z1171 71),(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨⟨Z552,Z4133,Z552,Z552⟩,Z1469,(R (R Z2458 u44 44) u64 64),Z3550⟩,⟨(R u14 Z759 14),Z1636,Z2760,Z3757⟩,⟨(R Z993 u52 52),(R u37 Z1910 37),Z2909,Z3899⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4070,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1199,(R u101 Z2304 101),Z3388⟩,⟨⟨(R Z597 u92 92),Z4149,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1515,(R u57 Z2503 57),Z3620⟩,⟨Z790,Z1723,Z2783,Z3784⟩,⟨(R Z1022 u92 92),(R u101 (R u71 Z1988 71) 101),(R u57 Z3110 57),Z3941⟩⟩,⟨⟨⟨Z360,Z4095,Z360,Z360⟩,Z1224,Z2346,Z3437⟩,⟨⟨(R u14 Z661 14),(R Z4165 u124 124),(R u14 Z661 14),(R u14 Z661 14)⟩,Z1557,(R Z2593 u122 122),Z3660⟩,⟨Z865,(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),Z2807,Z3826⟩,⟨Z1088,Z2036,Z3199,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1139 7),Z2158,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z4121,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,Z1413,Z2394,Z3514⟩,⟨(R u7 Z725 7),Z1611,(R u37 Z2716 37),Z3716⟩,⟨(R u91 Z948 91),(R u37 Z1885 37),(R (R Z2884 u52 52) u64 64),Z3874⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z4057 u107 107),(R u66 Z183 66),(R u66 Z183 66)⟩,Z1183,Z2267,Z3339⟩,⟨⟨(R Z568 u44 44),(R Z4137 u124 124),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1473,Z2476,Z3589⟩,⟨Z765,Z1647,Z2766,Z3761⟩,⟨Z997,(R u37 Z1914 37),(R u57 Z2924 57),Z3915⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4074 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1203,Z2330,Z3401⟩,⟨⟨(R u14 Z602 14),(R Z4153 u115 115),(R u14 Z602 14),(R u14 Z602 14)⟩,Z1528,Z2547,Z3637⟩,⟨Z802,(R Z1734 u2 2),Z2790,Z3791⟩,⟨Z1032,Z2011,(R u57 Z3117 57),Z3948⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4104,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1228,Z2356,Z3452⟩,⟨(R u14 Z670 14),Z1569,(R (R Z2618 u52 52) u59 59),Z3666⟩,⟨(R u90 Z901 90),Z1825,Z2813,Z3830⟩,⟨Z1094,Z2057,(R (R Z3207 u122 122) u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨Z141,Z4011,Z141,Z141⟩,(R u7 Z1148 7),(R (R Z2167 u105 105) u122 122),Z3318⟩,⟨⟨Z500,Z4125,Z500,Z500⟩,(R (R Z1418 u26 26) u27 27),Z2406,Z3524⟩,⟨(R u71 Z740 71),Z1627,(R u101 Z2736 101),Z3722⟩,⟨Z972,(R u101 Z1895 101),Z2891,Z3878⟩⟩,⟨⟨⟨Z187,Z4061,Z187,Z187⟩,Z1189,(R (R Z2274 u107 107) u124 124),Z3357⟩,⟨⟨(R Z572 u44 44),(R Z4141 u107 107),(R Z572 u44 44),(R Z572 u44 44)⟩,Z1500,Z2484,Z3611⟩,⟨(R u14 Z771 14),Z1656,Z2770,Z3767⟩,⟨Z1003,(R u101 Z1933 101),(R u57 Z2928 57),Z3925⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4078 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1212,(R u14 Z2336 14),Z3424⟩,⟨⟨Z618,(R Z4157 u127 127),Z618,Z618⟩,(R u90 Z1537 90),(R (R Z2563 u52 52) u58 58),Z3645⟩,⟨(R Z808 u78 78),(R u66 Z1753 66),Z2794,Z3806⟩,⟨Z1058,Z2025,Z3158,(R Z3952 u107 107)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4108,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1256 u26 26) u27 27),Z2367,Z3479⟩,⟨(R u14 Z675 14),(R u91 Z1580 91),Z2689,Z3677⟩,⟨(R u90 Z905 90),(R (R Z1843 u44 44) u52 52),Z2824,Z3839⟩,⟨Z1100,(R u57 Z2074 57),Z3227,(R Z3991 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z3996 u124 124),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1120,Z2135,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z444,Z4114,Z444,Z444⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2382,Z3503⟩,⟨(R u7 Z710 7),(R u91 Z1590 91),(R (R Z2698 u115 115) u124 124),Z3696⟩,⟨Z917,Z1865,(R (R Z2858 u115 115) u127 127),Z3861⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z4016 u127 127),(R Z162 u2 2),(R Z162 u2 2)⟩,(R u71 Z1163 71),(R (R Z2191 u44 44) u59 59),Z3325⟩,⟨⟨Z546,(R Z4130 u127 127),Z546,Z546⟩,Z1459,Z2450,Z3543⟩,⟨(R u71 Z751 71),(R Z1632 u64 64),Z2755,Z3752⟩,⟨Z982,(R u37 Z1907 37),Z2906,Z3883⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4067,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1196,(R u37 Z2291 37),Z3384⟩,⟨⟨(R Z593 u92 92),(R (R Z4146 u107 107) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1509,(R u57 Z2493 57),Z3617⟩,⟨Z776,(R u37 (R u1 Z1677 1) 37),Z2777,Z3780⟩,⟨Z1019,(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3935⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4089,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1221,Z2343,Z3433⟩,⟨⟨(R u14 Z654 14),(R Z4162 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,Z1553,(R (R Z2589 u113 113) u122 122),Z3654⟩,⟨(R u1 Z828 1),Z1787,Z2802,Z3823⟩,⟨Z1082,Z2033,(R (R Z3181 u58 58) u64 64),(R Z3957 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4002,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1129,(R Z2142 u58 58),Z3306⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z4118,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2388,Z3509⟩,⟨(R u7 Z720 7),Z1607,(R u37 Z2710 37),Z3712⟩,⟨(R Z938 u27 27),Z1869,Z2869,Z3866⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4054,(R u66 Z179 66),(R u66 Z179 66)⟩,(R u71 Z1174 71),Z2260,Z3333⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,Z1470,(R (R Z2460 u44 44) u64 64),Z3555⟩,⟨(R u14 Z761 14),Z1641,Z2762,Z3758⟩,⟨(R Z994 u52 52),(R u37 Z1911 37),Z2910,Z3901⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4071 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1200,(R u101 Z2311 101),Z3390⟩,⟨⟨(R Z598 u92 92),(R Z4150 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u14 Z1516 14),(R u57 Z2506 57),Z3632⟩,⟨Z791,Z1724,Z2784,Z3786⟩,⟨Z1023,(R u101 (R u71 Z1997 71) 101),(R u57 Z3111 57),Z3944⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4097 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1225,(R u14 Z2347 14),Z3439⟩,⟨⟨(R u14 Z664 14),(R (R Z4166 u124 124) u127 127),(R u14 Z664 14),(R u14 Z664 14)⟩,Z1562,Z2606,Z3661⟩,⟨Z868,Z1818,Z2808,Z3827⟩,⟨Z1089,Z2051,Z3200,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1143 7),Z2161,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z493,(R Z4122 u115 115),Z493,Z493⟩,Z1414,Z2395,Z3515⟩,⟨(R u71 Z733 71),Z1612,(R u37 Z2719 37),Z3718⟩,⟨(R (R (R Z966 u67 67) u81 81) u115 115),(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u52 52) u64 64),Z3875⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,Z1184,(R (R Z2270 u107 107) u124 124),Z3351⟩,⟨⟨(R Z569 u44 44),Z4138,(R Z569 u44 44),(R Z569 u44 44)⟩,(R (R Z1495 u89 89) u125 125),Z2478,Z3591⟩,⟨Z768,(R Z1653 u92 92),Z2767,Z3762⟩,⟨Z999,(R u37 Z1915 37),(R u57 Z2925 57),Z3918⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4075,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1205,Z2332,Z3403⟩,⟨⟨(R u14 Z605 14),Z4154,(R u14 Z605 14),(R u14 Z605 14)⟩,(R u90 Z1531 90),Z2551,Z3641⟩,⟨Z803,(R Z1735 u2 2),Z2791,Z3792⟩,⟨(R Z1046 u5 5),Z2022,(R u57 Z3118 57),Z3949⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4105,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1229,Z2358,Z3454⟩,⟨(R u14 Z671 14),(R Z1574 u27 27),(R (R Z2619 u52 52) u59 59),Z3668⟩,⟨(R u66 Z902 66),Z1831,Z2815,Z3832⟩,⟨Z1095,Z2059,(R (R Z3209 u122 122) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4012 u115 115),Z158,Z158⟩,(R u7 Z1149 7),(R (R Z2168 u105 105) u122 122),Z3319⟩,⟨⟨(R Z514 u27 27),(R Z4126 u124 124),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1447,Z2408,Z3525⟩,⟨(R u71 Z742 71),(R Z1628 u64 64),(R u101 Z2742 101),Z3724⟩,⟨Z973,(R u101 Z1896 101),Z2898,Z3879⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4062 u124 124),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1191,Z2276,Z3359⟩,⟨⟨Z576,(R (R Z4142 u107 107) u115 115),Z576,Z576⟩,Z1502,Z2485,Z3613⟩,⟨(R u14 Z772 14),(R Z1657 u92 92),Z2771,Z3769⟩,⟨Z1006,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3927⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4079,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1213,(R u14 Z2339 14),Z3425⟩,⟨⟨(R Z625 u5 5),(R Z4158 u115 115),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u90 Z1539 90),(R (R Z2565 u52 52) u58 58),Z3647⟩,⟨(R u1 Z814 1),(R u66 Z1754 66),Z2795,Z3816⟩,⟨(R (R Z1072 u69 69) u81 81),Z2028,Z3166,Z3953⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4110,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u90 Z1331 90),Z2369,Z3483⟩,⟨(R u14 Z676 14),Z1581,Z2692,Z3689⟩,⟨(R u66 Z906 66),(R (R Z1844 u44 44) u52 52),Z2829,Z3854⟩,⟨Z1101,(R u57 Z2076 57),Z3231,Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
