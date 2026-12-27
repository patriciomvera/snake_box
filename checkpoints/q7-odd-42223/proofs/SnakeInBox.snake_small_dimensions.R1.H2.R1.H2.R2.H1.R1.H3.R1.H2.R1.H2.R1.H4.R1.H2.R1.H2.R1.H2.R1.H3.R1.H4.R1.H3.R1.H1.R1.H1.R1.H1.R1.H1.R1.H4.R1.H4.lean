import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2475663 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107372568) (lf 286725) (lf 286725)) (lf 1908873) (lf 53331750395921) (lf 139104396091597)) (node (node (lf 1187975) (lf 1695811) (lf 1187975) (lf 1187975)) (lf 3691405331) (lf 123709622493385) (lf 16443547861)) (node (node (lf 87421443301523) (lf 138553766936676) (lf 87421443301523) (lf 87421443301523)) (lf 96114251522628260181950494) (lf 140202833862875) (lf 141304224686305)) (node (lf 2214797329) (lf 1646665) (lf 9003074085041038983332) (lf 3244383))) (node (node (node (lf 4630585349) (lf 16107536428) (lf 4630585349) (lf 4630585349)) (lf 11611234445) (lf 6107603027) (lf 132507192090855)) (node (node (lf 11879456905) (lf 17046683715) (lf 11879456905) (lf 11879456905)) (lf 34638307581975) (lf 14832853203) (lf 8255266875)) (node (lf 17593863929864) (lf 4362584096) (lf 123710025212121) (lf 3350935)) (node (lf 1008911880453079184) (lf 8560262138234951729288) (lf 1908841) (lf 11543085063))) (node (node (node (lf 319495) (lf 138550679928886) (lf 319495) (lf 319495)) (lf 12819226795) (lf 50583239688212) (lf 141303419314353)) (node (node (lf 12013707411) (lf 15033172047) (lf 12013707411) (lf 12013707411)) (lf 549471593488007194) (lf 68725987057749) (lf 68727664902236)) (node (lf 2214813717) (lf 1613893) (lf 9445746397715736690848) (lf 3195163)) (node (lf 6778298403) (lf 1794255) (lf 7449976939) (lf 1105999))) (node (node (node (lf 13490069641) (lf 12885450816) (lf 13490069641) (lf 13490069641)) (lf 11879686289) (lf 51682885648406) (lf 2007267)) (node (node (lf 5704425477) (lf 16107864148) (lf 5704425477) (lf 5704425477)) (lf 35738356244535) (lf 1008927827197329612) (lf 140204310388959)) (node (lf 10805829787) (lf 125907571875973) (lf 59930162520133) (lf 3227973)) (node (lf 56628540203047) (lf 15906513101) (lf 68726792478765) (lf 17046683655)))) (node (node (node (node (lf 1106053) (lf 102266124582956) (lf 1106053) (lf 1106053)) (lf 10994736874783114616866) (lf 12396644407632502259728) (lf 139104127590573)) (node (node (lf 1433735) (lf 14362001475) (lf 1433735) (lf 1433735)) (lf 12550824099) (lf 1008925627905638552) (lf 16577781975)) (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 140200686117023) (lf 140202833862815) (lf 1157564759124213952)) (node (lf 6509830161) (lf 468418346611163204) (lf 495453140528414790) (lf 3178861))) (node (node (node (lf 4630683653) (lf 105565330604086) (lf 4630683653) (lf 4630683653)) (lf 3288719403) (lf 102157552558725185994768402) (lf 140203907735727)) (node (node (lf 14027202705) (lf 116561655005256) (lf 14027202705) (lf 14027202705)) (lf 34088551759894) (lf 16846151899) (lf 16980599003)) (node (lf 10805780629) (lf 12953575601) (lf 123710025179345) (lf 3326217)) (node (lf 3422855203) (lf 630851) (lf 7047258185) (lf 12482723847))) (node (node (node (lf 1368199) (lf 13087752250) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 119311307415701) (lf 9445818464107209818288)) (node (node (lf 7748434236364146507923) (lf 15435874383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824107) (lf 8389402717) (lf 16980599021)) (node (lf 50579682574348) (lf 46734143692805) (lf 7181475939) (lf 3211559)) (node (lf 6778298373) (lf 1925339) (lf 8255299691) (lf 14362001415))) (node (node (node (lf 9887797121270329483268) (lf 13893107776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833297) (lf 9076798002144061571270) (lf 2023651)) (node (node (lf 116558232961156) (lf 125358687682646) (lf 116558232961156) (lf 116558232961156)) (lf 35738356211759) (lf 53332690034775) (lf 9445881521099734106334)) (node (lf 10671579287) (lf 125908377182341) (lf 486445941139456068) (lf 3195211)) (node (lf 15503515811) (lf 15906611405) (lf 68726792233005) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 109962706092076) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 132506252353737) (lf 9298240007368015970476)) (node (node (lf 3288473613) (lf 15301640259) (lf 3288473613) (lf 3288473613)) (lf 409636) (lf 1794139) (lf 2056315)) (node (lf 7896026205551422750854) (lf 140200551833775) (lf 9371954918371161129118) (lf 3195139)) (node (lf 53330676293657) (lf 114912455614661) (lf 131407277777095) (lf 3285391))) (node (node (node (lf 13221601413) (lf 12214460470) (lf 13221601413) (lf 13221601413)) (lf 7449468971) (lf 14698602707) (lf 8855513644349823500462)) (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (lf 1499289) (lf 9224371956933029675162) (lf 17114816699)) (node (lf 1269787) (lf 565315) (lf 123709890961617) (lf 3211535)) (node (lf 11208532131) (lf 745539) (lf 132506789404873) (lf 548871))) (node (node (node (lf 40133852274697) (lf 116560715481146) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 9002984002601856041108) (lf 1007699)) (node (node (lf 5704425491) (lf 16912449615) (lf 5704425491) (lf 5704425491)) (lf 16980123835) (lf 8389369933) (lf 9445872513900345131228)) (node (lf 2214846487) (lf 97926090784102505085681668) (lf 15504023779) (lf 3309867)) (node (lf 125905692565667) (lf 6241787981) (lf 16846266603) (lf 15301640199))) (node (node (node (lf 112159850864772) (lf 125357211287616) (lf 112159850864772) (lf 112159850864772)) (lf 132504104607889) (lf 9076798002144061472918) (lf 2056403)) (node (node (lf 30238650343447) (lf 139652339056726) (lf 30238650343447) (lf 30238650343447)) (lf 69823350956063) (lf 53332690001951) (lf 9445881518900173848766)) (node (lf 14966579351) (lf 1630279) (lf 486445941139210276) (lf 3178833)) (node (lf 8486322024707295297670) (lf 778319) (lf 139104396091627) (lf 109961363914776)))) (node (node (node (node (lf 1597603) (lf 117659287601196) (lf 1597603) (lf 1597603)) (lf 59926403964965) (lf 8265082710607389065360) (lf 69826438324271)) (node (node (lf 3288604689) (lf 1966147) (lf 3288604689) (lf 3288604689)) (lf 294932) (lf 6241869851) (lf 8389615675)) (node (lf 144128933447761928) (lf 1581121) (lf 53332622934048) (lf 3260675)) (node (lf 123705863905425) (lf 119310502109321) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702699) (lf 51132995624981) (lf 132507192107185)) (node (node (lf 5570224147) (lf 14227767375) (lf 5570224147) (lf 5570224147)) (lf 279255615845777434) (lf 6510321755) (lf 68727732019293)) (node (lf 120409073901723) (lf 1614019) (lf 9445746397716005191888) (lf 3326223)) (node (lf 8338730055520019054755) (lf 1695949) (lf 16175145189) (lf 13422362631))) (node (node (node (lf 110511187370117) (lf 126456320278586) (lf 110511187370117) (lf 110511187370117)) (lf 12953460911) (lf 52232641470487) (lf 679987)) (node (node (lf 1677893637) (lf 117661971955796) (lf 1677893637) (lf 1677893637)) (lf 138551351525548) (lf 123709890928845) (lf 69827176546398)) (node (lf 4228112411) (lf 125907840344261) (lf 15504007331) (lf 3326257)) (node (lf 125905692565637) (lf 7315497029) (lf 9224444023324234498218) (lf 1966087))) (node (node (node (lf 647185) (lf 139650862661696) (lf 647185) (lf 647185)) (lf 417827) (lf 119311441764505) (lf 1728691)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 69823216672815) (lf 105784551419033653416149022) (lf 141304359002305)) (node (lf 4362346527) (lf 127008023060679) (lf 9003074085041039229092) (lf 3227987)) (node (lf 1908903) (lf 1827023) (lf 139104127639725) (lf 117657945423896))))) (node (node (node (node (node (lf 548869) (lf 138548666662936) (lf 548869) (lf 548869)) (lf 1044931881714614408) (lf 53331750363153) (lf 139104396091565)) (node (node (lf 1302673) (lf 1597519) (lf 1302673) (lf 1302673)) (lf 12550856883) (lf 123709622493337) (lf 17114783975)) (node (node (lf 118207768879251) (lf 139653278580836) (lf 118207768879251) (lf 118207768879251)) (lf 140200686117051) (lf 123710025195679) (lf 141304224686273)) (node (lf 4362346521) (lf 44535120453701) (lf 1892455) (lf 3277151))) (node (node (node (lf 1409392645) (lf 138550008840236) (lf 1409392645) (lf 1409392645)) (lf 15906218125) (lf 5704933395) (lf 140203907735787)) (node (node (lf 14026940553) (lf 17047249022) (lf 14026940553) (lf 14026940553)) (lf 34088551858214) (lf 16846135515) (lf 8255135803)) (node (lf 88520954929301) (lf 35738289045536) (lf 123710025212113) (lf 3178761)) (node (lf 1335331) (lf 8560262142083443769480) (lf 7047274597) (lf 11543830572))) (node (node (node (lf 581639) (lf 139650191573046) (lf 581639) (lf 581639)) (lf 16040452267) (lf 119311307530437) (lf 9445818464107210014928)) (node (node (lf 14161191059) (lf 15034081376) (lf 14161191059) (lf 14161191059)) (lf 12819325107) (lf 6510321749) (lf 8389492828)) (node (lf 6241394709) (lf 46734412161093) (lf 9445746396616225063072) (lf 3244315)) (node (lf 3020201989) (lf 1925327) (lf 7315742819) (lf 1695879))) (node (node (node (lf 13490135177) (lf 13087801408) (lf 13490135177) (lf 13490135177)) (lf 16174686381) (lf 47834259308566) (lf 2007251)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 35738356244527) (lf 1135030266232520908) (lf 140204310388927)) (node (lf 10805829783) (lf 125908377247941) (lf 59930162520101) (lf 3211591)) (node (lf 10846928735012479320070) (lf 14832738501) (lf 68726792429645) (lf 17046757502)))) (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 123709085556937) (lf 130307497500845)) (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 12550824083) (lf 977398781112287384) (lf 16577781943)) (node (node (lf 118209782210711) (lf 16913399932) (lf 118209782210711) (lf 118209782210711)) (lf 140200551866551) (lf 140202699612375) (lf 1157564758318907584)) (node (lf 6510092321) (lf 468414498119122952) (lf 495453140528414758) (lf 3244397))) (node (node (node (lf 4630814725) (lf 12214362166) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 14430150867) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 117661166649416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653868811560468630) (lf 14967070875) (lf 16980598971)) (node (lf 10805780617) (lf 1581217) (lf 123710025179297) (lf 3178765)) (node (lf 6644080675) (lf 876621) (lf 132506789404901) (lf 12483354682))) (node (node (node (lf 1630343) (lf 109963645616186) (lf 1630343) (lf 1630343)) (lf 8781505959783715651750) (lf 9003002018649834406084) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 15436734566) (lf 1220629) (lf 1220629)) (lf 12550758555) (lf 68725718556749) (lf 17249050861)) (node (lf 50579682525196) (lf 55530236715013) (lf 6778806307) (lf 3227943)) (node (lf 10773348923200854310916) (lf 1053962173398220994) (lf 7449960491) (lf 14362402902))) (node (node (node (lf 95117487743109) (lf 116561118134336) (lf 95117487743109) (lf 95117487743109)) (lf 12953460881) (lf 8191327264458147414166) (lf 2023635)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 35738356211743) (lf 69825498701915) (lf 9445881521099734106302)) (node (lf 12819095707) (lf 7822338331541218279556) (lf 486445941139456036) (lf 3244363)) (node (lf 15503581351) (lf 1695823) (lf 13429720636300764741676) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 11543371820) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 123709085524113) (lf 9298226494919463764140)) (node (node (lf 2214731785) (lf 15302418532) (lf 2214731785) (lf 2214731785)) (lf 409620) (lf 6376104027) (lf 8523849851)) (node (lf 1253401) (lf 140200551833759) (lf 9371950412022486253726) (lf 3219847)) (node (lf 53330676293649) (lf 110514274869385) (lf 131407143297191) (lf 3309935))) (node (node (node (lf 11074183301) (lf 13893025846) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 14430134419) (lf 9372022478413690945710)) (node (node (lf 3422724115) (lf 16107765832) (lf 3422724115) (lf 3422724115)) (lf 1581209) (lf 1810525) (lf 16846250171)) (node (lf 10404369013426501148690) (lf 581699) (lf 141302345474257) (lf 3244303)) (node (lf 12013838499) (lf 876611) (lf 16175145191) (lf 1597447))) (node (node (node (lf 9739988966106397196292) (lf 117660227125306) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1369121227842879504) (lf 9003002017000365523092) (lf 1007667)) (node (node (lf 5704425491) (lf 16913129596) (lf 5704425491) (lf 5704425491)) (lf 16980074669) (lf 123709890978005) (lf 2089087)) (node (lf 4228128799) (lf 97926681079912863791333380) (lf 15772459235) (lf 3178801)) (node (lf 11611185285) (lf 7315529805) (lf 15906726059) (lf 15301927012))) (node (node (node (lf 112161729912964) (lf 126456722931776) (lf 112161729912964) (lf 112161729912964)) (lf 1466419) (lf 9076798001593970114710) (lf 2056371)) (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 69823216705591) (lf 69825498701855) (lf 9408965512754617893054)) (node (lf 14966841503) (lf 56630687899719) (lf 130307497681093) (lf 3244369)) (node (lf 11879637157) (lf 909391) (lf 132507057873069) (lf 10201194520)))) (node (node (node (node (lf 873787397950718084) (lf 123156845821996) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055082509) (lf 8855446076609906966672) (lf 69826438291503)) (node (node (lf 5436088337) (lf 1966275) (lf 5436088337) (lf 5436088337)) (lf 1499191) (lf 6376087635) (lf 8523833451)) (node (lf 17593863946260) (lf 35738356162593) (lf 436900847076114464) (lf 3285391)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 9076843046387410583718) (lf 3219847))) (node (node (node (lf 1105927) (lf 125356540198966) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 50583239802948) (lf 132507192074449)) (node (node (lf 5570256915) (lf 14228774996) (lf 5570256915) (lf 5570256915)) (lf 549473243359494186) (lf 68725718605909) (lf 68727664902236)) (node (lf 120409073868947) (lf 1630403) (lf 8302034753247350751392) (lf 3211543)) (node (lf 1351717) (lf 1679555) (lf 15638241481) (lf 13422878792))) (node (node (node (lf 13490004101) (lf 16107651130) (lf 13490004101) (lf 13490004101)) (lf 16174686383) (lf 47834326425623) (lf 67076786634802)) (node (node (lf 5704458261) (lf 123159530176596) (lf 5704458261) (lf 5704458261)) (lf 16912957612) (lf 139103322218709) (lf 69827176546366)) (node (lf 4228112407) (lf 112713432342661) (lf 15772442787) (lf 3277119)) (node (lf 1026915284114751620) (lf 7315628109) (lf 1941613) (lf 1966215))) (node (node (node (lf 647199) (lf 13422362691) (lf 647199) (lf 647199)) (lf 417811) (lf 123709622509769) (lf 9224480056518695862450)) (node (node (lf 84022336846697872777953286) (lf 139653010145376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216672799) (lf 105785658228184424664121374) (lf 141304358904033)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 8707908163813707907236) (lf 3342675)) (node (lf 15637733513) (lf 1958095) (lf 139104396091621) (lf 123155503644696))))) (node (node (node (node (node (lf 548899) (lf 139648178307096) (lf 548899) (lf 548899)) (lf 1400875) (lf 12396576851988690042896) (lf 132507057627309)) (node (node (lf 1433745) (lf 14227767363) (lf 1433745) (lf 1433745)) (lf 12282388643) (lf 119311307448473) (lf 17114783959)) (node (node (lf 118208171548823) (lf 16108011622) (lf 118208171548823) (lf 118208171548823)) (lf 140200686117047) (lf 140202833862871) (lf 141304224555201)) (node (lf 6509830169) (lf 40136939708425) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 2483134469) (lf 139649520484396) (lf 2483134469) (lf 2483134469)) (lf 8707655931444491223180) (lf 6107619411) (lf 140203907735783)) (node (node (lf 11879587985) (lf 13422420040) (lf 11879587985) (lf 11879587985)) (lf 34088551858198) (lf 14832853147) (lf 17114833147)) (node (lf 10268893321) (lf 4362469408) (lf 141302345490653) (lf 3211529)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 57731273498697) (lf 12214255623))) (node (node (node (lf 1122439) (lf 105565599039546) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 121510330785989) (lf 9445818464107210014896)) (node (node (lf 10403111059) (lf 15301640271) (lf 10403111059) (lf 10403111059)) (lf 12819325099) (lf 68725987057741) (lf 17249050875)) (node (lf 17593931038732) (lf 55530505183301) (lf 1859683) (lf 3277083)) (node (lf 6778363941) (lf 1794243) (lf 8255283307) (lf 14227767303))) (node (node (node (lf 7379382255801213173892) (lf 109964048269376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751766673) (lf 51682885550102) (lf 2007219)) (node (node (lf 117108257235077) (lf 139652204838996) (lf 117108257235077) (lf 117108257235077)) (lf 35738356244511) (lf 1135028616763703500) (lf 140204310257855)) (node (lf 12819112095) (lf 117111747289221) (lf 55531981545509) (lf 3227975)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 68726792429613) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 11543273516) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 132506252353741) (lf 139104127393965)) (node (node (lf 927837191354318982) (lf 15033172035) (lf 927837191354318982) (lf 927837191354318982)) (lf 837769598262853778) (lf 1008925627905540248) (lf 16577650871)) (node (node (lf 6715326495144419672198) (lf 17047617662) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200551866543) (lf 140202699579551) (lf 3162371)) (node (lf 35736342700049) (lf 468418346611163144) (lf 468430992672604198) (lf 3211631))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 14698586323) (lf 140203773485231)) (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (lf 1581239) (lf 14698569883) (lf 17114816747)) (node (lf 14563877001) (lf 17248559281) (lf 123710025113761) (lf 3195149)) (node (lf 2886000675) (lf 745551) (lf 128108608659657) (lf 12885426183))) (node (node (node (lf 1122313) (lf 12482895930) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 8117540287063797563540) (lf 9445818463007429755056)) (node (node (lf 1677893651) (lf 1966159) (lf 1677893651) (lf 1677893651)) (lf 9224227823600260169882) (lf 6241820749) (lf 17249050845)) (node (lf 1302559) (lf 55531042086981) (lf 7181492323) (lf 3309863)) (node (lf 11611185315) (lf 1679437) (lf 16040960235) (lf 15033171975))) (node (node (node (lf 112711552868493) (lf 117660629778496) (lf 112711552868493) (lf 112711552868493)) (lf 16174817457) (lf 9076798002144061571222) (lf 2023603)) (node (node (lf 30238247673875) (lf 16107880534) (lf 30238247673875) (lf 30238247673875)) (lf 69823350956087) (lf 53332690034719) (lf 9445881521099733975230)) (node (lf 14966579355) (lf 8412634141899923931268) (lf 468429893160960036) (lf 3260747)) (node (lf 15503646887) (lf 663631) (lf 13429788191944845393964) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 13892943916) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 132505178546321) (lf 1957999)) (node (node (lf 3288473609) (lf 15435874371) (lf 3288473609) (lf 3288473609)) (lf 3355738132) (lf 6241869907) (lf 8389615723)) (node (lf 18143619768341) (lf 7084410014100092207262) (lf 1843297) (lf 3227907)) (node (lf 123705863954585) (lf 114912455614601) (lf 9076870068535266394310) (lf 3342703))) (node (node (node (lf 13221666949) (lf 116560447045686) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 14698569875) (lf 132507192107241)) (node (node (lf 5570207763) (lf 138551887888456) (lf 5570207763) (lf 5570207763)) (lf 12886392984) (lf 53332555817045) (lf 16846119099)) (node (lf 102815008776339) (lf 680003) (lf 123709890896033) (lf 3260687)) (node (lf 11476983971) (lf 876635) (lf 15638257865) (lf 1105987))) (node (node (node (lf 9740205138888510980100) (lf 123157785346106) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702701) (lf 9003002018649834291348) (lf 811091)) (node (node (lf 204821) (lf 17046683727) (lf 204821) (lf 204821)) (lf 16980123821) (lf 139103322218715) (lf 69827243663423)) (node (lf 6375612447) (lf 97926681115943859833552900) (lf 15369789603) (lf 3244337)) (node (lf 15369347237) (lf 5436448781) (lf 16846282987) (lf 15435874311))) (node (node (node (lf 139271) (lf 16107700288) (lf 139271) (lf 139271)) (lf 450611) (lf 123709622509781) (lf 1859795)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 69823216705583) (lf 69825364451415) (lf 141304359002353)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 130307497435301) (lf 3293521)) (node (lf 1450151) (lf 1712335) (lf 139104127639781) (lf 13892780056)))) (node (node (node (node (lf 1409359877) (lf 125355869110316) (lf 1409359877) (lf 1409359877)) (lf 59926672416805) (lf 1728595) (lf 13503516619794991923246)) (node (node (lf 5436219409) (lf 16912449603) (lf 5436219409) (lf 5436219409)) (lf 34638307680279) (lf 6376087579) (lf 8523833435)) (node (lf 13745371906056) (lf 35738289045536) (lf 53332622835744) (lf 3293443)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 9076870068535266164902) (lf 10200743943))) (node (node (node (lf 73735) (lf 126456051843126) (lf 73735) (lf 73735)) (lf 16040468655) (lf 50583239802900) (lf 132507192074417)) (node (node (lf 10134659219) (lf 14362001487) (lf 10134659219) (lf 10134659219)) (lf 549473243359494170) (lf 6241869909) (lf 8389607532)) (node (lf 102265185853586) (lf 1728707) (lf 9445746397716005191840) (lf 3277079)) (node (lf 3020202019) (lf 1794253) (lf 16175145161) (lf 647175))) (node (node (node (lf 10268844169) (lf 138550948364346) (lf 10268844169) (lf 10268844169)) (lf 132504104607919) (lf 52232641372183) (lf 2023669)) (node (node (lf 172037) (lf 125358553464916) (lf 172037) (lf 172037)) (lf 16913006764) (lf 139103322218701) (lf 69827176415294)) (node (lf 6375596055) (lf 125908377215173) (lf 1876069) (lf 3350935)) (node (lf 1368103) (lf 14027432133) (lf 68726792478821) (lf 16912449543))) (node (node (node (lf 647215) (lf 13423370312) (lf 647215) (lf 647215)) (lf 3959873587) (lf 123709622509721) (lf 16980549861)) (node (node (lf 84023517438318590189256710) (lf 126459138850916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 96111964126363120197550110) (lf 105785658223678075989245982) (lf 141304358904001)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 9003056068993060733092) (lf 3162463)) (node (lf 1450149) (lf 1712209) (lf 132507057823949) (lf 125354526933016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100067101294636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831877675) (lf 12396644407632502292496) (lf 139104127590605)) (node (node (lf 1302663) (lf 14228676692) (lf 1302663) (lf 1302663)) (lf 12282388627) (lf 123709622395033) (lf 17114783927)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 140200686117039) (lf 123710025162911) (lf 141303419248833)) (node (lf 4362346513) (lf 44535120437257) (lf 61029808136231) (lf 3342687))) (node (node (node (lf 2483200005) (lf 102266795671606) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 5839151123) (lf 132507192058031)) (node (node (lf 14027071633) (lf 13893173320) (lf 14027071633) (lf 14027071633)) (lf 30239925518358) (lf 14967070931) (lf 16980599019)) (node (lf 88520954912905) (lf 1581247) (lf 123710025212065) (lf 3293449)) (node (lf 2885984291) (lf 647245) (lf 7047274569) (lf 12214919222))) (node (node (node (lf 1237127) (lf 12482797626) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 117112149942421) (lf 8892402629997261095088)) (node (node (lf 14161207443) (lf 15302516836) (lf 14161207443) (lf 14161207443)) (lf 12819325083) (lf 6510321741) (lf 139105067180253)) (node (lf 50579682574356) (lf 55531042054213) (lf 6913040483) (lf 3178789)) (node (lf 55528357404677) (lf 1925315) (lf 7449960547) (lf 14228185172))) (node (node (node (lf 3020038157) (lf 12885549120) (lf 3020038157) (lf 3020038157)) (lf 132504104607917) (lf 122609976533143) (lf 2056439)) (node (node (lf 83572884127876) (lf 123159664394326) (lf 83572884127876) (lf 83572884127876)) (lf 69823350956091) (lf 1826911) (lf 140203773386943)) (node (lf 14966595743) (lf 125907840311429) (lf 59930162274341) (lf 3162443)) (node (lf 11745419427) (lf 13758931085) (lf 59930162339885) (lf 100065759117336)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 132505178579089) (lf 8855504637150434525356)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 3422855189) (lf 1008925627771322520) (lf 1144050110474928310)) (node (node (lf 7895918115861830975622) (lf 139654889193596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200551866527) (lf 8265145767599913156766) (lf 3187075)) (node (lf 53328528744465) (lf 468418346611146760) (lf 495452590436827174) (lf 3244399))) (node (node (node (lf 13221568645) (lf 109963377180726) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 14295916691) (lf 140203773452463)) (node (node (lf 1543675923) (lf 125357748158536) (lf 1543675923) (lf 1543675923)) (lf 12953510041) (lf 16846119067) (lf 17114816731)) (node (lf 7969714099905612644488) (lf 1597507) (lf 141302345490593) (lf 3162383)) (node (lf 3422871587) (lf 876623) (lf 15638257893) (lf 12886007872))) (node (node (node (lf 40133852209157) (lf 13893058618) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622125) (lf 9003002018649834406036) (lf 1007715)) (node (node (lf 172051) (lf 1966287) (lf 172051) (lf 172051)) (lf 12953542829) (lf 8389369941) (lf 16980484317)) (node (lf 2214846491) (lf 55530505150469) (lf 6913024035) (lf 3326247)) (node (lf 15369281699) (lf 5436448837) (lf 15906726115) (lf 15033491552))) (node (node (node (lf 112711552835717) (lf 123158187999296) (lf 112711552835717) (lf 112711552835717)) (lf 16174686353) (lf 9076770979996205891734) (lf 2056419)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 69823350956079) (lf 69825498701911) (lf 9445881521099197104318)) (node (lf 12819095703) (lf 8412670172895966150788) (lf 486444291670442020) (lf 3342667)) (node (lf 127005875298467) (lf 647239) (lf 132507057873125) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 116559775957036) (lf 1597587) (lf 1597587)) (lf 59926672416811) (lf 132506252353681) (lf 69826438324327)) (node (node (lf 5435957257) (lf 15436636262) (lf 5435957257) (lf 5435957257)) (lf 3355738132) (lf 8255152219) (lf 8389615707)) (node (lf 13745439023113) (lf 9371810785588483047582) (lf 53332622934096) (lf 3252619)) (node (lf 123708011454623) (lf 119310502125705) (lf 9076870068535266394278) (lf 3252619))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 1744981) (lf 132507192107217)) (node (node (lf 3422740499) (lf 139651399532616) (lf 3422740499) (lf 3422740499)) (lf 1531963) (lf 68725987057755) (lf 2072701)) (node (lf 120407194820755) (lf 811075) (lf 123709622460577) (lf 3293455)) (node (lf 12013854883) (lf 12175328519692063703106) (lf 132506789388489) (lf 1597575))) (node (node (node (lf 10268778629) (lf 125356808634426) (lf 10268778629) (lf 10268778629)) (lf 132503030849709) (lf 1761367) (lf 811059)) (node (node (lf 5704458261) (lf 17047347326) (lf 5704458261) (lf 5704458261)) (lf 12886425772) (lf 139103053766869) (lf 69826438225983)) (node (lf 2080595991) (lf 117111747322053) (lf 15772475619) (lf 3309873)) (node (lf 15369281669) (lf 6241755205) (lf 16040943787) (lf 15436144742))) (node (node (node (lf 253969) (lf 138551351017536) (lf 253969) (lf 253969)) (lf 483379) (lf 119311441764553) (lf 1859763)) (node (node (lf 47832446984211) (lf 16107962464) (lf 47832446984211) (lf 47832446984211)) (lf 69823216705567) (lf 69825364418591) (lf 141304359002337)) (node (lf 2214846489) (lf 98531217785703672605851654) (lf 9003074085041039229124) (lf 3342673)) (node (lf 1368201) (lf 1695943) (lf 130307900350637) (lf 116558433779736)))) (node (node (node (node (lf 2483101701) (lf 126455380754476) (lf 2483101701) (lf 2483101701)) (lf 11879686315) (lf 5839167571) (lf 13503584176538449985582)) (node (node (lf 10805715081) (lf 16913031292) (lf 10805715081) (lf 10805715081)) (lf 30239992635415) (lf 14967087323) (lf 8523833403)) (node (lf 17593863946248) (lf 4362584112) (lf 53332488618016) (lf 3326211)) (node (lf 864779649745617040) (lf 8560226109437932765320) (lf 9076870067985174806694) (lf 10201653272))) (node (node (node (lf 188423) (lf 16107618358) (lf 188423) (lf 188423)) (lf 11745452199) (lf 46734747664404) (lf 132507057660081)) (node (node (lf 10403094675) (lf 14362992726) (lf 10403094675) (lf 10403094675)) (lf 549473243359428634) (lf 8389369947) (lf 8389607516)) (node (lf 119857371898002) (lf 1859779) (lf 9445746397716005126304) (lf 3326231)) (node (lf 55528357404707) (lf 1925325) (lf 1925227) (lf 1695751))) (node (node (node (lf 110511187435657) (lf 139650460008506) (lf 110511187435657) (lf 110511187435657)) (lf 12953460909) (lf 51682885648454) (lf 2056437)) (node (node (lf 696341) (lf 126458065109076) (lf 696341) (lf 696341)) (lf 1564735) (lf 139103053717709) (lf 69826371108926)) (node (lf 6375858207) (lf 117111478853765) (lf 59930430972003) (lf 3178821)) (node (lf 56628540137507) (lf 14832771277) (lf 59930565189677) (lf 16912539772))) (node (node (node (lf 9961593105864873607174) (lf 647235) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405347) (lf 119311441666201) (lf 16980549845)) (node (node (lf 84023517546408279781031942) (lf 16107995236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 96114251527134608856825886) (lf 123710025195735) (lf 141304358772929)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 9003074083391570215076) (lf 3211615)) (node (lf 1908901) (lf 53331750395977) (lf 132507057823917) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x244647f85a31209 0x1a489c35d0895 0xa4c0e481c1019e 0x146248ac2750522) (w 0xa9248bc4b909d2 0xbac48cc4610cb2 0x118a48dc0f909e2 0xf1c00d491d81ea)) (q (w 0x1ab435783ca878f 0x176433486e8923f 0x132428b49218c46 0x151c32d84591247) (w 0x249615285b9115e 0x249e16a82d30629 0xedc2f1834f0ad1 0x1c4c3888769000e))) (q (q (w 0x1fc2dc8731115e 0x246c0f081df01ee 0xc0c43282a3054a 0x1a6434a86971096) (w 0x249c45a89250c9e 0xff420b85a1115a 0x23c13486490c8a 0x229443d87b90106)) (q (w 0xd3e41788ab05be 0x94c39787990ea5 0x249e04c892580fe 0xa8c18f832103c2) (w 0x24ae13186449253 0x24b645287b91251 0x2340a6830910ca 0x1eec4538275069e)))) (q (q (q (w 0x85437782df0d0a 0x1a0c4588687105e 0x3e4152434f8dd2 0x219413e892f9252) (w 0xd3c18683071096 0x1bbc16f88a50f72 0x1a0c45886851156 0x1ba4343882f042a)) (q (w 0x212c34c86bc869f 0x24ba499c30d1263 0x22943dc86bd0ca6 0x21941818930925f) (w 0x28e05182029263 0x176c10a82df125d 0x22c434288ab1262 0x1a1c41785db0d06))) (q (q (w 0x1ba41a78603116a 0x1c8438f434f8dde 0x3dc3b7871f800e 0x1a5c1eb82a5076e) (w 0x71c0df86530d2a 0x15ac2b486bd0d86 0x24be2f285470b46 0x23420b84c91159)) (q (w 0xf2c25984b102d6 0x17f42f789330d86 0x16e4322864b0bb6 0x229c43e831f049a) (w 0x24bc457866b0f76 0x1a0c458834f1022 0x1a144558687105e 0x229437486ef05be))))) (q (q (q (q (w 0x192a497c7b910f6 0x1af2498c41704de 0x103c1e549338bb6 0x12cc32489210962) (w 0x1afc10281310bb6 0x1a6415d82bd0d7a 0x234425827104fa 0x219418483070606)) (q (w 0x1eec453887d125e 0x20bc37782df0cd6 0x1fc2207c6e90d0e 0x9f415280f50566) (w 0x1bbc16f83031096 0x1a1c41786851156 0x136c368492f8dd2 0x248416282d6926b))) (q (q (w 0x1b4426a84dd0796 0xd3c37788a710fa 0x197420788b5125e 0x1e5c3b549218dd2) (w 0x24de00383b70e2a 0x22bc2a381c50ad5 0x22c449085db0bf6 0x22d41a788110d06)) (q (w 0xc521a7c6e9081e 0xc82490c083010a 0x24ee16f89398316 0x24bc1a788ad10ca) (w 0x136c20c434f8dde 0x75c1ee826f06d6 0x15dc36886450c86 0x168c45785fb0af2)))) (q (q (q (w 0x103c45a834f0b42 0x197433486831162 0xd3e453887d0dd2 0x103e26a84dd0795) (w 0x24be182830b05ad 0xa9249ec2750529 0x137c1e5493f81d6 0x9d4149494189ae)) (q (w 0x251613b82909287 0x20444a3c1c5115d 0x22a24a4c6030bf6 0x1b444a0894b81be) (w 0x9dc14882931292 0x229c43e830b1096 0xa4a4a6c34f0c46 0x2504454894f81be))) (q (q (w 0xa424a8c8a710fa 0x9d44a886d11292 0x188c4a68949905e 0x1c5c38a494d869e) (w 0x25343764951800e 0x1c443cd8730929b 0x19ea4a9c00700fe 0xb8449c4955886a)) (q (w 0x2534343894892af 0xeda4a4c34f0c46 0xc3c42586a10d46 0x1dac03f808f011a) (w 0x1c5438987170e62 0x7241a680070e22 0x21ec3dc856b0ad2 0xd363dd88a7114a)))))) (q (q (q (q (q (w 0xf6c38787890bd9 0x159c003843b0e1a 0x171414881c50392 0x3e40f081df069a) (w 0xa94151865b01ee 0x1adc43d87b9083e 0x9d42d1854705be 0x22ac49f8472869b)) (q (w 0xdf43148275069a 0x198c3dd88a710fa 0x22c416f867f1152 0x19f4457834f0c4a) (w 0xd364a4865d0dda 0x212c2f6c277129d 0xd34417830b0d47 0x197433f86ed1152))) (q (q (w 0x60c190434d9292 0x252620b853e927f 0x5d44a4818b1159 0xb7c35f84b30642) (w 0x229c3dd8313011a 0x2194185884b0d32 0x6441904949860a 0x134c26c83ca929b)) (q (w 0x256e13b829292b3 0x18a434389490dd9 0x25261a688b5069e 0xc7a4aec5ff0af1) (w 0x24a415d86bd042e 0x1ee44328315029a 0xadc4178275114a 0x11ca0a6c2df0d32)))) (q (q (q (w 0x36c45588a90856 0xa9414980eb01ea 0x21f41be82b30fe2 0x1eec16f882f04ea) (w 0x18a4376814d114e 0x25241a786251162 0x1fc24afc34d116a 0x14f4241896181aa)) (q (w 0x252c453887d12b2 0x113c159848c9297 0x1afc25984c11152 0x674046448d915a) (w 0x12344a58959832e 0x1eec45382930196 0x55c10c892c891b 0xaec15e82910d7a))) (q (q (w 0x123443282e1054a 0x257c32e866b0d0a 0x22c431186290d32 0xd3445a834f0c4a) (w 0x55e4a4882f04ea 0x113c496c12d0569 0x77413188a90406 0x196c2c588110872)) (q (w 0x15e44578547038a 0x1af435f85db0966 0xa440dd8615091a 0x20bc13a82930196) (w 0x1c5c38a89148873 0x22bc2f183b70ed6 0x21ec3dc85db0af2 0x12360dd882f114a))))) (q (q (q (q (w 0x14f445484c11159 0x251a4a5c4b3089e 0x98c31c88110af2 0x251e0dd86690cba) (w 0x1234361892d1295 0x9d414980cb0522 0xacc4b0448d905e 0x251c101848d125b)) (q (w 0x1a5434b858b03ba 0x197430a84390c9e 0xa440dd82930cd2 0x80a21cc82f04ea) (w 0x1af4327858b03ba 0x29c04f864d0bb6 0x6d60da81f0891b 0x6d4101812b0569))) (q (q (w 0x12340468161059a 0xa4419281bb049a 0x10e40ba832b10ca 0x229c33686850dc6) (w 0x188c31486150f76 0x22d41a786251162 0x25244178275069a 0x1fc221cc1571096)) (q (w 0x6ec08a820300ba 0xa4c19081dd04de 0x219415182a50522 0xb7c1878303011a) (w 0x45613a87bb114e 0x454376866b0871 0xd3c31481571096 0x258208ac949105e)))) (q (q (q (w 0x404064415780ba 0x19ac165820b0036 0x4d400d44398cda 0x10e4246c2cd0372) (w 0x55c046896100ae 0x1eec453887d0196 0x714408866d0cd2 0x22bc0fd82910526)) (q (w 0x71414841578b72 0x123403783ca83f7 0x1be1658139044a 0x178c2ee8491076d) (w 0xd041b285690796 0xb3421c82210072 0x1c5438b876b00de 0x1ee406f89151152))) (q (q (w 0x229c43e88a510f6 0x204433686690f76 0x1be065827503f6 0x94c03f82eb063d) (w 0x1c3c38987530e62 0x23c48a870d0e22 0x1ee4149806f011a 0x1eec45388a510f6)) (q (w 0x219415a827503f6 0x7740fd8811059e 0x151c2c581e102ae 0x20bc13a85b9115e) (w 0x6ec148406f9162 0x20bc13a806f02af 0x9d4496829280df 0xd9626485188597))))))) (q (q (q (q (q (q (w 0xc840a882191251 0xb8435e82a50576 0x1a6414882cb10ca 0x1ee4376806f1096) (w 0x188c3148615114a 0xd3445a86251162 0x18f44a4882f04ea 0x1be1a781150c6a)) (q (w 0x1fc2c480f906e9 0x22bc39887630a8e 0x1c38885b90e26 0xa8c05781e103be) (w 0x229443d87b9054a 0x9c046808f0597 0x229c0a682930612 0xb7c41782750f76))) (q (q (w 0xa4c01382ca829b 0x212c187808d011e 0x9d43dd88a7029a 0x9d414882df105e) (w 0x185408a806f105e 0x189445889490c52 0x1be1a688b5069e 0xa9419081511251)) (q (w 0x1fc3908738822b 0x176c25986c2829b 0x1cbc3cc87228597 0xc9221cc07f00aa) (w 0x133c21e448d8306 0x254a38ac41f0e27 0x7840ef802704a2 0xc7c19080af02a2)))) (q (q (q (w 0xa9415182910526 0x23208ac275022a 0xb7c08a47178332 0x229443d87b90dda) (w 0x2194158882f1162 0x4561a786250566 0x6ec2bc85ff05b9 0x45432e86690522)) (q (w 0x20bc2d18275115e 0x16841a688b10562 0xd3c312806f0566 0x45626786be80df) (w 0xd36071842f089d 0x11b21a7c42b08d1 0x31408647218856 0x16bc2cb473982d2))) (q (q (w 0x16e445948b18aa2 0x1462494c579122b 0x251e261892d8316 0xc7a4a4c42b08dd) (w 0x136c227494b85da 0x1cc43cd876892bf 0x1b724b0c07f076e 0x5b409f496385e6)) (q (w 0x259e136864a92cb 0x6a4b4c7050a85 0x3224b5c8490f56 0x38c00d496d885e) (w 0x25c6208854292df 0x25ce3e388bb0119 0x15b24bac6750895 0xe8a4bbc5470b46))))) (q (q (q (q (w 0x221c00d49798822 0x25ee2618440910f 0x25f60ea85bb0405 0x25fe405826d1041) (w 0x25fc12f826310e9 0x1d063cd874084bf 0x11b24bfc3790b35 0x1c1c32649818d0a)) (q (w 0x107c21f49838822 0x15544b78450930b 0x113a4b7c6810cea 0x9640464987885a) (w 0x8ec0b2808c84b3 0x262e13a82a29313 0x6c19c833b0741 0xc1434386ea931b))) (q (q (w 0x26462de8874931f 0x15f20f3c1e70405 0x1afa4c9c68106ba 0x179435e49958d32) (w 0x11ba4ccc693132f 0x1b424cdc3790d12 0x1baa4cec6a50cfa 0x1a94368499f8c4a)) (q (w 0xf941f186d09343 0x150c0b3819e9347 0x180c32649a58a72 0x1b424d4c263134f) (w 0x15e24d5c5db0966 0x18242bc49ad8bf6 0x26c62a88576935f 0x26ce18383090119)))) (q (q (q (w 0x26d635386a90795 0x113a4dbc40b0a85 0x13bc36e49b98cea 0x26f604a83249377) (w 0x26fe28286850dd9 0x7414c49c18dee 0x27162fd88749387 0xc3c04649c790e2)) (q (w 0x1da41db49c9861a 0x27362aa85789397 0x1afa4e7c35d0aed 0xbcc15249d18ca6) (w 0x18a412d864a93a7 0x275e32986dc93ab 0x10fa4ecc69f0575 0xe224edc2930cb2))) (q (q (w 0x14424eec38b012e 0x15a20b6c16d0956 0x78a4efc5c10b8e 0x1a4c35e49e1834a) (w 0xdfc2da837a93c7 0x279e3cd871093cb 0xeda4f4c5470ad5 0x232387c70f0ece)) (q (w 0x97404649eb882a 0x16f432649ed84e2 0x267e352899e93df 0x165a4f8c66f0dd5) (w 0xe824f9c62503da 0x114202cc05906be 0x7b42cd49f581ca 0x27e62a9857693ef)))))) (q (q (q (q (q (w 0x96c04649fb8bde 0x27fe216844a93fb 0x11a2500c1750641 0x1652501c4ff0862) (w 0x190a502c6210aae 0x28263118a078be2 0x15f2505c10508d9 0x283634081d706d2)) (q (w 0x15441ae85ad0af9 0x28462168452941f 0x232509c3630895 0x1d6a50ac167014a) (w 0xc0450bc7350f22 0x129409f4a1980fe 0x286e06d8298894b 0x1af250ec4d71421))) (q (q (w 0xa9a50fc56b0c9e 0x166a510c03f0082 0x154434483790b5a 0x1c5e0ca87169447) (w 0x1b42512c3610af9 0x19f43378553081e 0x289e0ee858c881f 0x1c6e1db871b0ed9)) (q (w 0x1db647d87011219 0xc92514c26d0c99 0x17b442f4a2b82ea 0x10fa516c6ab0d4a) (w 0x16bc2bc4a2f81b6 0x28ce1a084409463 0x261251ac3470881 0x64408d4985868e)))) (q (q (q (w 0x28e62a38568946f 0xeda51dc41f0875 0x16ac2bc476b8ed6 0x28fe381890c947b) (w 0xc92520c41f0879 0x7741514a438316 0x9f417082a2948b 0x292608180c8948f)) (q (w 0x120c2a183dd0895 0xa4a525c6710cbe 0x293e13b8a4d81aa 0x1a94528c6ab10be) (w 0x29560e2894494a7 0x240c16a81fb1049 0x21e4338845306c6 0x5d452588fb0316))) (q (q (w 0x235c4da82771282 0x1a9c355885f1146 0x239452988050cbe 0x256a525c6a5145a) (w 0x217c5258a538196 0x210a525c6a50d56 0xc841708a578562 0x296e065829294b3)) (q (w 0x292c52c4a5d88a6 0x292e35286ab10be 0x217a52cc5470b11 0xb5441286ab14aa) (w 0x292e3528a4b10f2 0x240c1b18a5308a5 0x217c338865f1496 0x23944a089b50d56))))) (q (q (q (q (w 0x235c35388a3145a 0x6ec4a249418d4a 0x181c1b1857f1497 0x1aac42f866f0cbe) (w 0x228c51688e5136a 0x19324dac6a511ae 0x1cc403f4a5f87ba 0x250452888048e63)) (q (w 0x3d408d49418d4a 0x2986170893e94a3 0x147a531c6c51281 0xdcc2c64a65830a) (w 0x29a607a82a494cf 0xa54535c6590879 0x29be1a38a3894db 0x29c607880ed12a5))) (q (q (w 0x10f2539c2750521 0x130421e4a758ca2 0x29e61a3843e94ef 0x115253dc6530d81) (w 0x482226c44d0cc6 0xb7c155445581b6 0x11b41cb847294fb 0x29fe1708320872f)) (q (w 0x12c24cbc699132d 0x9d41534a8189ae 0x2a162e6864a9507 0x1afa3b7c76f076d) (w 0x2a2634c8a878992 0x37c535ca6b0525 0x2a3630086d09517 0x1652547c6670cba)))) (q (q (q (w 0xa8a548c6830c4a 0x1e5c3b04a9385be 0x1e6438680068ec3 0x2a5e34986dc952b) (w 0x2a6621284e908bd 0x27de32e866113ed 0x19840f586270b2d 0x82c0dc4a9b8cba)) (q (w 0x19f40eb85788417 0x175e2eb8212953b 0x2a7e2a885530c65 0x2a8607584e708d9) (w 0x29aa551c9d10525 0x212448f4aa581b6 0x1eac04648498d62 0x2a9e2a88a90923f))) (q (q (w 0x1932554c6930d7d 0x16dc2bb4aab87be 0x2abe4e88290955b 0x18be0f5862f0b2d) (w 0x15ea558c41f08c5 0x10ea2bdc5810cc2 0x192a2c0c6bf0ca2 0x253a559c3fb07ea)) (q (w 0x2ade4148ab584ea 0x1bba55cc0df1481 0x1ff2377c6f10cce 0x17405546f1838a) (w 0x2aee44d83ca80bb 0xc4618883130119 0xe6a12cc26b04b1 0xe6a135c3390676)))))))) (q (q (q (q (q (q (q (w 0x118255ec3e307be 0x127c2344abf81d6 0xcc07444a18942 0xfa42e683ca9583) (w 0x2aa2561c64b0c9a 0x7745494ac58966 0x2b1e081846c9527 0x1bba564c04d0745)) (q (w 0x6744ac89b30c52 0x17cc32445278a4e 0x18405549598c46 0x16c4312864a9597) (w 0xdbe19c836e959b 0x80a135c26b1585 0x2a42561c1dd0376 0x118a567c62513e2))) (q (q (w 0x1e4439a4ad18542 0x285e50b807e8e6b 0x19ac23842ff85fe 0xfd42a0446b88d6) (w 0x7542bd447187f2 0x1a244584ad38bfe 0x2b5e065812e95ab 0x258256cc4b31515)) (q (w 0x193256dc4f709ea 0x6dc33d4add8b72 0x2b7e2ff857a836f 0x1baa536c0db14d9) (w 0x213c48f4ae18c46 0x2b8e3148648923f 0x2b96251849f0dd9 0x1e32573c4b314d5)))) (q (q (q (w 0xedc30e87690f36 0x40421a80c88ed3 0x9a412b808c95d3 0x104423d853884d3) (w 0x2a2a576c50515d7 0x1e242f54aef899e 0xede1db87670f32 0x72c38687990e8d)) (q (w 0x133c551470d800e 0x1e2634986ba8ecf 0x165a578c6570ad5 0x2944c44af38cde) (w 0x2bd60fa82aa9313 0x1bca57bc3470711 0x18542c54af989ce 0x1c46388800695f7))) (q (q (w 0xbf257ec0db12b5 0x1ac437942fd942e 0x279c39d4a178d0e 0x2bfe07e89e7800e) (w 0x118239ac73500fd 0x1652580c41f01ea 0x14f2581c68906f2 0x151c2c54b058a0a)) (q (w 0x2c26209808c960f 0x5b239cc0470e71 0x90c2eb416d87f2 0xdf619d837c8baf) (w 0xdea319c3fb0c65 0xcec1bf437b8676 0x143e1fc850e86ff 0xdb2289c3f90a25))))) (q (q (q (q (w 0xfe4288436d8672 0x7c602481f08a23 0x6d2318c3fb0c61 0x11c08641b5847e) (w 0x4460238110821b 0x106a087c047021d 0xfd420c441b87ea 0x19602280648833)) (q (w 0x28721b5c33906d5 0xfe450a4a1d8cfe 0x283e3408a0e942b 0x2a7a50bc30b142d) (w 0x16cc54d4a9f87f6 0x3f601f80fc9537 0x102207fc03f01fd 0xfb4203440987da))) (q (q (w 0xdd60218374880f 0x14a1bbc04306ed 0xf402a4053807a 0xd46198835080ab) (w 0x13ea1aac33106a9 0xfc427c44fb87e2 0x13f61f884fc89f3 0xd4a30ec3f30c39)) (q (w 0xfb420243538662 0x187e1f9861e880b 0x792214c3350851 0xfc07d41e58082) (w 0x78e02081e281f7 0x27924e9c27d13a5 0x168c4f449e58676 0x282637a8a0893d3)))) (q (q (q (w 0x1624f0c03d13c1 0x10b45404059890a 0x18be341862e9503 0x10e2207c33f081d) (w 0xcfc4b74439807a 0x1da61f9876892df 0x29c2293c7070a4d 0x2acc1354a71807e)) (q (w 0x1c6638c800684d7 0x1fa003c71d000d 0x1cbc03f471d8e66 0x1fe39b807e8e5f) (w 0x10a2399c77b0851 0x1e643be44298ef2 0x1cbe3cc872e8e6f 0x1c42396c79b0e59))) (q (q (w 0x1e6c4e547118f36 0x1d963cb87648ef3 0x10a23a5c7970e95 0x1e4438c44298f2e) (w 0x1c9e3c287268e33 0x1a3bac7850ee9 0x1e1403f40078f0a 0x1ca63ae872880ff)) (q (w 0x1d3a39fc75d0e7d 0x1d743ac474f8eba 0xcfe19f801a8eb3 0x6a19cc3390035) (w 0xcf400d43bb8776 0xcbe197801a867b 0x6a19dc33b0035 0x1ecc00d43c5878a)))))) (q (q (q (q (q (w 0x1dee441801a8ebb 0x6a3bec87d0035 0x228c00d4785901e 0x1e5e449801a8f23) (w 0x6a3ccc8970035 0x218c00d479b9116 0x203e416801a8f67 0x6a3f7c7ef0035)) (q (w 0x223c00d482d913e 0x6e44d801a90c7 0xf2a00bc0170795 0x641e5400f801e) (w 0xf2e3db83ca8033 0xdda1bac33306e9 0xfbc1ba43778666 0xdde1f7837686eb))) (q (q (w 0xdea1bec3f706f9 0xfdc1bf437b87ee 0x6d602481b486ff 0xcea197c7b5065d) (w 0xec3ae433b8096 0x1dee3e0877a8ebb 0x27921e5c7c30795 0x1aa454047b787ee)) (q (w 0x1df63dd877c8f87 0x1e423c2c7a30f09 0x1f4c3cb47918fc6 0x1e663eb87988f2f) (w 0x221a3cdc7cb0f35 0x1ebc3d947bb8f8e 0x1f1e3d3880e8f67 0x20b23f7c79f0fdd)))) (q (q (q (w 0x1f3c431480f8fbe 0x6e3ed801a8f9f 0x1d1c3b585e30395 0x1c20e5ca9512a2) (w 0xce422947478062 0x218e00b87ba905b 0x167209dc13b0789 0xa922ccc5990cd2)) (q (w 0x19c4228459d84ea 0x1a543b5487d8cbe 0x1b0c35e84bf09a2 0x40409a80c89107) (w 0x25b2080c28b085e 0x1a042bf41358516 0x9e413d8950910f 0x223e0718a489117))) (q (q (w 0xf12449c6811225 0x19ea44bc28b0512 0xdf244dc6810aa6 0x227e235846d0d12) (w 0x1404451c6b50961 0x3ac56b4913885a 0x25b613a859d0526 0x17624dcc6611371)) (q (w 0x1e1a4e5c62b0aae 0x124c27c8099029a 0xc8418f86bf02aa 0x4ba4f2c693152e) (w 0x77415380eb03ee 0x105c37d864c83ef 0x23043e689529493 0x19c42274a81911a))))) (q (q (q (q (w 0x3140884ad78cbe 0x18ac2ca4b0b82d2 0x1e0c27c4b0d8d06 0x218e00c8862961f) (w 0x2c4600c801712d5 0x2c4e00c80170fdd 0x2c5600b80190f09 0x172c00387510411)) (q (w 0x1d4606d82928413 0x1eca350c6a10575 0x2c5e00c8017001e 0x2c5258cc0170f2d) (w 0x20843008b15801e 0x3c5884b1b902a 0x2c762a3858c9623 0x2c7e38e876506ed))) (q (q (w 0x11a2590c9bb106d 0x1f1a085c10b0a22 0x20cc00c800f002e 0x2c9605e810e9647) (w 0x1dc2318c5cd0c61 0x1c72593c4050e1e 0x11ba594c2ef05e2 0xf408e410b8216)) (q (w 0x10343264b2b807e 0x2c5e4348b16965b 0x218a597c2e7127d 0x139c2584863801e) (w 0x16b42bb4b318262 0xd645564b3386b2 0xbde17b86dc955b 0x12d621084b50879)))) (q (q (q (w 0x1b723bac7750e99 0x13cc17b4b3585ce 0xcdc32d42f78d3e 0xfc436c4b37866a) (w 0x55436e4b3987e6 0x279c07f415582a6 0x2cee27780fe93cf 0x21d251fc6f9147d)) (q (w 0x2cf651f88790dea 0x2cfe46087011199 0x2d060bd82e50641 0x2d0e19a8331087d) (w 0x2d16382870311ed 0x2d1e1f683f10a39 0x2d2619e833f0cf5 0x11025a5c60911fd))) (q (q (w 0x23da5a6c3d1079e 0x1db45a7c6f70dea 0xfc01e811e8edb 0x2cdc13e882a807b) (w 0x2d4e13b82bc96a3 0x1fd435386a91625 0x2d560ad811a9627 0x644192417d82fa)) (q (w 0x20842fd881c96af 0x2d2e3018b4a96b3 0x180400c800f1631 0x2aea58cc8ff118e) (w 0x17ec3038abb919e 0x180c3068aba96b7 0x2c5c300887496bb 0x2c665ad8b1896bf))))))) (q (q (q (q (q (q (w 0x2d8633e85fb0da1 0x1a9c3fa800f1625 0x22ec4314b138d52 0x3c00b880e90c7) (w 0x1c725b1c8d30032 0x1440904b65831a 0x2da6218867a96cf 0x2dae2a885ad0af1)) (q (w 0x145a5b6ca210f49 0x196a5b7c3ed07e2 0x1bec4814b718356 0xc925b9c8ff11e6) (w 0x186436d4b75831a 0x188c35686e88c33 0x15262a4856896ef 0xaf25bcc22f0ed1))) (q (q (w 0x1a6408a414f829e 0xb940a7832096f7 0x5440ae8518829f 0x108e211843e96fb) (w 0x2aa25bfc6150db1 0x198c2bb4b81899e 0x171e2e3865a9707 0x2e1608484331335)) (q (w 0x10ea5c3c4bb0d7d 0x1b625c4c5690caa 0x18542c44b8b89de 0x18b631686ea971b) (w 0x2e3e330867508a1 0x15f25c8c505069d 0x2e4e340835d171e 0x9fe13f82810e21)))) (q (q (q (w 0x3be07980ef12a5 0x2e5614282870671 0x25225cbc20f0371 0x24da5ccc68d020e) (w 0x2b5a5cdc425084e 0x14f25cec87d07c6 0x2c225cfc4d30a02 0x2c2629e85430a12)) (q (w 0x113c5d0c03506d9 0x2e9620883a49747 0x2e9e08d8aa10a31 0x2ea613a82ed0549) (w 0xa524fec26f13f9 0x5fc1904bab8392 0x1a25d6c2eb02ff 0x12740a481470046))) (q (q (w 0x1142011c72d0ef2 0x16e44d6449d890a 0x26b633c844e8e5b 0xf1a5d7c5510b35) (w 0x1ba25d8c1d103b2 0x61408d4b8d971a 0x2ed60b385129767 0x146a5dbc3730b11)) (q (w 0x9d43a84bb98316 0x2ef601b836a9777 0x1934321823d153d 0x190c11e8632977f) (w 0x1964230423d8c9a 0x27d25e0c0f514d2 0x135c2274bc386be 0x2f1e32a8588978b))))) (q (q (q (q (w 0x25825e4c04d0719 0x10ac2254bcb8d3a 0x2f3e1a5888a979b 0x2f2a5e8c41f08bd) (w 0x2ef42bb4bcb8d36 0x2f4e05e810c977b 0x2f5642f8a631381 0x189437d89f10b3d)) (q (w 0xd042b4459f8d06 0x2f5e32786ba93e3 0x3ea5ecc4e7069d 0x222c5944bdb815e) (w 0x2f7e0c2836497bb 0xa6253bc41f14ed 0x1daa5f0c1bb0196 0x2f5c2b44be38bba))) (q (q (w 0x2f9e578829097cb 0x1c4444580cd0525 0x222a5f4c7310e3a 0x2fae14c829101b2) (w 0x2fb606584b3089d 0x2e325f7c64f0ad1 0x13a44b04b8d89ce 0x64c19244e989e2)) (q (w 0xba40c9896089e3 0x2fc618f8325175a 0x1daa424cb9d1091 0x1afc35e83db096e) (w 0x2fd634b86be97e7 0x15540f84bf7896e 0x2fd45f84bf98aa2 0x2ff60ee898a97f7)))) (q (q (q (w 0x19642314bff8b36 0x118c32c82a69803 0xdaa601c0f506e6 0x2fb435f4c0587ba) (w 0x1dfc27d4bed8526 0x30262628960980f 0x1a5c4b085e904a5 0x1d4c35f86c30d2a)) (q (w 0x178435e4c0b8e5e 0x1dbc1298c0d8d2a 0x1d4c60584b7098a 0xba4175814d0e5e) (w 0x303e030839e9817 0x1472608c5bd0c95 0x1baa609c0970126 0x189434186e902e6))) (q (q (w 0x12dc2628bf0982b 0x1a542f48bfa982f 0x303460b86bf0d86 0x273e34089ce97f7) (w 0x305e28286fb0dd1 0x2a9a60ccbef0d79 0x30544f54aa78b56 0xbb441349eb959a)) (q (w 0x18842ab85969837 0x18842ab8b02983b 0x308633e8576983f 0x37c4c24c238aa2) (w 0x30962d58c22930b 0x15243a985df04a5 0x13ac3a9c9610e5e 0x147c28c83ff0806)))))) (q (q (q (q (q (w 0x57c04a8752984f 0x30a6116851d071e 0x1bd4368860305ad 0x1d4c178885f0d4a) (w 0x19fc614840310b6 0x12e4263885d10a2 0x213425984c90986 0x8b418c87a9108e)) (q (w 0x16a4521818b0642 0x9d40fd80229853 0x1cc43a98a19076a 0xffc201815f184e) (w 0x8b4614851f0a32 0x21340c58a430642 0x8e2d487a9108e 0x25423a9c1c504a5))) (q (q (w 0x195c2b64c278382 0x3744a84c298522 0x195c2a58293019e 0x30b606782929857) (w 0x7040e4888b0e22 0x30c638089a8985f 0x215461886bd10b9 0x158c40480230b66)) (q (w 0x195c14881c50aca 0x8e2a388590c9e 0x195c14885631831 0x8e1fe80229833) (w 0x65416b8269134d 0x136c0478543134a 0x1eac42a84090e02 0x10261fe885b109e)))) (q (q (q (w 0x10224d3c657129d 0x102642588550902 0xa443aa822d0ea5 0x37404e89510642) (w 0x62c1498325019e 0x211c4d388510812 0x152c32b83190f52 0x2164011884b0b62)) (q (w 0x3062011c85b0a8e 0x193c35e855f0ac2 0x30ac3b980228813 0x102442e87a9108e) (w 0x30c40fd88088047 0x1044204885d0cae 0x1a0c4cf455f90b6 0xbb442f85618dea))) (q (q (w 0x3543f482b1104e 0x62c190829305be 0x195c42d855f10aa 0x102442e854710b2) (w 0x10262a388590b6a 0x26f22afc5b31521 0x1c941c78053030e 0x35406e85650e22)) (q (w 0x16a41498291019e 0x152c01184091096 0x8e3d488470cae 0x2144204c0df14f1) (w 0x276a2b2c41d0856 0x269e06f8773868e 0x32c5ea8bdd0525 0x214433f84db089e))))) (q (q (q (q (w 0x1ea4423884d134e 0x29e623e856505be 0x9d45eac2b1104d 0x176c37b86d097bb) (w 0xd04594856910be 0x33c56b844d12a2 0x136c5ee82930196 0x261442884830cfe)) (q (w 0x1fa418f8a7910a6 0x21341928183030e 0x70401187a9108e 0x16a452188550392) (w 0x17745fa81ca94f3 0x254419288830286 0x1ea4423884d019e 0x30660e281c90382))) (q (q (w 0xa4c0c18bdd0fd1 0x29e442e8c19064a 0xc840758a7c94f3 0x2f743f481830236) (w 0x9d441381ed0d16 0x217253ec29304e6 0x159c56788830dea 0x216c1c7837b0b66)) (q (w 0x3f404e809508ae 0xbac153885f0e3a 0x2134158882705da 0x16a43d587a9108e) (w 0x8b416f87e91096 0x1a2c60d885e97bb 0x8b40f28bdd0d06 0x262c5ea4bdd90b2)))) (q (q (q (w 0x5e40c387310456 0x1d3439e8bdd0642 0x1c644a887110fd2 0x33c06a828f000e) (w 0x213442c8a7914fa 0x70442587a9108e 0x8ac2c54a798392 0x222c6164a7d845e)) (q (w 0x61c53e871d12a2 0x24d25eec32102f2 0x126409949358cfe 0x61c04881450296) (w 0x1d543a9807780ee 0xa4c13d888b0e86 0x1d4a048ca7d0392 0x306601185a914fa))) (q (q (w 0x114433f888310b9 0xdcc429856508f2 0xe3c1c683410ace 0x1d5c60c809d012a) (w 0x35400389510fd2 0x213404880cb019e 0x16a401187a9108e 0x269c42881c90382)) (q (w 0x61c174871c8123 0x1596192831f02f2 0xa4c2b3c0cf12a1 0x159613a85650eaf) (w 0x78c60cc74b0e39 0xdcc2c4858d046e 0x15944138b9910a6 0x60c0c387e90906))))))))) (q (q (q (q (q (q (q (q (w 0x2134192831f02f2 0x290c42a87a9108e 0xdf44d388510122 0x7040e48a790b06) (w 0x212c2d480230f56 0x136c4e8885c8123 0x1596241844d0966 0x3541a088510fd2)) (q (w 0xa642b680cb01be 0x8c52188550522 0x269e048884b0b52 0x146404e815f0e39) (w 0x1b4253cc22d0a3e 0x2e2c338885f0dea 0x1704429845310b6 0x21743b584790cfe))) (q (q (w 0x12cc26484b9089a 0x21540c5832114f2 0x1ea4423884d0aca 0x21443f485db0ca6) (w 0x3741a0834512a2 0x9ec06580df01aa 0xa642b6856b04f2 0x8c3d488470522)) (q (w 0x269c048884b0b52 0x209c15887e88123 0xa4414c827501aa 0x269e04a8a188acb) (w 0x5f4090809517d1 0x5f6116818b01aa 0x185442f86f50c89 0x180c413858b05da)))) (q (q (q (w 0x80c42e82b103ba 0x216c28f85bd0992 0x18c126818b013a 0x9d43ab871c9733) (w 0x21341588827175a 0x8b45cc87a9108e 0x1fa40c583250642 0x62c190832502fa)) (q (w 0x8c3d48847109a 0x7240e081bb0122 0x168c2b281c51012 0x275438b81f682fb) (w 0x10442de86fb0406 0x61c192824d10b6 0x32c06789510e3a 0xbb4174829310be))) (q (q (w 0x211c426827505d6 0x18c42787ab0f52 0xc7a3abc48117aa 0x56c08c47ab97ba) (w 0x1c9403b805517d2 0x222c53e87110e86 0x60c149832504f6 0x1eac3ab87e901aa)) (q (w 0x21342d1817d10aa 0xe0401187a9108e 0x7240e081bb0122 0x13408c40238aca) (w 0x1a2c155820301d6 0x9cc13a882703da 0x35404885b50376 0xc84192824d05be))))) (q (q (q (q (w 0x159401188590306 0x25b203bc0d50526 0x209c24287571402 0x1dc3f480630562) (w 0x7040e481bb0122 0x2124379417d8aca 0x247c42d81670c4a 0x1a0c04781eb03ee)) (q (w 0x93442f871d0406 0xc9416f82ed05d2 0x1ea44268bad0642 0x62c1588827109e) (w 0x33c4a8817d10aa 0x209c13a82930196 0x1fa424280630562 0x8c42c85b500ee))) (q (q (w 0x15940dd81c10392 0x8e04887a9108e 0x15203bc4c31515 0x60c0908325012a) (w 0x1c4439282b10fd2 0x72413a827b104e 0x211c14c82930382 0x37c04883810f52)) (q (w 0xd42011c02310a2 0x27aa048ca950ebe 0x1a0c4cf89ed060e 0x263a0bec6a5182a) (w 0x194c35e41f78c46 0x7142f2829106a3 0x12fc2688be28acb 0x9e44e889510d7a)))) (q (q (q (w 0xa4406780dd0ca6 0x12fc5fa47578532 0x212626785808f57 0x13244b6c0d51545) (w 0x72406781ca933f 0x1fa2500caa30382 0x209c13a8a4d0566 0x8e0118845055a)) (q (w 0x41c34684791291 0x2f5615988449733 0x12e625c84eb0a31 0x15a25eec27503f5) (w 0x2f9a5f1c43f0caa 0x306e2f28bf5838a 0x30ae34a85dd0d79 0x25c235dca750d75))) (q (q (w 0xa345a449718902 0x30ce00b800f0796 0x30d600b800f01cd 0x10d621a80bf0961) (w 0x2da2619c0191865 0x2d8a5b4c6af0d0a 0x166a61bc6ab0d6a 0x15440eb81cf0676)) (q (w 0x30ee3498a869873 0x30f606f80d50fed 0x1bb2142c2850675 0x257a61fc5010d5e) (w 0x13c090495f88ea 0x5a40874c4181b2 0x69c11489529887 0x69e0c9831b0576)))))) (q (q (q (q (q (w 0xc6e1fd83f90dd1 0x2afa279c4f30db9 0x18a43754abf89ce 0xe82623c307188b) (w 0x1d643b74c4986f2 0xf961f2836e9897 0x3136177861b0db5 0x2542062c0c51885)) (q (w 0xd841cf4c43837a 0x132428f436180b6 0x113c1f1836c989f 0x5cc2874c5188a2) (w 0x1baa629c6eb0dd2 0x117a62ac6b10616 0x315e27789bb0ca2 0x31661a2834b126d))) (q (q (w 0x299a62dcc2b17e5 0x1472533c5a50a8e 0x64c28f4c5d8806 0xdb42294c5f8806) (w 0x2c762d28b1c98c3 0x318e2ac81e90b2d 0x113c01a80bd067d 0x12c1bd4c658896)) (q (w 0x2ebe2d78bae86f7 0xd744fcc5bb13f1 0x7b43458bae98cf 0x19a432e857898d3) (w 0x2f1e5e3846298d7 0x31b62a385a50ad5 0x235c00c80170f21 0xd2c0e4856c98df)))) (q (q (q (w 0x134c26c801898e3 0x31d6131864698e7 0x114263bc0f51765 0xd1c2b64c7986ba) (w 0x144a63dc5470b4a 0x172430f4c7d893e 0x31ba63fc65b0b16 0x1c72637c8d7001e)) (q (w 0xc7c19282e30326 0x90412485d89903 0xdf2641c6670cd2 0x12c1bf437d8096) (w 0x1ede02587b686ff 0x30da3a3c3e70e8d 0x38c0804c378d66 0x2c464278b108203))) (q (q (w 0x2c3258ac8151629 0x1ab44e54b0d8aae 0x2d2e5a58b589397 0x2d725acc5f516b5) (w 0x17ec6124b5d8bf2 0x307e2d88c1e984b 0x223a58dcb5d1635 0x134c489488f8866)) (q (w 0x2ab62fe8aac9227 0x2e5a599c5511665 0x19f43964b978512 0x28f62a88a3c8e5b) (w 0x311a60bc685182d 0x19fc4af4c478dfa 0xd862dd836092bf 0x319a2d2c5a514dd))))) (q (q (q (q (w 0x1a5c5c34a6f8d02 0x2b3e3418ace970f 0x42a61cc5af1871 0xcd45cd410b8d1a) (w 0x5f637a817c9737 0x3192048c3310121 0x11c45844c658cea 0x2b6e1f88ada88e3)) (q (w 0x13a2077c03f01dd 0xcc462c44e987e2 0x29e65a38a789613 0x31661fb83fb0b31) (w 0x257a2adc55b172d 0x1984632495f8856 0x1c4e06b8712972f 0x319633f84d70da1))) (q (q (w 0x2e3c2bb4c679282 0x19d45c14c858d02 0x1acc2e982cc9707 0x17cc31085d8990f) (w 0x17cc5b14c89841a 0x18a43224c8b8c0a 0x2e765ce8c36991b 0xa242ac81cd0415)) (q (w 0x17f42f78b62986f 0x178c26286c2991f 0x240c176883a9923 0x1cd439e80fe9927) (w 0x2b1e2198ac681ff 0x2b8264ac5ef0af1 0x17943604ae18d5a 0x326603f8792992f)))) (q (q (q (w 0x326e36e82370db1 0xa5264ec1c50531 0x328613b8c9f838a 0x222a5f1c34717c5) (w 0x86435e4ca38386 0x86613b82c10522 0xb0632583e10c89 0xa8a652c0dd1115)) (q (w 0x35414c4ca785e6 0x2c8659088389953 0x30da655c27514d1 0x2a543914c3783d2) (w 0x2a8655086dc995b 0x21aa657c50506f5 0x36c3fe4cb195b2 0x7343074cb391ba))) (q (q (w 0x278c46b4cb5839e 0x329e13e8ca6996f 0x316265cc5b318b1 0x32da62cc5b303da) (w 0x2aca65dc5db0dfa 0x32ee65d85b904da 0x1bbc37d8bfb1185 0x1efc1f583f907f6)) (q (w 0xb7c18f4cbd9102 0x252c46b8cbd197f 0x230c5d68c08997b 0x303446b86970df6) (w 0x192c4f186c30d7a 0x32f4126824f04a2 0x1efc1f583f507f6 0x27a2604c5b91102))))))) (q (q (q (q (q (q (w 0x33062ed8cbd838a 0xc6a18bc6d3062d 0x33044654cc38d0e 0x1bd418d4cc19972) (w 0x330458c431b8d4a 0x330646783c10786 0x278c16f86ef11ad 0x93c1288730998b)) (q (w 0x30244194cc78ef2 0x235c34c8b11142e 0xee41fd89e30d7a 0x176c1e083c307f2) (w 0x184c4698cbb10d2 0x330440a83c30772 0xa8a604c815119e 0xc7a65dc27505da))) (q (q (w 0xb9c18f4cc185c2 0x7e40fa8ab29993 0x278a0fac8cf1812 0x1c0c4698ab38bb6) (w 0x2582665c6fd11ae 0x2fc41748ccd84a2 0x131441982a3175a 0x1bec58888c3142e)) (q (w 0x235c32986990d2e 0x278c35e8c0d0d86 0xf0c1fc83b907f6 0x22043df83eb0782) (w 0x333e43488150bb6 0x77466786cb11a5 0x233c60481f51996 0x1b2e05782a683eb)))) (q (q (q (w 0x72450b871f1066 0xa4c588876f0382 0x1a6434b84c50522 0x1af43618c2b0ca6) (w 0xee41fd86fb1186 0xfac1e083c307f2 0x176c65b88810f7e 0x231c1e08b5d1916)) (q (w 0x77446781f50bfe 0x20cc662898a9813 0x32de1fd81dd07f2 0x1a443498cc311ad) (w 0x176c6048cb70d7a 0x7d41e08b5d1916 0x285c46b4c09919e 0xfec34c86931622))) (q (q (w 0xf041e183f90772 0x330e2ed86bd196f 0x1b0c1eb85670ed5 0x1a5c34a89430ad2) (w 0x27a435e81c10392 0x151c44087bf07d6 0x232c66188330b46 0x322c2ed8c091972)) (q (w 0x17fc46383c116ba 0xd3a0fac8cf03ea 0x30ec469456788f2 0x1c1c38188d71186) (w 0x21a413686490dfa 0x7d446783f507f6 0x32e62dc88c69813 0x532661c3470b01))))) (q (q (q (q (w 0x11743ca85190326 0x1944153858d18fe 0xfac35f89d10c9e 0x93465f445d8f7e) (w 0xfec37d86490dde 0x7d446783f507f2 0xc940ba853e98ff 0xfd41fc824d0c82)) (q (w 0x229c5db88ca8c83 0x177446385b70b56 0x32fe2d085c30b82 0x124c0aa809912c1) (w 0xc842e0822f07b6 0x1b7436d89e31552 0x235c34982ed1296 0x22043df83eb18fe))) (q (q (w 0x235c37d86ee998b 0xfe41fd82df05da 0x31fc55488d69997 0x69405781ca999f) (w 0x1efc1f5898b0b3a 0x229a668c0271102 0xa8423183730b7a 0x1a1446588bf08ba)) (q (w 0xb7c17486f30d06 0xa444198bad19a2 0x1a5c34a8cb711ae 0x2aa44e886910ca2) (w 0xfec55186c30d7e 0x333c46188cf07f2 0x1324461445d8b42 0x32de604821508ba)))) (q (q (q (w 0xedc06781c1126d 0x1fd45cc88bf197e 0x1efc1fb83eb01aa 0xfde1ed88cf1102) (w 0x1b6c36c82f109f1 0x13e63b585c1197e 0xfdc148888b0f02 0x233c44087bf07d6)) (q (w 0x8543d583db0d26 0x278c66288330a2a 0x22ea1fbcc7f11ae 0x13e21fbc3f701be) (w 0x1e04349888107d6 0xfdc149888b0f56 0x233c28a88810f7e 0x31fc46b89e307b6))) (q (q (w 0x13e60e48cb887ef 0xfdc27c80dd0531 0x233c10a845d196e 0x159465c43f79812) (w 0xfde46783f7102a 0x117653981c51971 0x2ca4278c25109e1 0x222c3b584eb0dba)) (q (w 0x177c50b802911ae 0x2bc4588856d0bce 0xa644a286530cae 0x16e446381c50522) (w 0xee41fd845d1066 0xfac1e083c307f2 0x230c2d088810f7e 0x117660488cf102a)))))) (q (q (q (q (q (w 0x69a18dc6870635 0x9c18f83210162 0x256c173869f057a 0x69e13b82f7128a) (w 0xbde44087bf07d6 0x2c42275c0db146d 0xc6c46b82f705a6 0x230c1e083c30772)) (q (w 0x24e217bc8cf11a6 0x255c42744f985da 0x117417b883305a6 0xfdc4698c091186) (w 0x20cc665831e85ef 0x233c3808649049a 0x11761fa81f507f6 0x233c38086410c91))) (q (q (w 0x2b641fa81f507f6 0x2c4435589351176 0x117418d88d71992 0x9341e083c30772) (w 0xfec46787010c92 0x234c17b83f503ea 0x290a17bcc0907ee 0x230c434831b849a)) (q (w 0x191c32187030e02 0x7d446783f507f6 0x98c16c43b985ee 0xcb43848a17065a) (w 0x31d216cc3f907f6 0xbdc0fa83f507f6 0xfac5fd432d919e 0x230c12688810f7e)))) (q (q (q (w 0x9b443443c1902a 0x20cc19683c10787 0xbdc321864705b2 0xfec1fa81f5119e) (w 0x14ea16cc3b911a6 0x2aa419284b302ea 0x21a412683f507f2 0xe32196c8d311ae)) (q (w 0x316446583730b4e 0x20cc4b080930136 0xc7c4a58c0d05de 0xc9426584bb02aa) (w 0x22043df83eb1552 0x93413188150d26 0xfd40fa88cf0c8e 0x22fc45388bb07f6))) (q (q (w 0xcb4241847d090e 0x1c1c37d886911ae 0xbdc321864705b2 0xfec1fa81f5119e) (w 0x21a2049c3b911a6 0x191c1268707091a 0x7d446782f70c86 0x24c3fa83fb07ea)) (q (w 0xf0c1268b5685b3 0xbdc32382d91186 0xfec1fa81f5119e 0xcf2049c0930fea) (w 0x329414c41f5885e 0xbde26886c285b3 0x117a196c1a512a5 0x36438f43b986e6))))) (q (q (q (q (w 0x127c5cb43c1819a 0x266c1a7810b008e 0x156433a837908ee 0xf0e17383208217) (w 0xf4628c83d10a39 0x242a1f5c35d0899 0xfd65a588230bfe 0x32221fbc4771125)) (q (w 0x19ea1fcc5570d66 0x268c5d043fb8952 0x113a22ec44b089e 0x27da254c44b006a) (w 0x72a320c5b506f2 0xd0422647818382 0xd6c624456f8ade 0x24c046405b80b6))) (q (q (w 0xd6e0498716811b 0x27b2207c093081d 0x24c13447178126 0x149e049852684d3) (w 0x27223dfc0931365 0x24c18847f58126 0x205604989888623 0x5a00cc0930031)) (q (w 0x24c00740178126 0x20ce04989fc801f 0x27aa0bec09302f9 0x24c619484f8126) (w 0x22060498c3490d3 0x962453c09318e5 0x10ac1fb40938126 0x7542a8895c84b3)))) (q (q (q (w 0x22ee48e84fc87ef 0x15fa45fc28b0f9d 0x2c5a461c675088a 0x18942cb48c789be) (w 0x233e1168be89197 0x11a2469c0cb0235 0x18a404648d786fa 0x11c025846e92a7)) (q (w 0x262637a8b6092bb 0x26ce43a85f116bd 0x1df24e4c2830cf5 0x1ac44e449eb8032) (w 0x27b61af844c9393 0x23644708379154d 0x18942d8864293ef 0x2f605e80e693fb))) (q (q (w 0x28de37b86fb1215 0x2f24fbc9f711bd 0x136c4af89810952 0x19fc282842b08ea) (w 0x2d7e20889fc95e3 0x15ea5d0c625182d 0x26825fdc3630c16 0x302634084df0c0e)) (q (w 0x5c00c800f0f31 0x5c00c83389867 0xda41b183cb186b 0x3c00c87ce9893) (w 0x643cd4c59802e 0x1502639c00f002e 0x12044db4c7588f6 0x22042284c7f89b2)))))))) (q (q (q (q (q (q (q (w 0x5c19d834e9913 0x136423a88a7001e 0xa161438284914f 0x329626f84d718dd) (w 0x15f2085c10b12fd 0x32de357897f9892 0xa160f68285175d 0x2ebe18582830555)) (q (w 0x32e647f85a91165 0x80a65fc4df18b1 0xa1433d4cc583b6 0xa162d78551141a) (w 0x1662579caf3182d 0x229a60bc5b30c4a 0x16cc57948a789a6 0x1bdc3744af38c4a))) (q (q (w 0x17045bc4cc98d4a 0x17e02f808c96f3 0xb7c30a84e70ddd 0x333e44d8c489997) (w 0x27f2668c1ef0b35 0x17ec612837b0722 0x2a43224391954e 0x272a66ac64319a7)) (q (w 0x643cb49cb841a 0x1fba66bc00f002e 0x7544d74cd9802e 0x7ac04649af8cfa) (w 0x2a6054841899b7 0x3376357850b0dd1 0x27b2495c5b31255 0x9c43264cdf8966)))) (q (q (q (w 0x338e286808c99c3 0x27d2672c4151599 0xe224fac68106d2 0x1bd41c84ce787fa) (w 0x3c00c8cd88723 0x1bb2674c4df19b3 0x27740294ce399c6 0x282c0464ceb8716)) (q (w 0x24c43778671048a 0x16cc37d8ba115e6 0x91623e85050c4a 0x28f2505c55919a1) (w 0x30942fd836b006e 0x33464ad896a9743 0xa425d0c3e31741 0x2ac43e442d985b2))) (q (q (w 0x2c7a676c03f0086 0x2dc1494b1f87de 0x5fa05bcbdb01f6 0x9ec6164bdb85e2) (w 0x5e40c3871c985b 0x6260c48c5c99df 0x2ae262ec02310ad 0x11402f4cf18986)) (q (w 0x33ce128832480bf 0x119267ac07711b1 0x117a67bc03f0086 0xccc19a888909de) (w 0x33ee61d88e299f3 0xe2a416c33d1059 0x75c3964cfd86e6 0x1c443a481e299ff))))) (q (q (q (q (w 0x340e0d2858c9a03 0x341621380af08c5 0x147a683c67d0af9 0x1a0463c4d0987fa) (w 0x342e04e851c98f3 0xe6a686c3d90121 0x2902687c35d0b6e 0x1cf405b4d118986)) (q (w 0x34560ad84609a27 0xe8a463c4d7118d 0x107422f4d17882a 0x24e417380229a33) (w 0x345e2de8d169a37 0x34761ae85bb0741 0x3943d94d1f80c6 0x33ee03b8cfa9a43))) (q (q (w 0x30a2691cc3b10ed 0xb9c4134d25838a 0x2646854d2785da 0x34a662484529a17) (w 0xaa601f80410551 0x218a65fc4d7197d 0xa2c4aa4d2b8be2 0x34b6082846a92ab)) (q (w 0x3122191c1750645 0x2a43224d2f89ae 0x1e54200814c8153 0x2cda200c61d0ed2) (w 0x1672698c89d0d26 0x38c6904aa19542 0x34ce06589429a43 0x34d644581bd0521)))) (q (q (q (w 0x1cc269bc1cf0f8d 0x20d2278c71109e2 0x31aa69cc2b100ee 0x75c69b4d3b83aa) (w 0x1dc27c886a9a6f 0xfc436f4d399a72 0x34c2114d3d87e6 0x34fe04e851e8847)) (q (w 0x25da6a0c16d113d 0x168c52c4d43838e 0x35162aa872c94b3 0x342c23087351a25) (w 0x1b7c18f8651045e 0x13bc41887a51642 0x1c42590cbdb106e 0x1c7416c81c3037a))) (q (q (w 0x201c61681890e62 0x20c441587a505a6 0x351e2d48bf49a27 0x2f6c59082ef1a25) (w 0x20bc0d384ef104e 0x44c23c8485106e 0x20c441587a51a72 0x86c0344d498562)) (q (w 0x51c0a480dd07aa 0x1cbc3a2872b0266 0x29e404e82d90e6a 0x30bc16c40698a3e) (w 0x35120a3c7310e3a 0x20ec07187c70376 0x20fc22784a905b2 0x944259871d028e)))))) (q (q (q (q (q (w 0xb4c25c880700d2 0x69c17882ef1a4e 0x19fc1908c2d064a 0x10ac418882b0f4a) (w 0xd744b743d58316 0xb6441d81bb0e5a 0x94438e8147107e 0x20c441587a5064a)) (q (w 0x39466f472b8f4e 0x201c0c5872b0a32 0x349c68982d3105e 0x2c8427782f105de) (w 0x44c6a483d5106e 0xf5627c8d390562 0xc82395cba31799 0x30ec420474585da))) (q (q (w 0xf5615883d509f2 0x16740d28b7d15fd 0x7144054a799316 0x27d457fc87105a6) (w 0x223a4fac42b08f2 0x11e414581031a82 0x7e42ad4b218856 0x154c59085790f66)) (q (w 0x21144fa8c510bea 0xa440dd8a7905e6 0x44c1498c2d01ba 0x9d43d787ad10c2) (w 0x2c5c259882908ae 0x10ac22784d709be 0xf5469c867f08f2 0x1c7c39941f98562)))) (q (q (q (w 0x167436e80b90936 0x126e13a85470cb6 0x1a241bc855717fd 0x1a7c4c8849b10e6) (w 0x71440582d3108a 0x218453981c90382 0x202a24dc4570f5a 0x2114399c2d303f6)) (q (w 0xd74438849b05e6 0x135c26f8b1703f2 0x9d421b8451089e 0x34e423c842b0cfe) (w 0x296c15883d51052 0xac41ea882904ea 0x126e2d78d0683f3 0x8d438881890e61))) (q (q (w 0x1b7c0d280f701f2 0x9c277898b0b3a 0x6f4169880a9323 0x62461687310e22) (w 0xbcc17d82f9108a 0xa4c14880271322 0x9d43d6886110ce 0x20a40fc886d09de)) (q (w 0x277a4c8c3d50562 0x264443249f58b52 0x34e424283d514f3 0xac469988289643) (w 0x16642da8a7896fb 0x117c1b8858710e6 0x1b7c0ee86510c2a 0x20a4277898b1376))))) (q (q (q (q (w 0xf540fc886d0562 0x19fc2168bc494f3 0xdc468e8afe9747 0x9d4148806308be) (w 0x51a57fc2b11052 0x21c428b85190136 0x1144227835d0966 0x26444328aff083a)) (q (w 0xbcc17d82f9108a 0x219c5be8b2114f2 0xac441487ad10c2 0x21b42778d390cfe) (w 0xf5469183d503f2 0xf5654e836a83f3 0x5e404c80dd1501 0xa4c05781a50456))) (q (q (w 0x167465d831f0642 0x264613a82ed14e6 0x20e253cc1bb14e5 0x7e443782b11322) (w 0x26460f4833a83f3 0x2a760e681e90405 0x196c65d85850db5 0x2a5a2c2c27505da)) (q (w 0xbb42c2859d08b2 0x8ac19644598d26 0xc7c190898b0132 0x13c60de84f0865b) (w 0x20922c2c93911f5 0x37453984f105a6 0x22843f08293185a 0xbac47d827511aa)))) (q (q (q (w 0x1614170885f05d2 0x7e443c82b11086 0x2bfe072896e8b0b 0xcb24abc95710bd) (w 0xcb6013859d015e 0x62c61680690649 0x30346668bf09643 0x1acc6944b7d975a)) (q (w 0x2c825e2c6710d6a 0x1afc196869705d2 0xa4c5d68a73132a 0x9d446a88a10fc2) (w 0x161448784c911f6 0x21e4158884311f6 0x331c5f841f983f2 0x13ac3ce4585975a))) (q (q (w 0x1fb2275c03f0f8a 0xcd41988885145e 0x2fc644582909643 0x342c39d8b3b023d) (w 0x3645948711012a 0xa645f5827904f6 0x1cee17681910522 0x2cee04a801f17d1)) (q (w 0x354149812104f2 0x253419282ef0e76 0x1dc3fb88b90322 0x7e42758b2117b6) (w 0x48404a8b2889d7 0x222c0c18321064a 0xa6432c8a2f0056 0x1f3446d80db0526))))))) (q (q (q (q (q (q (w 0x13ac3fd88c1111a 0x154c2bc44eb83f2 0x1d446518a1a8e77 0x2d845d08c249437) (w 0x7740268202945f 0x222c214865a9643 0x2e86609811e8853 0x1dda5ffcc0d1999)) (q (w 0xe1c20280550e52 0x147c0908097169a 0x2a943f540558882 0x21bc43584c303f2) (w 0x1854323440589d6 0x1dde119858a89d7 0x25ec090802100a9 0x342432440558986))) (q (q (w 0x10cc084846c954b 0x30be2ff864c969b 0x101207fc03f01fd 0x31463698319086e) (w 0x2ffa651c03106d5 0xd45d24cc7849e 0x1b5c5e34ccd805a 0x17ec207872c99bf)) (q (w 0x344e20f83b89a0f 0x347619983370b11 0xe324bcc5bd12f1 0x176c4f44d23812a) (w 0x17ec20785769a53 0x34e633e87010b72 0x25e2683c7011a0d 0x1374368497986fe)))) (q (q (q (w 0x35160a8832c9a83 0x15a26a4c02b1115 0x7926a5c331066e 0x5ec5b241ad835a) (w 0x5c00789ea96cb 0x182420789ae93d7 0x8bc5ff89268c13 0x1b6c18f832109ee)) (q (w 0x12ec2658693152e 0x8bc4f249279552 0x314428a8927063e 0x20fa493c6930db6) (w 0x279617689af8562 0xc844a18d4514e5 0x2e044854ba99752 0xb646a4829297ff))) (q (q (w 0x352613d82929a8b 0x17ec6474d4d81a6 0x322e3018c8a991f 0x282a1fac55d07e9) (w 0x1a1c5d74a0b8d16 0x33763428cdc975f 0x2d3265fc4db197d 0x11c5cb4b4d8d1a)) (q (w 0x272634389c8972f 0xfda5afc6fb16bd 0x198c46143f78b56 0x345e0308d169187) (w 0x2c7a5e1c4851785 0x154424d4b1f8086 0x16e2da805a8937 0x912579c68515e5))))) (q (q (q (q (w 0x1a2c14242458d0a 0x117633f845c850b 0x3512200c3f30801 0x8b40344d458662) (w 0xa16340828480d3 0x13c210cc6990431 0x17c1ce44f18386 0x3c00c8b489a9f)) (q (w 0x211c34f8b509693 0x52c25e813296a3 0x1d0c5948067028a 0x353406b81831436) (w 0x194c59c406785e2 0x1a2c0f682aa8e87 0x35462f185689437 0x200a3a7c74f0f29))) (q (q (w 0x1042c64d539702 0x168c45740438086 0x39400d4d558b4e 0x35660658ba29aaf) (w 0x1acc35a8c490895 0x6f449b4d5b8ce2 0xde01b83389abb 0x357e1b480e50899)) (q (w 0x27b26b0c70116c1 0x2bfc5c949ed81ca 0xd742dd8aff9326 0x32562a98c949ac7) (w 0x3596249842508bd 0x300607a8c0114d1 0x101a6b3c5fd0aed 0x226a3b8c72f0ee2)))) (q (q (q (w 0x17843b74d698d66 0x12446244d6b8bd2 0xf6c2498b789adb 0x12c25bcc9e31552) (w 0xa6239cc4730e72 0xa2c19d4d6f8376 0x35ce13e8a689ae3 0x35d62088d171349)) (q (w 0x29c25e0c4ef1781 0xa8c15281e103be 0x35de1588d5294e3 0x35dc6bcc2b10fed) (w 0x35ee5c088409aef 0x35de1768d77106a 0x35ee17682b11af5 0x20ea6bec2b11069))) (q (q (w 0x31443fb4d7f8562 0x3606369831903f2 0x7142de8c310fc9 0x1dcc3f884110532) (w 0x36043fe8c3d1002 0x20826c2cd771b07 0xac46c24d8785a6 0x16f461888069b0b)) (q (w 0x20bc2088299038a 0x30c641f80df0ee6 0x36043698d851926 0x20d2649cd7705da) (w 0x324e64982ed1af2 0x35de00880090fdd 0x1fb43ce8c93124d 0x8a493c8030fe6)))))) (q (q (q (q (q (w 0x2e044804d858bda 0x249e15889269b13 0x362e2d2821d18f5 0x249e1588d83124d) (w 0x21026c1c0df0531 0x249c6c08b811862 0x13541354c31956a 0x1f446498ba89b1b)) (q (w 0x249c41d88c51122 0x2ea441a49279862 0x22143e288b90562 0x249e49387f71926) (w 0xa62618cd3512a1 0x6ec6c14c938386 0x249c4008d811a0e 0x13546b04d079aa6))) (q (q (w 0xac44204d358d52 0x35ee6bd8d069aa7 0x351606f8d4513b5 0xc7c190824f19de) (w 0x1f744688d7b1b1f 0x37c4ed4d7b9702 0x16e40ea8adf0682 0x249c6bd8b811046)) (q (w 0x16e41ea4bff97fe 0x1aac5b084dd1a72 0xf5638085fb081e 0x20846bdc2d310b5) (w 0x19340fe85789b23 0x1c0420885b7081e 0x363a6c9c67d0bf6 0x27946c388cd0fb2)))) (q (q (q (w 0x36044938bff1b26 0x17b442d49e59a0e 0x36046c989e51b0f 0xb5a4f2cbff124e) (w 0xf5438085b90c12 0x2ffc4938d810632 0x78c2c543d593ca 0x1d342d38c4d0c2e)) (q (w 0x9e424d8007120a 0xd041a486530cae 0x133425e81bb0ed6 0x360c6a289db0526) (w 0x37c5458c2d156a 0x22cc46687d91132 0x249c5ff89e507aa 0xf565de8578800f))) (q (q (w 0xf9c651449b965a 0x279604a89248c13 0x1d52596c2350db5 0xbbc04a82531a8a) (w 0xc84192803d0242 0x19a5dec18301ae 0xf419087510e86 0x2ef406b8b430306)) (q (w 0x1a4c4684067965e 0x1ec462547439672 0x482597c92504a6 0x178c36149e593ca) (w 0x45432887129687 0x1c4e2f486c2822b 0x1f244b04bbd8996 0x12ac4b24bff9112))))) (q (q (q (q (w 0x312e0c88b4692cb 0x2582565c8331595 0x2dd66068cc716ea 0x1bb4375850912a5) (w 0x2f4445e49538df6 0x22f45ff4ca387de 0x54e0a98b5497ff 0x286a5aac15f1a29)) (q (w 0x115c6764d158506 0x328e1f88ca299db 0x351635286b110b9 0x2d2251bca37137d) (w 0x108421e4d81802e 0x36061e58d808843 0x210221cc0950871 0xb8441c4d8385c2))) (q (q (w 0x2eec4204d8f90aa 0x21026cac1151b27 0xb7c51b4d979286 0x115251bc11511de) (w 0x8b40a98455934e 0x269e149832504ee 0x19c51b88f90322 0x45446887dd01b6)) (q (w 0x8b422a4a378536 0x19c149848d04ee 0x60c08a88d10fba 0x28dc06d841f16aa) (w 0x351222acd950536 0x36c08a845512b6 0x27045dd883888ab 0xb7c0338455145a)))) (q (q (q (w 0x36c03389a6946f 0x270446087cd134f 0xb7c0338455145a 0x269a22aca370536) (w 0x11545dd803d168e 0x1f245dd89a688ab 0x11560c18455117a 0x269c1f783f117a1)) (q (w 0x60c22a8bbb19da 0x268c3038c2288ab 0x137430689a09383 0x2eee0758a1a946f) (w 0xa4c13a8183134d 0x19c22a88d50fc2 0x57427d406781b6 0x19e033832088ab))) (q (q (w 0x13ea3b9c0db0ee5 0x141463a44fb8f06 0x2bb24d3c6fb0822 0x26ac2204aed8df6) (w 0x26ae2d4834717c6 0x23fa611c1650629 0x2d665ac8b190be2 0x31d662c85f111ed)) (q (w 0x1ce6218850b0e71 0x209a676c943107d 0x20e26a2c27504ee 0x60c0334d959286) (w 0x35063008d4080cf 0x254e343831112a5 0x1c526ccc41513dd 0x1fd4622471581ae)))))))))) (q (q (w 0x8ac18f4c45811a 0x123e24788d69b37 0x2d7458d85f11041 0x2c6e0f481b891af) (w 0x2e425aec1c9184d 0x17f45244b9188ea 0x188c4b9886304de 0x7146364c278c52)) (q (w 0x6f45394c6d8bca 0xa4c0668c309b3b 0x194c262876b1b3f 0x1a5c60686bd0d86) (w 0x1b43 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,954832945695694872),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,131952268165252),(17,12483076154),(27,887299847174111366),(30,2147688455),(33,57181517660167),(41,1188963496839159812),(42,436895895246807060),(44,8560248627436069265541),(45,8523368657784583823493),(46,7674638256168789745804),(47,905319193217540233),(50,900803498022609028),(51,5704785945),(52,1081711380995159271675553165912010959930671110),(55,633902378359572659782424928328),(59,794709),(63,14942214005766452543494),(70,95668115996806),(72,207996898847158477818741964804),(73,106114751643782),(81,8560230599291517042833),(84,5192893617573557357054497390166216),(91,1252030385236410391),(94,83573018370180),(98,117658147291287),(119,1764762774112797123438590556241924),(125,10256632915856673923090),(126,10256777031044749778962),(127,212949262803023434589264822288),(128,959369535638675603),(133,42207978913407579235229093628992741542),(134,819742003801809042),(135,963857191877664914),(136,963870386419851410),(138,8389304345),(154,7859155233203050152083),(157,8080516166485946712196),(163,30528254934607751538671622),(166,15089787958356128956422),(167,549474892626935839),(169,34636696854548),(170,69827175915551),(171,1351730),(182,139653010940059),(190,77078356138428424200396934),(191,53330676531231),(196,53332622778385),(211,38386973792431835131109382),(214,1324114368627302439),(218,126456052408487),(219,75566940623001156505100451),(229,1393944955634238029669111417706056277599240196),(241,1324087980348203042),(242,1324114368627269666),(243,8560081979953923776648),(248,1035927981531652258),(250,959382729979379844),(251,77380661420846272818454711),(252,139653010686105),(253,6778404909),(260,2251510887994791519974630409420804),(261,68311208692245968312369315),(268,68723436527642),(286,633902075796053851399440351440),(290,77077913371531361301766278),(300,1031445275377049801),(303,11878793260),(308,1085464828586475654),(309,5192893615759615162255549444726960),(319,14499438109751106387972),(322,9224412494277075681463),(340,4161200135),(352,9445818464106941358256),(357,15906611325),(364,218257487593478),(379,8389492813),(382,1582186424452580546205703156662278),(383,2555776748051376657561661292544006),(392,1148522920622030982),(395,7084410011900531949695),(397,11879063617),(401,88515048620080),(406,1582191376817348175985358842011654),(407,89070240825411),(412,887298196832829572),(413,109412279795844),(414,950348591616016516),(415,1022406185653944452),(422,9003002018649833939091),(423,9076798002144061595846),(424,8389492787),(425,11953940561512800755716),(426,11953940565911115702276),(429,1013405584475758726),(432,1031438677367636101),(434,68725987065888),(437,954875284611965060),(438,1026932878649892996),(439,1026937276964839556),(442,179226167279687),(443,179227241021511),(445,14362935495),(446,15436677319),(447,15436792007),(456,9408979020804251230422),(459,74357129229057803381031049),(475,269902968788186869195566759980),(476,463922444504809545),(477,923326993851793540),(480,15089733908563195240454),(481,69823350923296),(482,986377388634980484),(483,1058434982672908420),(485,128657491853447),(488,53332622811168),(490,604186074354943536047022768328),(498,1067478470241067140),(501,8449599696438547783828),(506,130307496837164),(507,1099010815733571757),(508,1085496718316232877),(509,74357940935343790536409266),(512,18445188629502782599727253331441336326),(514,1144037464883069055),(515,1513262256791060496),(516,55531042127945),(519,9445872506202757030113),(524,1008921229187940496),(525,1080987069898653840),(528,50583642480660),(529,5704810515),(532,65965413987461547400737329299561955332),(538,9224371956933029175443),(540,23576710034333555604135940),(550,990910679573102740),(554,12913288357932669026327),(556,4686036001306335256631),(558,5192923331760982463072209833967816),(565,999917878962077846),(568,5192928275965058066074050271379590),(582,4362469401),(583,4990042282624419420395920449667224),(589,348489690069557518825361600157985325777072),(590,73752334255334215747051668),(592,9076793500193768792262),(594,121506639339666),(596,9003002018649834406021),(602,53332421550100),(604,69825498669088),(628,2150175607069896720337866078683142),(629,8892393620597372223599),(632,16118471640268921716793799609761808390),(633,572024229395415071),(636,69825498456119),(637,14757962765303624187934),(638,12913288357382577635358),(647,1008928926708973726),(648,1144037465621479582),(649,1144036915530088606),(659,77077913344507563037958278),(676,486447590608248900),(685,1058448727910678691),(687,1148550411634622662),(688,1148557009375518910),(690,8389435437),(691,9076798001594171441305),(695,544758907138806078456575311908),(701,1062977070777794724),(704,68725651447876),(706,17614238560734473457059873699915997190),(716,1071984270166769830),(718,4161200150),(719,77077913371531360161218726),(722,486445391383535689),(739,549500184615862322),(747,131403183644834),(758,696379),(772,116561655931021),(780,572024230066503727),(782,1648378493627318318),(783,1648386740300103726),(790,77380661420849021597499567),(791,1148545463832297647),(792,1080995318115123374),(793,1144045712696983726),(800,1103508916728832183),(848,481919248948936746),(849,109963645722696),(861,563009333223923732),(869,247725469846380563),(887,1153061708313116862),(888,1026904280944386072),(902,247607956756579826726766428164),(903,14352044320389790793794),(904,14499438098204019703812),(905,68725651382317),(906,68725315903513),(907,1085473624947933318),(908,14794586003383372529668),(909,14794766178158820032578),(910,14610172612439680614406),(911,15089733908562725355524),(912,9076798002144061595798),(915,3318025),(916,3350793),(917,4949472510447811757483962417119432),(918,1139543212245663908),(919,14351918195407746891782),(920,14462598659850004201478),(921,9334917295236603969586),(922,14794640053176776130566),(923,3187039),(924,5172633493307874108342654270357656),(925,9003074086690508021924),(927,3350807),(928,3219739),(929,16912474191),(930,69823350890528),(931,13221625997),(933,3252519),(935,3006759),(936,5704663065),(937,11216075287318893994000),(939,4612140924875135287302),(940,3350833),(942,89070240825351),(944,3252549),(946,3252551),(947,8389304340),(948,33551602663466231138893870),(949,14610298737421724516418),(950,141304223744096),(951,15053020595190753755202),(952,237708971168674583382570696710),(953,55531042054169),(954,2760999),(955,4058752127208773902383),(956,14499618272979467206722),(957,89070240825423),(958,900808995714924616),(960,1393944955634461165888940118076956272345792516),(962,774708206148550700),(964,69827377856604),(968,1144003375592931454),(971,1026909785281298532),(972,1035916984536039526),(973,963859390498111574),(981,1024091),(985,864780198695960640),(987,15638118599),(989,954852191243370580),(991,1148524020670529670),(993,1139532766214004890),(995,819744202422255670),(999,1008895386771816544),(1015,729666712316706840),(1018,1148522920890466438),(1031,1134996176338190460),(1034,105015240040582),(1046,604181237950387018668943917188),(1049,132503030710406),(1060,8389304388),(1063,5192928283521619269470572959350918),(1073,1053962173800874068),(1076,619044377583661507287331586230),(1086,1130522268021588116),(1088,1053962173263577237),(1089,1783494179163848770),(1091,8707894651364685938852),(1093,1787965339372404740),(1095,7933059316282608001171),(1097,8449599696438547857609),(1099,986391134744920196),(1101,75566940582470409327886514),(1103,67103352950441143751065734),(1105,8191345281055680061594),(1107,74357571995958167096451285),(1112,1108016365720871078),(1117,7099155350883293563325179190558745),(1119,8264983616569360810080),(1121,8707894648615906992292),(1123,9335106465120168443968),(1125,77078097884011944036024486),(1127,12961311753932026316822011947037802500),(1129,81915763957782),(1131,139104127500332),(1160,131956832239721),(1161,9408852907918848647322),(1162,128108474204232),(1163,53332421566496),(1164,423386197889835030),(1165,436896996973273119),(1166,391858252256043033),(1167,837765198806908986),(1168,864796144299327633),(1169,68725987065936),(1170,23575861470594266571079686),(1171,1026937271796375576),(1172,73753182891143743470338120),(1173,9445818464107210006701),(1174,53332622934081),(1175,140200551833772),(1176,9445818464106941522065),(1177,15905824890),(1178,9445872513899808170197),(1179,2150158270771006118228631549427716),(1180,6510092350),(1181,12818587713),(1182,3691282452),(1183,4362584089),(1184,140754468954238),(1185,450580),(1186,483364),(1187,53332622876737),(1188,9076770979996407218326),(1189,69823350890544),(1190,53330676531225),(1191,696370),(1192,14647012050793696116740),(1193,77078245457960682199842950),(1194,75566940623001157109244051),(1195,9371783728250885775415),(1196,77380661380310575825158317),(1197,483348),(1198,1108004270019068039),(1199,1139534415213011092),(1200,2150158270771006118235229424582662),(1201,572024229194063927),(1202,14966546578),(1203,9445818464106941382849),(1204,76472860116369143835926688),(1205,837758600931737658),(1206,8389361689),(1207,567045152502920110435027959940),(1208,77380144799410671918325920),(1209,954858789118541908),(1210,9003033546046450606276),(1211,56631627382820),(1212,72846267147483991946895496),(1213,53332018757652),(1214,8449514106052710547592),(1215,604185469892033728732838142116),(1216,9408839395470833500310),(1217,72846488539943020782952624),(1218,55531176370249),(1219,9003002020299303198868),(1220,9408979025752724644060),(1221,4161200166),(1222,574469467638996418572978274436),(1223,9445881521099196866743),(1224,1040440926537924740),(1225,8560320698775009566884),(1226,8389361723),(1227,68726255214637),(1228,69827377799213),(1229,8523368657784919367830),(1230,9445881522748330385628),(1231,8389402649),(1232,9445881522748867313884),(1233,9445872513900344877253),(1234,633893310309008307953238999184),(1235,9408924968811555791008),(1236,9445872508951737270445),(1237,633901773896676296738548031508),(1238,9003002018649834152084),(1239,16107380790),(1240,9003074085041173471428),(1241,1139541012483932224),(1242,139105067114622),(1243,77379554481080115515695264),(1244,1022438076189417620),(1245,572024229395619902),(1246,35736275525641),(1247,9445881521098324631742),(1248,633901773896676368766358823117),(1249,2415992837),(1250,1139541013222129728),(1251,1139541010738348096),(1252,9408938480159858057399),(1253,9408902456312050704557),(1254,9003074085041038721187),(1255,8707908163813708046537),(1256,8389361715),(1257,69822948237334),(1258,9445881516150992011439),(1259,69825297104947),(1260,571991241496346666),(1261,5704810516),(1262,468414498119122961),(1263,499958389490360388),(1264,10846928735012479344649),(1265,8523849836),(1266,1582149281112950643513230092304390),(1267,1744450650320982405170890815881220),(1268,59380540940324),(1269,1053962173263970376),(1270,8117540287063193231493),(1271,9445818463005819084976),(1272,887268507200036962),(1273,77078097884011944036024503),(1274,499958389288804420),(1275,77077470564091997629104212),(1276,9003074086690306465988),(1277,9003096604688644874436),(1278,77380661380311127124738249),(1279,9003002020299303198916),(1280,170159296342097310894082946227815194075142),(1281,9076811514592278274246),(1282,9076883580983483097286),(1283,77380587593335932066791632),(1284,9408979020804519690448),(1285,1044962120432017571),(1286,1044961022799683717),(1287,1040457422299799716),(1288,9003002020299101733012),(1289,73752924596188818204934349),(1290,1004400035360940166),(1291,1148548761762881719),(1292,2555776747748960717202868393869318),(1293,1040435979809603734),(1294,1139531116543770772),(1295,563009334029361188),(1296,3691397127),(1297,1040457422434017446),(1298,73753035317191153861034117),(1299,752158319288533062),(1300,9445818463007429755073),(1301,10805059632),(1302,139105066270805),(1303,5192923331761572853466408125366472),(1304,9003074084491283415204),(1305,108308070047764),(1306,454914145604149268),(1307,77380661434358720297017517),(1308,486445941273698372),(1309,50583374045252),(1310,9003096605238333579428),(1311,141304224292990),(1312,50583374045204),(1313,6510092336),(1314,91813382119474),(1315,35738087776294),(1316,77077913394053208400593041),(1317,1351739),(1318,409625),(1319,483353),(1320,391843406298685460),(1321,1220667),(1322,6778478637),(1323,139648245415990),(1324,60480052568134),(1325,1220658),(1326,9003002017000365522994),(1327,77380144848956864352264368),(1328,35738087776281),(1329,16980598910),(1330,53332488618009),(1331,463926292795432998),(1332,391847256133091353),(1333,6174711828),(1334,50583239426073),(1335,1062978720045375689),(1336,2089281327771814240621441486815236),(1337,450596),(1338,67626139820052),(1339,563003285574426644),(1340,1351735),(1341,68726725247027),(1342,468430992672432175),(1343,35738087776288),(1344,554626153516774707917492453380),(1345,3691298838),(1346,77380144853462115059105968),(1347,8389607521),(1348,8389402683),(1349,753749),(1350,77380587633871627650564301),(1351,9445872512250876231885),(1352,9408924972660920434886),(1353,105014568083506),(1354,14351864145614343290884),(1355,69827377741886),(1356,53332421566534),(1357,134706349531311),(1358,8560329678483788947592),(1359,1144045712361414830),(1360,609131789255712062669834403895),(1361,8389361684),(1362,633898146676459607517467213856),(1363,1148550411634647238),(1364,8523849820),(1365,77380144848956865426071728),(1366,9003096601389707141321),(1367,8389361700),(1368,47834460635158),(1369,15905841277),(1370,696375),(1371,105565330776128),(1372,6174728277),(1373,131957100593356),(1374,8560284664479895593158),(1375,122605680648274),(1376,116559306727570),(1377,1044931879700324389),(1378,14832099453),(1379,9076798002144061104275),(1380,8560262142083443769353),(1381,596749970494485033661232152710),(1382,77380661380308376802107568),(1383,77380661380308928101400766),(1384,3210102802482041643047),(1385,1085495068914647213),(1386,1071983720276877478),(1387,1130524467246309524),(1388,1810517),(1389,2576128491667288936085706539925510),(1390,9445818463007228428464),(1391,8892375604548789969060),(1392,9445881518900375281854),(1393,77380661380311125580972207),(1394,9445881518899032973502),(1395,14831755284),(1396,66195256380948201331654803),(1397,77380144799411771899830473),(1398,9408924968811891450057),(1399,1024085),(1400,9408979012007084335256),(1401,9408924972110761877670),(1402,9076653868811560558742),(1403,3837377677628564643910),(1404,9408965512754617630815),(1405,1076417492459208742),(1406,5704736793),(1407,4706086069875033720018330048471174),(1408,423386199433338905),(1409,8781695141208057897161),(1410,77380661308244735987212448),(1411,495453140528439334),(1412,2150185509078721673959301611405318),(1413,117659959255191),(1414,1148547113166889158),(1415,14757827656764711682078),(1416,1053962173263855674),(1417,1139548708125474840),(1418,1053962173263740972),(1419,1053962173263904832),(1420,1139541013557887076),(1421,8523413673437543301283),(1422,463926291855884326),(1423,3763460089245669244944),(1424,1044931881579372553),(1425,1053962173263822902),(1426,963857191877664917),(1427,262470492148165809933201719312),(1428,119688341966159519812812806),(1429,1677885447),(1430,572024227046481959),(1431,2150158270771006041674036698923024),(1432,9224362949183414198299),(1433,9003074084491283243209),(1434,572024229194113083),(1435,8187830322),(1436,8523825231),(1437,12961311719268798633165134868131160070),(1438,141304223744064),(1439,141304223498319),(1440,35738087579673),(1441,68726255485005),(1442,141304224292960),(1443,6510207008),(1444,5071211541165355067697819817230470),(1445,139104126533676),(1446,999917878961954963),(1447,141304359002208),(1448,102266796236867),(1449,67074370527258),(1450,47834259251231),(1451,53330676416537),(1452,139104127500388),(1453,1139541013557977306),(1454,14647169694374115295238),(1455,9408924974859943682249),(1456,9445872513900143747292),(1457,1135035763589218428),(1458,119686534126683053747281926),(1459,328780366661976081),(1460,9408938480160462266546),(1461,9003074084491283210404),(1462,12214222855),(1463,6510313551),(1464,549484237871685667),(1465,1157550457016320096),(1466,170156138857637947955733449976270035296262),(1467,9445881518900375281886),(1468,38388006958738543791849521),(1469,8389304379),(1470,170157302175528129783450955514526300479494),(1471,131400163344478),(1472,8523849813),(1473,1062977070777917636),(1474,8523368657784315240595),(1475,8389353557),(1476,3984965149814021595204),(1477,572024230268117079),(1478,5192928283521803164900276073914438),(1479,1022435876964696212),(1480,9408947486809692741830),(1481,70126147119328882098208916),(1482,887309743919513732),(1483,8375812720143709257879),(1484,968391031162069145),(1485,262469585527588075253608267780),(1486,9261238419632245866620),(1487,77380661308244186231382176),(1488,3579091706258489786385),(1489,1139531116745236628),(1490,72846340934460285912645768),(1491,4990007617582793082266799927664660),(1492,38386272762113288682528774),(1493,55528692809733),(1494,53330676473887),(1495,1148520721598955670),(1496,8671001134076987064454),(1497,53327991848980),(1498,1144036915530088609),(1499,4058752127208774099017),(1500,436900847076114497),(1501,1040435979809603607),(1502,68725181620269),(1503,633902075796053850299727372496),(1504,4685909891718998056985),(1505,9002970490153102155909),(1506,75869098223371226216620180),(1507,4058752127208035762198),(1508,617050328923709510),(1509,2576170576490284032236265043787782),(1510,9003002018649968648388),(1511,119989614167855545297821702),(1512,51682885673030),(1513,819742003801809045),(1514,102264849563706),(1515,68726725304412),(1516,9076770979996407218271),(1517,69825498456095),(1518,6778445869),(1519,68725987065881),(1520,1351829),(1521,3984965149813551734804),(1522,4612172464368527310916),(1523,59380608049188),(1524,1582191371073917402551153833590788),(1525,1787965338365927430),(1526,73752444949314399923814450),(1527,554002134774620228),(1528,1787965338365771780),(1529,119688268377364150849486914),(1530,59380608049197),(1531,8389402715),(1532,1031449121452834983),(1533,8560320691627646886052),(1534,11207688247),(1535,529870376669163829950157144080),(1536,391851654649405465),(1537,3800421132487614578713),(1538,954878033391034500),(1539,14462814860124271362078),(1540,9445881522747860492493),(1541,20771155021009460529056559064525438982),(1542,8389484589),(1543,8560226109437932765329),(1544,9445818464105330712752),(1545,53332622319625),(1546,9445881521099398504607),(1547,1148550411634393254),(1548,10883930309550351187974),(1549,68726456885293),(1550,9076883580983483097254),(1551,1085496718316462281),(1552,9335115478367811158212),(1553,7084410014100092207265),(1554,1139543212379906244),(1555,42374031018164138426952656764039053396),(1556,57181383196708),(1557,8389484645),(1558,19),(1559,77380144830940816776495277),(1560,14647012056841010069508),(1561,1053968771273293926),(1562,8634058123378244501636),(1563,127006143783075),(1564,9076838541684244783250),(1565,8523849825),(1566,14228324373),(1567,9445881518899301408958),(1568,40134322102277),(1569,119988322769652000655196164),(1570,5192928283521803781939608538972294),(1571,9408965512754818982063),(1572,1053968221517553861),(1573,53331616079897),(1574,572024229798092847),(1575,68725986951200),(1576,123153825833025),(1577,633902378359595186578265948374),(1578,9445881518900173562039),(1579,572010484829044798),(1580,1053965472738410592),(1581,119688268377361402070417474),(1582,15302344762),(1583,436899746289295377),(1584,4949472510447701054496573549084804),(1585,1108016365787996323),(1586,9445872513899808121045),(1587,9445872506202085826686),(1588,127008962560183),(1589,1112518865903722660),(1590,563006585048735789),(1591,1144042962843959422),(1592,468429893161000965),(1593,1053962173935091798),(1594,9335119977568653639776),(1595,436896996301938708),(1596,8449581680390569533588),(1597,463926292661215268),(1598,1144036915731415198),(1599,9445746392767196111008),(1600,980477830443131674390876635142),(1601,1112518866104737967),(1602,71335183677956398759051412),(1603,8744815141316914987162),(1604,4949487365123820263231097694355608),(1605,1085497816955330684),(1606,77380661380311127191584943),(1607,1085497817693896828),(1608,68726255525965),(1609,3020062725),(1610,9003096604688644874404),(1611,563017030409355309),(1612,13540261456164526620678),(1613,69827176415279),(1614,6778363924),(1615,55528693014548),(1616,55529296994324),(1617,14361993295),(1618,9372085528807870210174),(1619,69822948237350),(1620,294937),(1621,47832917008409),(1622,9777071615334374490116),(1623,1148541615004516551),(1624,121510263521344),(1625,1026937273474383893),(1626,8855504637148823593123),(1627,5172635968584006336684446965211300),(1628,131956697792617),(1629,69823350890534),(1630,59380540940333),(1631,1139539363417989216),(1632,35738087776304),(1633,563005484933226569),(1634,574473093494163105768159641732),(1635,20771013044145257318815120054573842438),(1636,9408979023553500029150),(1637,1153061699789250623),(1638,72846340934460285912260741),(1639,619044377030187124733630783666),(1640,837758600931737620),(1641,77380144857966264442298513),(1642,9445818464107210014865),(1643,1053967671761666148),(1644,1053962173263577112),(1645,1040423333747884166),(1646,1153061708313092311),(1647,314468205850253739165141688342),(1648,77380144848956864553558161),(1649,5192928283521803664847668568522886),(1650,77380661380308376332140689),(1651,941309501624598596),(1652,76473192162267170082062360),(1653,79792941346134117385961476),(1654,16107618324),(1655,14610172622886114959366),(1656,6510272597),(1657,35737148063761),(1658,117661972045910),(1659,6308945927),(1660,117656267792451),(1661,138552693219425),(1662,3837386685926861209608),(1663,1139543212245663877),(1664,163424407381511107640194809860),(1665,3837386691973973581859),(1666,47833453600787),(1667,7822104104220903350296),(1668,114905475416096),(1669,53332622581777),(1670,269896318663066720822047588356),(1671,72846230213461798211363014),(1672,53332153114644),(1673,463922444504834121),(1674,1040435980078080150),(1675,1085486270942593169),(1676,116004785676358),(1677,837739356458065985),(1678,60480119693379),(1679,8449581680389965529241),(1680,7859177755599434850368),(1681,3837283095438648811537),(1682,57181383196717),(1683,837769594772398143),(1684,130299040931876),(1685,76473450488741795987030100),(1686,8191327264457341788313),(1687,9335106469518751998149),(1688,138546988474418),(1689,1220663),(1690,1139543212245655771),(1691,1031424381300129846),(1692,1139543212245655748),(1693,1112518865903722669),(1694,8523472958),(1695,436899744678412305),(1696,77380587633871627650605261),(1697,463926291520135173),(1698,12483739699),(1699,59380406493229),(1700,163859),(1701,59380608049219),(1702,696339),(1703,534852968530387177594783252633),(1704,4612154448320548937796),(1705,138548733771830),(1706,125357748199527),(1707,8855396511171925418130),(1708,1139531116745236501),(1709,75869098223371226418159803),(1710,17614096554156082120578499694978711556),(1711,8449599696438547390597),(1712,9335178533710396661980),(1713,69218973125754595333841030),(1714,51133398310982),(1715,73753367372096930460573892),(1716,74357608907455764484284594),(1717,123315045777652445849600045),(1718,1053968221181878363),(1719,1351700),(1720,896319142197739652),(1721,391847256401567769),(1722,5192893613643958075426354706776216),(1723,89070643503128),(1724,116560514154520),(1725,139104328458298),(1726,116558500888630),(1727,125354594041910),(1728,75566940623005555088785586),(1729,9297978736455878959163),(1730,12483076181),(1731,16107651157),(1732,1135032458946576469),(1733,3800484189480675581997),(1734,42540427911504256740660273025220419760),(1735,8264979114614571147327),(1736,139104327516204),(1737,1135007169977688089),(1738,123157516910612),(1739,138550679928852),(1740,9445818463005349118097),(1741,35738289037351),(1742,3691356195),(1743,119988322792174397308321796),(1744,20771682437944927484341262779271921668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475663,get4 s2475663 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475663 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af24c4c6a51311 0xd4414980d91b42 0x1dac25b86be9b43 0x368e1488beb0ca6) (w 0x36962f485e1043a 0x2fca6cfc88b1b3d 0x32da6d3c76b0d2e 0x167265bc6810cde)) (q (w 0x36945ab459d81d6 0xf7c1354da19b42 0x305e0f68c169b4b 0x250a6b3cc491acd) (w 0xdfc6ba4da981aa 0x7541ae8ade9b57 0x11d45824dad8b7a 0x36be4dc8578960b))) (q (q (w 0x82a39dc5f70e75 0x24fa105c6790cea 0x1ac44df8db185be 0x944605894c937f) (w 0x2f1a6d9c191064a 0x167c46f83730b4e 0xa9c30f837b03ba 0x10e413f87950702)) (q (w 0xbac00e8731029a 0x47c128824f05be 0x1b4c19283210236 0x238444287c51172) (w 0x60c03388d901ea 0x238c40b89bf181a 0x7603388db106a 0x20d400e8a6110a1)))) (q (q (q (w 0x22e441a8db300ce 0x238c40b88850f8a 0x17f4326401d80ce 0x30fc2848c268873) (w 0x1ac418586ed0dd6 0x214447085b90d0e 0x205c2b288dd149e 0x368446d459f80ce)) (q (w 0x1f1445c801d0b3e 0x19c4718817110a 0x167e37d88e0803b 0x1f1445c8db311b6) (w 0x26fe0338817110a 0x21422cfc0670b3d 0x12dc6ae4a619512 0x14646d180d9019a))) (q (q (w 0x6440af815307a2 0x367c06c895a87a3 0x30341e8871d1432 0xc94128824f129a) (w 0x26fc2cf88db0322 0x221440b88e3003a 0x1b4c03388b90f8a 0x105c66d8af2803b)) (q (w 0x2bb429c816306fa 0x2e445bb88a7160a 0x10ac4c0868512ba 0xc7a1e8c4750a0a) (w 0x229e174859f849e 0x2576199833508c5 0x26066cf81c317d5 0x26fe18c81130569))))) (q (q (q (q (w 0xd92579c18d19e5 0x326430f4b0582be 0x3ac4694c2787e6 0xdcc2d3858c987f) (w 0x8a410b89249933 0x1af415d814f063e 0x1abc25842178d32 0x30ac606881c99b7)) (q (w 0x1bcc29786ea99e7 0xccc3c188ba8a5f 0x2744b087351432 0xf4c328869502be) (w 0x1afc5ef851f168e 0xf454487ab0d86 0x13245548b57045a 0x3d44ae48bb8322))) (q (q (w 0x1a5434c89610602 0x1d6c36186bf07a6 0x1e0c28f84fd0e6a 0x57c5a3803d0e6a) (w 0x27ca180c1910a32 0x30ba3adc6870b66 0x88416647838b72 0x117c07c8b1e8443)) (q (w 0x136c225495d88c2 0x2f324f9c66b0cba 0x17dc00b4b1f88ea 0x16e443a4bdf8c16) (w 0x337e66f8464985f 0x16cc465c6831195 0xaec11886da9abb 0x83c2eb423185ea)))) (q (q (q (w 0x181c216888085eb 0x24d4449844d0bea 0x367e1ae84db0902 0x36864008d610ff5) (w 0x1daa664c5011991 0x30343618da3898a 0x33a626b8ce89b67 0x254449c81891651)) (q (w 0x12c43f784e7015a 0x33a41b487e90276 0x1fac20281a7199e 0x1e7c3f987ed0f3a) (w 0x2a7a202c5150da6 0x19144d18419010a 0x1014381826d177e 0x154c2bd81c3037a))) (q (q (w 0x19bc33a86770aaa 0x1cb42fd85b90cd2 0x14540dd86d30cfa 0x1ff440088030702) (w 0x341c3fb4405838a 0x24c42c98cc4953f 0x35d400a80a5013e 0x136c0738971134a)) (q (w 0x2962088ccd0e02 0x2ca2085c68b0215 0x1f94202825105b2 0x24e4192880305a6) (w 0x1fa43f8818b1876 0x1fb43ce87f3034e 0x16a45f344058ff6 0xbb468a87e68b27)))))) (q (q (q (q (q (w 0x119462b80eb05be 0x1fe427781a70fd2 0x1fb43ce837106f2 0x25c620287fb0fe6) (w 0x194416f8bbb08c1 0x18542778b8b0dbe 0x166c2cc87f90cee 0x1a2c2da81ed0216)) (q (w 0x10143fd8a9f0da6 0x1e745d4410b92e2 0x1f9c17687f30fda 0x73c0fa410b8216) (w 0x15445078893141a 0x1b6c5bc831e83eb 0x15ba202c693152e 0xa6414880cb0cae))) (q (q (w 0x25c6359867a8adf 0x192a4d2c2e70809 0x332c2324b79882a 0x2eee07a8c01178e) (w 0x31da508c3411421 0x189462a4bbf81aa 0x315e34c865a98ab 0x331637582410bb1)) (q (w 0x17de30585f7162d 0x3602665c02717d1 0x19fc5d1844f0cd6 0xac40528daa999b) (w 0x1c0426d85bd055a 0x14e46b084ff0902 0x1c0449a86030822 0x29624084db14c6)))) (q (q (q (w 0x29442181c51279 0x35842808903104a 0x104449a86030a72 0x120453184db0e02) (w 0xcf422540a58196 0x6400780170672 0x2945d14d078796 0x24d46a085f11a0e)) (q (w 0x1204531867f0e02 0x65409e40a589b6 0x2e7c3e1843501ce 0x183c169890d0a02) (w 0xef40528a63126a 0x224c33f84a90792 0x1db426d8481085a 0x294486413d8a2a))) (q (q (w 0xe942c8839c8c1f 0x67c042809f0c62 0x341c4d189b70816 0x1bb437585090b9a) (w 0x24d426d867f0902 0x1edc1ce46318dee 0x173c33d47b7874a 0x173e1ab84471a0e)) (q (w 0x14b6240852d0f6d 0x14b43dbc4130a71 0x240168471011a 0x173c225842f01ce) (w 0x18c4187830d0586 0x2bc426d89350902 0x1fd2016c6f70cfe 0x2fc64386e50f6e))))) (q (q (q (q (w 0xd5c0738d070022 0x19b433589f30952 0x136c33f8481005a 0x85416b86f7126a) (w 0x28dc2fc8d06805b 0x2fe37b84db0cfe 0x1bdc49a802d11ad 0x7ec5278856805b)) (q (w 0x2022161c8011a8a 0x263c16187e5149e 0xcac63f8d070b9a 0x367c1688481017e) (w 0x136c37b8935005a 0x19b4643402d8cfe 0x1fd2161c5cd0dd6 0x2594161c2c30fb6))) (q (q (w 0x14b62a1853d0826 0x6540cc813f0585 0x1baa161c6f70a5a 0x12c1bf85910fea) (w 0x664093839d074a 0x26dc20589f3179a 0xb5c1618d071346 0x2fc016834d0566)) (q (w 0x19fc24086f7126a 0x35bc2bf402d89b6 0xb4486412786ba 0xb60528a63027a) (w 0x151c3c28b1b103d 0x15c42b481bb038a 0x2c344c88596827b 0x2d62161c5a11222)))) (q (q (q (w 0x10bc33c89b9027a 0xd7c1a0867f089e 0x11345d180bf0bb6 0xb0c2e9848109b6) (w 0x333437b89350b9a 0xd741af83570cf2 0x113c335842f089a 0x120426d89b90cfe)) (q (w 0x298c052802d0c1e 0x28340e7833a805b 0x2966b185bb1a3e 0x30d205fc6ad0c59) (w 0xa4209ec35f06ae 0x69410442c39a8a 0x329c4ec86db015e 0x8c401382f313a6))) (q (q (w 0xa8c0ad80fc8413 0x2c246a840fd854e 0x31c421384251736 0x40c23742318cb6) (w 0x1a7c32d41038866 0xf9c1b7440b84ee 0x142c0fc436f8062 0xf9e21884691406)) (q (w 0x30345de8b870ed5 0x1a543d58a00884b 0x14b636185e50d7e 0x196a2c8c5511461) (w 0x3346a445cf892a 0x17e63408bc48ba7 0x183e2d383731775 0x482316c2ed1751))))))) (q (q (q (q (q (q (w 0x60c0a38631937a 0x2d745f546e581aa 0x26462698c888f6f 0x134425f8b7513c9) (w 0xbc41778aa9064a 0x1f5406a8183127e 0x4824d1c8c9112a 0xbbc13c82991676)) (q (w 0x24fc149832505e2 0x3a4dbc18301aa 0x30ca4dec5ef0bfa 0x24ca4f9c6b50d66) (w 0x55c2bc4a018d22 0x16e432f866f1402 0x2412500c90504ee 0x28c632f866f1ace))) (q (q (w 0x27cc51885b91209 0x280442c86b50d66 0x2806380890493e7 0x4f435385f11269) (w 0x28c63808aeb09fe 0x29cc51bc32d0525 0x6b2575c27d029e 0x53c11580991832)) (q (w 0x330419082a30576 0x6b634c82e104fa 0x2732578c8c90faa 0x357c1a6879903a2) (w 0xcb23ccc5ff0d02 0x24e24e6c2e1175a 0x19c00348bb9176 0x1e00388de9637)))) (q (q (q (w 0x1baa532c4c314c9 0xbe430c4b3b8d0a 0x1cdc397870f09fa 0x841e783530ebe) (w 0x29941c3809701e2 0x25ec25a8a750a32 0x130c06b81210236 0x269c2938aec8043)) (q (w 0x3c62ed8788812f 0xd4e20884811a1d 0x26821c3c69f12c5 0x1ca43ca43cf8dea) (w 0x30b43d58068896b 0x62c49c85278992 0x1f544838af11486 0x18665d688c9112a))) (q (q (w 0x207c61684f10521 0xba4170885905a6 0x232444a87d51272 0x186630c8bad04ea) (w 0x56c04a801f119d 0x46c0908321064a 0xa4c13c82990322 0x1864158883c8e1f)) (q (w 0x1ca606a870e8c33 0x22543ea86190ffe 0x36a43ff46199192 0x21cc15682b3107a) (w 0x2bfa30cc6190e6f 0x324a467c35d090a 0x11e4227496381b2 0xb4442c4a658856))))) (q (q (q (q (w 0x1a143df8ce294eb 0x263e37c898e95db 0x1daa578c4851ac5 0x30c42124aff96ba) (w 0x276c0158298884b 0x121468f49db81c2 0xa40158296973f 0x1a7c104435586aa)) (q (w 0xc1437c86ec8413 0x29d237cc6870d4a 0x260c24d4a7595fa 0x103e33e85fb081e) (w 0x23f224dca4f0ffd 0x358406a881f193a 0x126c42c86ab05a6 0x23d426d87ff120a))) (q (q (w 0x24cc524449b8c32 0x268c484895304de 0x23d43eb89f30b72 0x2a8a137c7ff0c32) (w 0x9e40e48937097e 0x178c2e982930532 0x20f24a9c0d50bba 0x29d44394983855a)) (q (w 0x1ffa4d1c7ff00ce 0x4564d18907022a 0x260a4d1c2010155 0x260e3ff80d51286) (w 0x237c13786530525 0x260c43982b5022a 0x9be3ff80d5120a 0x8b432c8b550dc9)))) (q (q (q (w 0x3542468293127e 0x29264db89088dcb 0x186447a890507a2 0x9bc47e86e511d6) (w 0x23243ff898310e6 0x45446f87d5112a 0x9bc37d8a4884df 0x232444a87d5120a)) (q (w 0x21cc3ff861911ea 0x126c483426f9306 0x45608a88df04de 0x180c3688a5315ad) (w 0x19fc26d89050e02 0x186447a80070906 0x1e40f81150226 0x237a137c2571919))) (q (q (w 0x207c30189350bda 0x1a9430c88f50dee 0x1e48280071212 0x18a431b835b0a7d) (w 0x126e26a85011992 0x8543ffc31905ad 0x452003c859000e 0x2ad441e481f8562)) (q (w 0x25e242cc8df103e 0x112c22e80631462 0x35842f88c33085a 0x45424187d71a82) (w 0x1aac49a84db0cfe 0x2414003861911ea 0x186447a8a0110b2 0x7042688936800f)))))) (q (q (q (q (q (w 0x29cc06e80cf0a5a 0x14b661587ab1286 0x241c46488950faa 0x19dc66747d5800e) (w 0x230c635857909a6 0x27cc3408adf0f32 0x23f40ea85b90bfe 0x186447a84830faa)) (q (w 0x4560038907022a 0x20f408a8ab511bd 0x1c16e8905103e 0x34c21240078632) (w 0x1092069c29301c2 0x1c39b41159a9a 0x1096065870e800f 0x26da30cc2b10f3d))) (q (q (w 0x1ecc3da87c10076 0x1f8c00980110012 0x18640238049175e 0x204044891f055a) (w 0x1eea024c7a7010e 0xac43d346199636 0x35dc52780488e6f 0x1eca024c7370026)) (q (w 0x2400882d10c5a 0x1ed43e0803b0026 0xacc0d047378092 0x32c09780870102) (w 0x9d41498045008e 0x31dc02441a18092 0xb3416782128f33 0x4c16f82ed0f5e)))) (q (q (q (w 0x199c33680490112 0x2a5c39b87de8f4f 0xe1c1e4891f0f4e 0x1a143f1851102da) (w 0x22404380811292 0x11c23584e70092 0x130c3dd416d8096 0x2400887cf02da)) (q (w 0x3543cc416d8026 0x6846bb816d0f96 0x4c00480110f9e 0x4fc252898682db) (w 0x129606c8baa827f 0x240088bbf0f9d 0x4c0d08d770092 0x139c0c285188e6f))) (q (q (w 0x11c39b87cb08d6 0x2400887cf0096 0x5b400981a11aee 0x5b60c78ba08097) (w 0x35da0c7c6850e71 0x12413a8013149a 0x11ae61680688343 0xb4c3d18c2d09e1)) (q (w 0x273448f832d05d2 0x12413a82930522 0x22401d87b50f82 0x11aa39bc0870102) (w 0x62c52189170992 0xa444e6891b065a 0x1f0402482750526 0x1cdc3ef803b0f6a))))) (q (q (q (q (w 0x443e787b31236 0x11e43e580130012 0x12e024804b0342 0x12c0d0c2b30341) (w 0x1eec03b87ce8097 0x4c00880090096 0x21c008813e8097 0x66c53f87b2827f)) (q (w 0x120c065812f02ea 0x44527879f0526 0x1140098009008e 0x25ac02482750096) (w 0x11ae00480110026 0x1eea39bc1510641 0x24008846b156a 0x1eba235c0490026))) (q (q (w 0x12ec21041a18342 0x1f7c29687d28843 0x1f0401d867f0d02 0x21c55a89730f6a) (w 0x1ce602480810112 0x14b42eb82d30fbd 0x19ac3e982cd0a5e 0x11342278c490cf2)) (q (w 0x244c35883cb09b2 0xc8416f8739027e 0x114023812f02ea 0x25cc06a879f0906) (w 0x2040448087156a 0xec3da862d0f22 0x4c14980cb0f82 0x9d40d080090022)))) (q (q (q (w 0xf2e025846b0092 0x18b43c886230fb5 0x4c3e0803b0f6a 0xf2c02481a10022) (w 0x136c16e47998012 0x19ac166844f041a 0xf2c3cc852f0cda 0xc8416f8739027e)) (q (w 0x1ac4241812f02ea 0x3543c889730f3e 0xa4c3168ab50196 0x4c00480470022) (w 0x1143da87c10076 0x12c04480870102 0xc64235804904ea 0x9b456e40098342))) (q (q (w 0x4e2c1868e8023 0xdf201dc5ab000d 0x160c31940458b06 0x1262c1837e808f) (w 0x1a025c551000d 0x189400340818aae 0x2262c18910810f 0x1a09fc595000d)) (q (w 0x165c00341a18b36 0xdfe2cc800686fb 0x6d20f8c58303e1 0x16c400341b58b06) (w 0x11ae2d680068797 0x1a297c68b000d 0x16bc00345518b6a 0x16562d980068aaf)))))))) (q (q (q (q (q (q (q (w 0x1a2cbc689000d 0x7b400345998d06 0x15662ac800683db 0x1a2cdc621000d) (w 0x189c00345ab8c56 0xde61bc80068b5b 0x1a0f7c1ef000d 0x7ac00341e983d2)) (q (w 0x16be4cd800683d7 0x1a2d8ca23000d 0x2a4400345b3941e 0x188656680068b6b) (w 0x1a312c62f000d 0x2c3400346279536 0x18b65b580068c57 0x1a317cb33000d))) (q (q (w 0x2a9c0034633970a 0x5f60be80068cdb 0x1a341cc15000d 0x15840034689984a) (w 0x1a2e51e80068ac3 0x1a347cc1d000d 0x2b3c0034739983e 0x1e7e58180068f33)) (q (w 0x8f23d1c84f000d 0x30e4003423d8b06 0x1ebe61b80068f4f 0x1a1fcc3f9000d) (w 0x16c00346418c82 0x1ed6505800680b7 0x1a122c245000d 0xa1400343918722)))) (q (q (q (w 0x1f065af8006850b 0x1a3e5c9fd000d 0xfdc00347d39362 0x1f56495800687ef) (w 0x1a3ebcce5000d 0x22c400347db9396 0x1f8e51780068fbf 0x1a40fca9d000d)) (q (w 0x318c003483d98d2 0x216650d8006909f 0x1a439ca05000d 0x2704003489595aa) (w 0x232660b80069163 0x1a247c583091d 0x357400345839196 0x1d6e3ad80069197))) (q (q (w 0x1a085c10b000d 0x157c00345918b22 0x237e62a80068abf 0x1bba003c1f5000d) (w 0x6820fac629060e 0x23ae2ca852f03da 0x23d62de8415181d 0x1e444e489430f8d)) (q (w 0x1dec3ae832f136e 0x1ecc06a833d067e 0x23f606a8cd10012 0x14542418cbf1a0d) (w 0x23f633f88fc920b 0x241e03387bb0632 0x3cc04a8b751249 0x46c0908321045a))))) (q (q (q (q (w 0x32c0c1848d0f56 0x278c25983db105a 0x1dec3ae832f1552 0x3ce00480670f76) (w 0x2c7c41684250f9d 0x3cc3cd8aa90966 0x1dec3ae832f0672 0x2440780670f76)) (q (w 0x1e5c4a989e281e7 0xcbc40780f30d02 0x19c3dd877b0eba 0x19c47e87ba81e7) (w 0x1e02079c31901e6 0x176c44387970bca 0x3640dd86950d2e 0x29cc2e986bf0d86))) (q (q (w 0x272425987c71546 0x1d741978339105a 0x1eec19e833f0ef6 0x241c407879100ce) (w 0xf1c1dd83c51622 0x1a5c3c040d98012 0x1afc3618291094a 0x30ac2e9856513a2)) (q (w 0x129608980e6884b 0x1f3c5c886e50f35 0x1dec3ae832f0676 0x1a043cb865d0f22) (w 0x12cc07984a5105a 0x368c00480670f76 0x1e5c3db8c2b0ef6 0x12cc252882d0d02)))) (q (q (q (w 0x1d742e980670f76 0x1922372c009065e 0x1a0c37482690a52 0x1df46b28373010e) (w 0x2e4424086fb0f36 0x1af43e785db0036 0x1e143728697096e 0x197c34087970aca)) (q (w 0x1294416844d0cba 0xce419d80f30f22 0x2425980670f76 0x1e5c34080d8894b) (w 0x2a8c0658425132a 0x1dec3ae832f01e6 0x36625280670f76 0x36606c8907101d))) (q (q (w 0x7e430c867f1209 0xeec1e283c70da6 0x2406c87ef0632 0xf1606a8bb281e7) (w 0x279a1e3c47708d1 0xb8c2cf4425807e 0x6f41498b411996 0x35aa252c2770522)) (q (w 0x1af44ca82190932 0x2bcc25242198d32 0x12960f4837e8933 0x12de33f84db163d) (w 0x167e6d482b31001 0x238230cc4c90d85 0x133c36146e5956a 0x24e00480928ebb)))))) (q (q (q (q (q (w 0x25ba046c0090119 0x241ad477d8012 0x1e060048a1486b7 0x9a238bc0090e2d) (w 0x243df42698012 0x1e4600487f48f0b 0x2052188c0090621 0x2444f47978012)) (q (w 0xeee00483ba8f7f 0x263219ec0090679 0x2419f47f58012 0xce60048338867f) (w 0x4ea407c009112d 0x24419413b8012 0x11c60048470902b 0x2e52416c0091761))) (q (q (w 0x240be48338012 0x1e8e00487a282fb 0x358a122c0090489 0x2456548978012) (w 0x23f60048b48913f 0x292482c0091889 0x2401b40a58012 0x4f6004813c806f)) (q (w 0x25a003c009000d 0x2446740978012 0x241e0048aec919f 0x126a484c00915e1) (w 0xa2c00d40098012 0x165c33d449b8512 0x1cdc19649118856 0x1cde16f8bfc865b)))) (q (q (q (w 0x1fea45fc289117d 0x293c42a49138566 0x244c47c891785a2 0x8ec1888314923f) (w 0x191466a81730f22 0x1654495c6eb0dd2 0x37c46d4935810e 0x25be158883892d7)) (q (w 0x1a0c3c888150fad 0xac46ca49738ac2 0x19c3fd896b92d6 0x247e46d891f10de) (w 0x22b24bcc485000d 0xb5c3c887d70b26 0x2d3c2b08683102a 0x206c0e286a90632))) (q (q (w 0x7e44db810a9307 0x23cc4c1898d91f6 0x176c2fd860118ea 0xc643e6888d1182) (w 0x223446089b69307 0x166449a49958f9a 0x1a9c4c68b4f1337 0x1f3444688c1197e)) (q (w 0x42a4c6c9830632 0x26c647d81f9132a 0xc6433f898d079e 0x1a944cd49839306) (w 0x180c4d8898d969e 0xc6447b891f1306 0x293c3fd498391f2 0x26c618c81f91337))))) (q (q (q (q (w 0x270659d8b991241 0x143c34383150ddd 0x27044cd49cb98a6 0x106404280831396) (w 0x188c32285bd008a 0x319c65f84df12b2 0x1b4c5a786a5079e 0xc6433f88551362)) (q (w 0x256616982630c06 0x2a24cac9950ff5 0x32fc504862314de 0x17ec2dc89891812) (w 0x23ca054c76d11f6 0x3544ca80a9193a 0x26564ac881b0ff6 0x17645e1820f0fe9))) (q (q (w 0x2054334866b0202 0x121403186451256 0x20e24cdc6230b7a 0x1bac34389b194e6) (w 0x270449789b09383 0x7145a786ab0c46 0x2a447989591036 0x26c618c81f90da6)) (q (w 0x32fc1e785db17cd 0x23cc0e285a31362 0x26540fc86d30152 0x256440d83190cfe) (w 0x260c4ac831905ae 0x2a648f88f911ee 0x21ba48fc7031519 0x121405249598566)))) (q (q (q (w 0x17c42cd8644814b 0x260e2ca870304da 0x17624cac5f514dd 0x26c635380810b36) (w 0x25624e0c35d0d11 0x245c43749598152 0x155c3e949178ff6 0x256448b49cb8bea)) (q (w 0x16ba054c0a911f2 0x16541bf48f988ee 0x256604386e8922f 0x40a4e6c5fb0d15) (w 0x12c33d49e786f2 0x166404386ea93e7 0x124c1ed876893fb 0x1b6c6068aa913c6))) (q (q (w 0x160a500c693152e 0x1e8a2c1c03b0096 0x1e8e13686fd188e 0x160c502c1fb11e5) (w 0x2cb45004a0b84ea 0x23dc50588fb0d26 0x28060ee80a9111a 0x3162505cc470119)) (q (w 0x337405f86290582 0xe5c24740bf8c52 0x19c43568cb70a1a 0x2fc3428907011a) (w 0x2fe37e86850f0a 0x316423786631929 0x1941cc83590726 0x31ac2bd8491005e))))))) (q (q (q (q (q (q (w 0x23ec4f185db1ad6 0x239c38f808f017e 0x1fec65580ed14e2 0x9b42dc82030566) (w 0x3ac460888d0f9a 0x2f7447981df03ba 0x9d4152898b1402 0x169c45640bf8152)) (q (w 0xc840a88a3681db 0x70c47b80bf10de 0x1f341528a730376 0x9d440d88c1111a) (w 0x5462aa833e817f 0xd6640d82751409 0x22fc1bd8b691891 0x16cc42a8c950afa))) (q (q (w 0x236c10c8681141a 0x70c0de81150e3e 0xa9c53980af0376 0x19b42c181dd0526) (w 0x2a4460888d0f9a 0x86602585b904ea 0x454345868111b5 0x1af40dd81c30bb6)) (q (w 0x86447d869314e6 0x2a4460888d0f9a 0x45647b83591036 0x1fd421580e308a1) (w 0x2e7c0e781d70092 0xd743408063112e 0x1a0452d8a648433 0xf8c1ef83a48727)))) (q (q (q (w 0x22343e680d2872f 0xe6613a80a91182 0x1a1422884a11891 0x2aa414988fb0196) (w 0xe4c0dd84b3192a 0x11e410c804514e6 0x16e413a80a90856 0x8dc30f43938d02)) (q (w 0x1514554858907c7 0xd542be83ab09a2 0x1c943af8ceb0682 0x30c43888a950f1e) (w 0x70c0de82931a0a 0x169c1b98a730376 0x239c0248b9f115a 0x22343e681130726))) (q (q (w 0x16e42ae82750152 0xe4e1cc88db0d02 0x4541c98da90ff5 0x206c05f88f706b2) (w 0x2fc1568838817f 0xc9410e8298822b 0x23040c180d51106 0x2a43e6888d1302)) (q (w 0x10bc0e7803686b3 0x154c6b48c950aee 0xe4e34085b90bde 0x206c08a835910dd) (w 0x2fc4b741158ff6 0x168c50f40bf822a 0x277208ac5e5038a 0x186c32c8adb06aa))))) (q (q (q (q (w 0x2dc1b98bc708c6 0x1d846b5873f09ee 0x30344f185e90ed6 0x1c4a05bc4f50b4e) (w 0x151c2af435589a2 0x315a1acc5690a8a 0x16ec512439984fa 0x1bbc02280868757)) (q (w 0x7a4465448f88d2 0x16dc4c944f78ab2 0x1aee26786ba8c37 0xa4c32989530d79) (w 0x56c4f2475f81aa 0x8541928321045a 0x1f34460811b017e 0x2baa3b0c18301aa))) (q (q (w 0x1f3415888391b1e 0x1d843fd88c1111a 0x206e05488550d32 0x230444687cd0a59) (w 0x23cc15888390152 0xa9244bc7610ff6 0x9d45398293065a 0x169c67e88e6865b)) (q (w 0x82c19e48bf915a 0x11445f846f0206 0x15c031812d024a 0x206c2c18203009a) (w 0x1d843fd81f904c6 0x31ac56f83410632 0x225c0ea85b90bfe 0x68c5404125817e)))) (q (q (q (w 0x1f3c06780dd011e 0x2fc11280310e8e 0x191c1b88ce6825b 0x4b40da80870cda) (w 0xcb417482eb1286 0x22343e682b11072 0x1fec0fc82631182 0xd042ff83190ec2)) (q (w 0x75409285b915be 0x3012096c0bf112e 0x21c1fb86470d02 0x16e40ea8adf04c6) (w 0x2143a3420b8bfe 0xac40da81f1044a 0x4b400580150416 0x1fec0fc8263115a))) (q (q (w 0x75456f83190ec2 0x2fc44b85ff0b72 0x36b44b54125824a 0x225c3b087fb024a) (w 0x3b41fb4125817e 0x2fc0ea86811212 0xd0442480a881db 0x16e405f81d515be)) (q (w 0x225c09280ed11b6 0x2a647b87610ff6 0xaec0ee82050495 0x21ba076c27d0546) (w 0x2fe05f80a9059e 0x9dc14980d51225 0x2fc42a80a910de 0x366469487d68153)))))) (q (q (q (q (q (w 0x98412a808c817f 0x5400680e6824b 0xd74242877c802b 0x267c61d8804825b) (w 0xeda105c1f90152 0x70c214424b95fe 0x185c2a682d91716 0x9444b0871d1796)) (q (w 0x8b426382d30fca 0x24e45218bdb00d2 0x42c0c584b9185a 0x1fa4105880318a2) (w 0x1e743f98805034e 0x1a60fc80a90fda 0x64401e8b47136d 0x3fa085c0a900d2))) (q (q (w 0x35422b8121012a 0xbb40858cf9078a 0x253419285d3045a 0x1a40c88b4717b6) (w 0x228439440ff8152 0x64401e8b4701fe 0x13ca034c0a900d2 0x326c17e40ff82a6)) (q (w 0x109427789bb1826 0x194c13c801f01fe 0xa4c09082991286 0xf1452780d5030a) (w 0x1eb443380ff8ba6 0x1a43f5887910c2 0x147a034c1f90152 0x13a2085c3ff098a)))) (q (q (q (w 0x69e28f8519013a 0x82e1f783f30b11 0x124215899104b1 0xd741a9848113f6) (w 0x2f3402442558d02 0xd741a9848109b2 0x213212ac68104aa 0x22e2130c2d1149e)) (q (w 0x34f216cc06704aa 0xd6c4d342fd85da 0xd4e20886fb13aa 0x219a214cb1b1171) (w 0xd4c46a84290566 0x18c20883a30092 0xd4e2dc84870432 0x6ec1588a731061))) (q (q (w 0x219c18d80630406 0x147218dc5b90566 0x2a41f883ed030a 0xc6e054831b0fe6) (w 0x19c651809710cd 0xd4c3f982551172 0x25e2dc88d50636 0x98443382d900d1)) (q (w 0xacc0fc42618fe6 0x1b4c3a1826106a6 0x169c0ee88a5012e 0xfcc1f7820b0b1e) (w 0x82a04bc8cd0b72 0x25e04b88c50b46 0x195c2a281570e59 0x7e604b8547118a))))) (q (q (q (q (w 0x98604b864f1671 0x9c388872500a5 0xa4c3a88d4d071a 0x1a145c888b90522) (w 0x22942d383b9117a 0xfc41f783ed008a 0x195c43f80790f7a 0x98446a854f0caa)) (q (w 0x19c45c42d9812e 0x1d441a987f28637 0x231446682d90cae 0x8621a9c0970a8e) (w 0x22e412a8219890a 0x233416c85b706a6 0x95604b8547118a 0x151446681570c35))) (q (q (w 0x25c2a388c50cae 0x7e60fc88cc82af 0x7e446884c10a2d 0xfc41f681571172) (w 0x29720abc2550152 0x130445c86810856 0xfc41f685170966 0x23320fcc341118a)) (q (w 0x234428b84b31312 0xee445e838903f2 0x2a40ab88a50b4e 0x231413088d504aa) (w 0x25c32b86550a8e 0x25e1f883ef07da 0x82a0a1c1430525 0x7e622f81578caa)))) (q (q (q (w 0x136c45e8d190895 0xfc41f78483096e 0x194c0a142558cfe 0x2a459c8517168e) (w 0xfc41f6874304aa 0x9862d48af684ab 0xfc41f681430a2d 0x119c5d74143968e)) (q (w 0x22f40f688c9142e 0x9d422f884d1062 0xfc41f7865904ee 0x23540a18097010e) (w 0xb444264143919a 0xb663a18b390d3e 0x14540a186d300d2 0x34e469a8c488287))) (q (q (w 0xa521a9c26d081e 0x11940e28659022e 0x1fcc45e881308be 0x22e412a84b705aa) (w 0xe341c48341068e 0x260c1a988c50b52 0x16541f883ef07da 0x25c0a180a90e86)) (q (w 0x257c01a80e6822f 0x42403388b9096e 0xa0c15888590fe6 0xb7c22f884d117a) (w 0x2ce469e86510d3e 0x45c43382fd1062 0xfc41f78743167e 0x23340a180a9012e))))))))) (q (q (q (q (q (q (q (q (w 0x1e6465786ee822f 0x1fca12ac6fb010e 0x1bec12283d10636 0x7ac341808c848b) (w 0xdec2da837f0cde 0x9543c28867048a 0x235404386fb1262 0x25c4668595022e)) (q (w 0x45e0a180a90702 0x91634081d50b21 0x235404b817d1199 0xf9212ac117114a) (w 0x17c40048601001e 0x18c46687c1174a 0x219c03387f3090e 0x25c2cc855104aa))) (q (q (w 0xb445c88d50dee 0x682004c117114a 0x25a20d0c59706f2 0x2334208826d1b1a) (w 0x45c45285510656 0x22e212ac705012e 0x11ec24088bd1602 0x1fcc156883104aa)) (q (w 0x45c45283f10566 0x1dec02d88fc84ab 0x18cc50187b50102 0xde423d81a10c82) (w 0x117c42688bd0506 0x194434f852f03da 0xbf459c88310d22 0xfbc004825510ce)))) (q (q (q (w 0x45c452855107e2 0xac43f94009812e 0x2405488671896 0xb6446a4255855a) (w 0x229404b88cd02fa 0xc3c40a417d822e 0x1e4214ac8cd0ac2 0x23342b086f50fae)) (q (w 0x5f404b8069052a 0xa5608b88a50012 0x9344c58ac31289 0xa5442682e11982) (w 0x219c62587f300c6 0x154412a883102fa 0x2a404b8117114a 0x2f4445c40098012))) (q (q (w 0x11ec24088bd02fb 0x45c45283f107de 0x5c007877a84ab 0x2b6423842958032) (w 0x22e403387f306b6 0x15443698625005a 0x9540258117114a 0x1a016c009012e)) (q (w 0xb446a842909b6 0x45c452855104aa 0x1a016c0970012 0x235421484db0902) (w 0x22942a8802d0dee 0x1e04b8009022e 0x22e2016c55112f1 0x25c004802d00ee))))) (q (q (q (q (w 0x1c0548c4b0fe6 0xb608b88a510ce 0x2a401684b316dd 0x1dea003c867000e) (w 0x135c0e789cb002e 0x16cc1ae8a0d09be 0xb633e804b0aa2 0x95633e86070c5d)) (q (w 0x12cc26a8b6f0151 0x29b415987f285b3 0xa542fa862d0376 0x12cc01688b905b2) (w 0x2412a80070cfa 0xb604b8117114a 0x1c1405484c30a2d 0x1a9c4e786d11172))) (q (q (w 0x15441f883ed0bea 0x213216cc67d0096 0xbf600382d10bda 0xa14065893d1061) (w 0xd7421681bb143a 0x1aa417e88b90b66 0x95401682d9052a 0x229404b8009000e)) (q (w 0x1c040344007822e 0x166c50340098dea 0x1a624080a8805b 0x2a216cc6ff0151) (w 0x136c05442fd8e02 0xd4e24180a88637 0x2a21adc7070151 0x1bec05443d18a42)))) (q (q (q (w 0xfce26e80a887cb 0x2a2207c4d90151 0x1494054440d881a 0x11be28280a88853) (w 0x2a2238c5010151 0x142405444818a06 0x12de28380a88907 0x2a225cc5230151)) (q (w 0x104c05444118822 0x105e20b80a88827 0x2a2263c5370151 0x14d405444d98a62) (w 0x137629480a889b7 0x2a2274c5330151 0x11ec0544487890e 0x11f623e80a888f7))) (q (q (w 0x2a223ac4750151 0x66c05444f38a56 0x134e26980a88337 0x2a226ac4d50151) (w 0x65c05444ff89fe 0x6560ca80a8832f 0x2a20cec19d0151 0x150c05441998332)) (q (w 0x140e29c80a88a03 0x2a2282c53d0151 0x14ec05445078a7e 0x2a62a080a88a13) (w 0x1442287c5150a1d 0x145420d45118a2a 0x106628a84188837 0x1382290c5150e15)))))) (q (q (q (q (q (w 0x145427144e18a2a 0x122628a848889c7 0x2228ac5150e11 0x12144f640098e06) (w 0x14962dc8ad28a47 0x279a0fac6fd03e9 0x20c44f452988fe 0x14c61de8d668a57)) (q (w 0x82299c0411a01 0x66c2804021830a 0x11bc3744535890e 0x15640f481a08a6f) (w 0xfbc1f682608a73 0x14f608b88a48a77 0x55e1f881570771 0x7e229fc4110c99))) (q (q (w 0x55a0fcc3f107de 0x19ac37441578b4e 0x10442fd863708ba 0x2dda2a0c31b0a06) (w 0x140a2a1c68508de 0xf1a053c505014e 0x12c4e7454d86f2 0x1d0c46a458f88d6)) (q (w 0x55c003866d0b6b 0x7e62d481f882af 0x3d446a88c91061 0x23140fc84650e86) (w 0x1fcc452837b02ae 0x11d41a98069117a 0x233400383f107de 0x7e620b878482af)))) (q (q (q (w 0x17d6206840f0a05 0x16d230bc42b0e55 0x9ac2cd87970dde 0x140c05484d3052a) (w 0x17d429e83cb0822 0x186e00388cd02ae 0x186c2d185470415 0x1c3a1420b918a)) (q (w 0x27ec26982948c37 0x10441ae85b70a06 0x1a0446681570bea 0x112a0abc53d0416) (w 0x2ab2105c49f094e 0x82c14a840f12ea 0x1a41ae85b713f6 0x23340ab853d0d02))) (q (q (w 0x1ce409e839a8417 0x104403484ff06f2 0x120c4cc88d48c67 0x204c00388d1102a) (w 0x18842da464184c6 0x229446684110c82 0x23140ab8117012e 0x233208bc0070416)) (q (w 0x55e30d88d507ca 0xfb44914117822e 0x1c468811707e2 0x4f42cd884e822f) (w 0x19ac217842d067a 0x50c0ab420b86be 0xfc408b817c82af 0x16c14a417d87de))))) (q (q (q (q (w 0x11a42188433067a 0x186c46a862b08de 0x16c40f4814308f6 0x5f45ff859706f2) (w 0xe9c03e807b00f2 0x14f423583af075a 0x1ee24186ee80f3 0x231408b853b1171)) (q (w 0x1a4435e407d80f2 0x1f2c40a85db0d06 0x55c00388d10c42 0x1c03e88a50b6a) (w 0x1c0a18410800f 0x1c13088a4800f 0x45c45c83ef07da 0x1e4668079118a))) (q (q (w 0x1e6209819d0151 0x202a003c097000d 0x19ea03ec7e500ce 0xfea04bc4ad095e) (w 0x1a9c5ad4117894e 0x38c00d41438d52 0x3124338867d08a6 0x15fa0abc6a70d52)) (q (w 0x19bc33e81ff0d92 0x5f635386a91892 0x5c229815701cd 0x181c2fd86c7196a) (w 0x5f4610857d141a 0x3124338866f0cfa 0x3ca073c6a70d52 0x2c5c00b8019001e)))) (q (q (q (w 0x55e06f885081e7 0x8140dc80c90775 0xaf415d81dd0262 0x274c1798ca701d6) (w 0x5f406f883482fb 0x19bc0ab8c3d0562 0x32c34886710ce6 0xd9c07389b50d56)) (q (w 0x19bc33e86070afe 0x5f413b815682fb 0x21420abc0e70d56 0xa4c32c8277087e) (w 0xd0407386ab02ae 0x19bc33e86070afe 0xce458c857e82af 0x55c00b8019001e))) (q (q (w 0x1a9c337867d0aba 0x16e455d41578d52 0x5c00c80370aee 0x1aa4353866f0cfa) (w 0x1f7a0bec14302ae 0x37c14b41b983da 0x1aac470885b04ee 0x7a60ab81bb01ce)) (q (w 0x16e41368a5f1841 0x1b140f481430cde 0x1034280414382fa 0x251458d885082fb) (w 0x55c0dd80e70d56 0x1c50c41e9936a 0x816003888283ff 0x1c720e5c0070395))))))) (q (q (q (q (q (q (w 0x1c3b54261800e 0xa5e003872e852b 0x1cc203fc00700fd 0x1c39a42bb800e) (w 0x536003814c86cf 0x1de21d3c0070edd 0x1c38d43ad800e 0xede00383b6875f)) (q (w 0x2ca21ddc00712c1 0x1c07743ed800e 0xbfe00382fe81df 0x302a1f7c0071735) (w 0x1c5f443f1800e 0x104e0038bf287f7 0x2c2221fc0070ead 0x1c62d44a7800e))) (q (q (w 0x12be0038c80895b 0x2f2a29dc00719dd 0x1c5be453d800e 0x161600385848b63) (w 0x331a2dac0071249 0x1c278461b800e 0x51e003814689e3 0x29c2310c00716c9)) (q (w 0x1c3b8462b800e 0x1b160038b2e8c83 0x35aa363c007126d 0x1c10b46c9800e) (w 0x1bde0038b26842f 0x36ca118c0070461 0x1c38746fb800e 0x126600384988dff)))) (q (q (q (w 0x820d6c0070359 0x1c2934021800e 0x1c0600389b68a4f 0x34a382c00712a5) (w 0x1c05b40d3800e 0x1c1e003875e816f 0xcb2296c0070a59 0x1c125432d800e)) (q (w 0x3fe00380fe8497 0x55a003c0071b4d 0x7a435588451496 0x28cc61041438286) (w 0x165c215854c82af 0x15362cc895883d3 0xde41e383cb0c65 0x31ba1e3c42b0b2e))) (q (q (w 0x27ec319c40f09a6 0x224a384c35d04b2 0x25fa385c42d09a6 0x3ca387c681192a) (w 0xeda38dc4d507e6 0x187238ec3db0b82 0x14bc0dc47298f1e 0x196c05a82928373)) (q (w 0x1cae5ae856304f6 0x1b9c396c8150c95 0x18410146e78906 0x1a1423786ec80c3) (w 0x14fe2de853e8e5f 0x33041908099042d 0x218a10bc27d05c2 0x1922302c6050be6))))) (q (q (q (q (w 0x21420c4731882e 0x105c0544735808e 0x1d4620883a28e87 0x19123abc5e513d1) (w 0x1804695475f8b7a 0x1dae0a18b608ec3 0x1dbe3e288850e01 0x1dc60cb819d0119)) (q (w 0x12823bcc2690c91 0x1f523bdc59706f2 0x98c4f74799810e 0xc4c24186ec8f6b) (w 0x5fe172817e8f7b 0x15b23e0c0f708c5 0x11ba3e5c1c70696 0x2a23e6c4e7125a))) (q (q (w 0x218a25bc197096e 0x1ea3e7c4d507e6 0x153203dc7170652 0xbb449f432988e2) (w 0x190a3efc8350faf 0x35f23f9c57707ba 0x1fee4ad8c3d05c2 0x1f14442832d1af9)) (q (w 0x21443fd895b187a 0x204e170832c8ff7 0x188c5bb84830ef1 0x20c62d38bb69037) (w 0x20e637584170621 0xe82424c8150c91 0x1b421d0c3a307ba 0x23941eec67f0636)))) (q (q (q (w 0x215606f8440909b 0xf6414880d30495 0x160436189d10d2a 0x16066a68b870d7e) (w 0xa601580290531 0x1a3a015c1bf0d8d 0xe9a433c59503da 0x10ec38f84bd099a)) (q (w 0x19542a5802701a2 0x15a45f185710a92 0xaa21dc5a9068e 0xe92015c5e70bbe) (w 0x309a25ec5bd0822 0x27740ae823513be 0x344c5588a670b12 0x13361b98547068e))) (q (q (w 0x69a2a4c6151061 0x20c20d3c6bf0d2a 0x1a5435e85c30b82 0x15c62dd89928a97) (w 0x35442182b11009 0x170e148829904ea 0x23946d6852d1205 0x209445087e1156a)) (q (w 0x1c1435e486f94ae 0xa4c6d686531206 0x201403380d511ca 0x209445087e110de) (w 0x21fe0e285c290df 0x21be487821510dd 0xa4c2b480cf094d 0x194c32786950d2e)))))) (q (q (q (q (q (w 0x2432441c5a90d7a 0x70444188b710de 0x170e48787e10b86 0x17743d58c2d0495) (w 0x21be21f824b8bc6 0x1f8443f88250b86 0x2422e1c90f1142 0x1d7406783d7094e)) (q (w 0x1a5c14985690d86 0x1af4329864f0d2a 0x210c6d488048123 0x21e2253c2ad0566) (w 0x1adc253c4a70b86 0x148600485208b87 0xdaa43fc5b907a9 0x17942c94883881a))) (q (q (w 0x2f3c003488d838a 0x287c2ee82911852 0xebe1d78b0e800f 0x342a44bc2ed0659) (w 0x1d94394489f89de 0x194434d845f06ee 0xdde27789bb0dbe 0x304c1c783d70ed1)) (q (w 0xdc41bf85a106ee 0x100428b81dd0c2a 0x8d4328845f0b0e 0x246407c89d70546) (w 0x115c67c86df0d36 0x13bc4dd869d0552 0x14c00081e486ef 0x1c8c3a683d7071e)))) (q (q (q (w 0xa5c03f895d0a7a 0x10042d0851706ee 0x8d41b8858706fe 0x1854151845f03ba) (w 0x3e4328869d0d36 0x24644dd86df13ae 0x13bc22b82a919f2 0x1c0c3b540019782)) (q (w 0xa5e168885680a7 0xaa6168873310e1 0xb4443a8cff0f65 0xa2633b82890516) (w 0x21d45b08393118d 0xb44355852110d6 0x115c00982a90512 0x2f543f440138da6))) (q (q (w 0xbcc17682750026 0x4e678829b0002 0xa2632c829d08c1 0xa9c32885871715) (w 0x3d4144846108ca 0x4e00084ef0026 0x15ac2ab859511fd 0x6942d0861d0b82)) (q (w 0x1e4c3a6865503ca 0xbec67b816d00fe 0x2e2c30a837f05f2 0x77400984610ca2) (w 0xdc40008289054e 0x5b627780f508ca 0x1a2a0f2c1d70755 0x21d443889c70cfa))))) (q (q (q (q (w 0x1fac16887e8853b 0xbb4179816d0566 0x6ec14e416d8002 0xb4c405829103f6) (w 0x4c144816d108a 0x13bc00082ed05e6 0x3c625980f08027 0x30ec0098bbf1005)) (q (w 0x30ec67888e282db 0x62445a42898026 0x254448082611212 0x3740dd81fb037a) (w 0xa4c1488823019e 0x13bc43b885d059e 0xbe417d82f305da 0x2db40098d310002))) (q (q (w 0xa240b6829b04ea 0x16ec5c940019876 0x1a4208850082db 0xa2628985068313) (w 0x141c28284110915 0xa9e4a8853a853b 0xaa62d082190111 0x1eba17cc0e31aad)) (q (w 0xaa609782f90552 0x1dec1bc8abd1575 0x243217cc081172e 0x19c00789270b56) (w 0xcf43cf88e100b6 0x19d4218842b0866 0x774541405b8a72 0x36020d0c1a105f7)))) (q (q (q (w 0x200403183e70742 0x20417c88e100ce 0x684330866f0cee 0xc6402d85af01d6) (w 0x32e429c83790b2e 0x238202dc5a10112 0x11fc23b880100ce 0x16d202dccb900b6)) (q (w 0x2efc40041a18456 0x32e4372848500d2 0x114217cc05b11da 0x19e424d835f1a66) (w 0x5bc16643778cca 0xaa41068b0b0222 0x106c26984db1576 0xe41d2887d00d6))) (q (q (w 0x2c291835f072e 0xba413040398b42 0x23c541898b01f2 0x80c0ee81eb011a) (w 0xe400d8101024a 0x33c0dd8b5d06ee 0x250c14888e10196 0x36a44008063156a)) (q (w 0x22643ec829b0f5e 0x168447f882104ea 0x16c4768cb90112 0x1674097401b85f2) (w 0x80a01cc24d1456 0x9d40318039148a 0x256c06582e10b42 0x200201cc9450376)))))))) (q (q (q (q (q (q (q (w 0x216c17080391956 0x16c47682f90036 0x204c6c8401b9972 0x24201cc7d91132) (w 0x16e0e081c90496 0x6c01c890b0522 0x9d444c87d911fe 0xd346af833c8037)) (q (w 0x25441a981a3089e 0x1b0c10284b30992 0x1f342b340398d02 0x162c476871d0d0a) (w 0x22640d581a51932 0x91402287ab0b4e 0x22cc2ae88210bb6 0x200401c81bb1212))) (q (q (w 0x6c2ae870d1b52 0x242a035c7d91132 0x1ae410806b05a6 0x1ac0d28cbb1219) (w 0x22643ec80cf0e1a 0x9c065801b0aba 0x6c409885a8037 0x29cc14988990fb2)) (q (w 0x98200dc6e504ea 0x204a035c251049e 0x308a044c8990fb2 0x1bb418887910492) (w 0x44632e81018dd2 0x4964ad8c9d1b21 0x361a0d1c21505ad 0x6ae55a883f0616)))) (q (q (q (w 0x1bb43438ab5107d 0x26720d5c90d0356 0x4920f5c8ff16b2 0x6ac23881eb01be) (w 0x2c6a092c90d15b2 0x1ac25741ab886e 0x25140bf81bd12a2 0x6ac03b812483d7)) (q (w 0x28b40a18926824b 0x1db2102c067086e 0x81409281ab00ee 0x494577890a824b) (w 0x6ae2608580824b 0xc6435b821505b9 0x10bc19e42058036 0x16e02d843e8497))) (q (q (w 0x232102c205135d 0x1b1a0cac199032a 0xb8660682a98386 0xf4c1c442f98532) (w 0x1d04099437787b2 0x5140f1815b0e92 0x7c012858b0232 0x29f449f87ab0e3a)) (q (w 0x1af410e8aa30e1a 0x22643838183064a 0x293c2e98da90fb2 0x195c32982990352) (w 0x224a012c0d50526 0x19d42a98881081e 0x1a4385857102da 0x6ec01285a71166))))) (q (q (q (q (w 0x35409288e10532 0x814400870711fe 0x1c32012c7d91132 0x1c1410e8119003e) (w 0x194c42c86bd01d6 0xb7c41f81a904e6 0x36a42e982990526 0x60c012893f064a)) (q (w 0x200444c87d901aa 0x2c142934025840a 0x1afc19289390d32 0x22643ec84c90316) (w 0x1cac2094025804a 0x131435e85dd000e 0x2002003c6bf0b52 0x20fc52781198562))) (q (q (w 0x242c4108d7b0036 0x35437f4133804a 0x26ba0adc8990fb2 0x2eb44d7416d94e6) (w 0x6f40e1895100d6 0x30b452188990fb2 0x6c4d7416d82da 0x6e0ad880102da)) (q (w 0x6c18d81c50add 0x242c099812511c2 0x14ca0adc5db004a 0x313464c82990386) (w 0x194c32b827904f6 0x1a3448688ed0526 0x226414d852f1392 0x2384012890b0cfe)))) (q (q (q (w 0x19ec6768133024a 0x12a406585730936 0x10b45d188b30896 0x56c47f8b590e16) (w 0x238400d831b0cfe 0x9448586ab024a 0x5b60a981fe82b7 0x24fc4a1824f04a2)) (q (w 0x200406a8701091a 0x238444c87d906a6 0x6a6099801b024a 0x22643ec87010231) (w 0x6a40ad83dd0eda 0x216c355812511c2 0x20fc00d80251216 0x56c1ee876d112e))) (q (q (w 0x1f6442d86ab0352 0x94485801b1132 0x224012c12511c2 0x22643ec84988113) (w 0x20fc08c80250266 0x127c28740258112 0x46626188548113 0x22a2092ccf111dd)) (q (w 0xb9c5a9415b9636 0x9e438641a98d3e 0x6a40a0895a840b 0x1240f641418786) (w 0xae432982be8353 0x18c24387508573 0xe5e1d68c06857f 0x141a1d0c34119cd)))))) (q (q (q (q (q (w 0xafa1d5c47109aa 0x2042ec42bf8b7a 0x5a60b484b087af 0x2f625480bd089d) (w 0xf6608484751291 0x1172200c4150a55 0x135c4ff441b8636 0x1aa4216845c8867)) (q (w 0x5cc044445d89ae 0x20604089708113 0x27f2230c67d13e5 0xf9439744af87ca) (w 0x130e2aa85708983 0x16d226dc5510a71 0x5fc28f82e3013a 0xbf4208850282ff))) (q (q (w 0x139c277831b00d2 0x9ec0148d0c8a27 0xa446148be704f2 0x30246338b148053) (w 0xb7441280090bf6 0xa0c41286870726 0xac403e881705ae 0x1c043f242d79042)) (q (w 0xb5c3d0880d1016 0xe4c62442d78562 0x16e4335842d1706 0xe4e11a81e285bb) (w 0x1c442c4858d0e92 0x16241c9858c8a43 0x149e46b83dc8727 0x8be11b822f063d)))) (q (q (q (w 0x24fa295c6b1095d 0x3ba29cc48d045a 0x9e40e48425012a 0x46c0908153064a) (w 0x30b449f82930532 0x14e440680d50306 0x202c3f282d7103a 0x7b2077c2b10536)) (q (w 0x2c5216bc1dd160e 0x27ec3be842d0a62 0xd7424288930a46 0xdda212c6810b6e) (w 0x137c368452386e6 0x14e633f88d7162a 0x7de37e86ad03ed 0x141a29dc66f0eb5))) (q (q (w 0x7d637e81f50ee2 0x35406780390fc9 0x194c14980cb01ba 0x14f640687a10d7a) (w 0x192a2b8c35b0a7d 0x50c23045738b2a 0x3be15680ee88c3 0xa52140c2810d95)) (q (w 0x25122c3c6950d2e 0x26fc3f2459d8412 0x187630788188b83 0x21c2fa8cdd1629) (w 0x1a1423783e516ee 0x1a6e2698b148cf7 0x1a760778d33100d 0x19fc365cd3314c9))))) (q (q (q (q (w 0x16a36fc0ef100e 0x1bca372c80d0f42 0x1b944114705810e 0x1b7e40e85a90dbe) (w 0x1b2a383c0090ed5 0x3bc40386df0d02 0x152c1bb83b68d97 0x169c1b9853d0f56)) (q (w 0x15743658819101a 0xd8c4398b148a7b 0x113c22689870cd6 0x19b44128c3b06a6) (w 0x1a74340853d0076 0x208c365838106f6 0x1a7627383b88a7b 0x278c61585630461))) (q (q (w 0x8c60e085a90d26 0xdcc0678cad19d5 0x26e422683410abe 0xdec089880d06a6) (w 0x250c01380cb0702 0xa4411888250382 0x14f440e82750b52 0x201c36588191046)) (q (w 0x72a118c7a101de 0x1a5c0138619019e 0x70411880071856 0x207413a89430522) (w 0x20343d088230a7a 0xd62003c0ef100e 0x176c46b8a1d0682 0x149a118c67f1342)))) (q (q (q (w 0x4c1a98ad708ba 0x250c0658231104a 0x1c1c004881d0b52 0xdec40c80ef100e) (w 0x208400383810d96 0x4e33289ac800f 0x1f940778da9100d 0x2bbc40b4231800e)) (q (w 0xade15b87fe86b3 0x208a293c067124d 0x27c452e453d86b2 0x20444b985a30a8e) (w 0x235c3678231085a 0x208435585db1696 0xadc404867f04ea 0x1f92365c0ef100e))) (q (q (w 0x201c4a180d51336 0x19fc355831901de 0x16d236fc2b71012 0x8b4175872998be) (w 0x1b7c4088a43065a 0xf7463384b30a72 0x1e8436986cb079e 0x1aac0778807101a)) (q (w 0x208415b88090cfe 0x1aac49c83dc8a73 0x209417682b71012 0x1b2e07788070a72) (w 0x1f944a184851ab1 0x135c1188811127e 0x209417686cb11ae 0x14e607788070a72))))))) (q (q (q (w 0x205c29c80091041 0x3bc55a88068a73 0xbac15245398a72 0x171e2e485c68d97) (w 0x20442e4c0690e15 0x2bbc40b84d30462 0x15ea36fc5391046 0x201c2db835d14f2)) (q (w 0xeda385c82101de 0x1b0c34a818b0216 0x204411884b30d7e 0x14e4411880d0e16) (w 0x42e36f84910aba 0x42c385c5db0c31 0x208c36f8aef102e 0x10942e0410b8a72))) (q (w 0x14e44118aef102e 0xeda212c82101de 0x1eac54386c30d2a 0x16dc4fd8b15079a) (w 0xd7421284b31042 0x1a04085855d101a 0x14e44118aef102e 0x84b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(3,8117526753721100869676),(4,17249050865),(7,128657491853445),(8,9445818463007228428481),(9,990910679572963476),(10,10939990165),(11,128657491853459),(12,128657491853475),(13,16106922049),(14,9408974501257744490521),(16,247617327481424532671255748614),(17,12483076154),(18,1966145),(20,3837377677078271655942),(21,2211032737889233837254991509766148),(22,77380587593334282597826662),(27,108312969625746),(28,38053471911443181556496326735880568836),(29,132506789388390),(30,2147688455),(33,57181517660167),(34,13423403111),(35,1144045712696524903),(36,14362927207),(37,15369789542),(41,1139543212245614785),(42,436895895246807060),(44,8560248627436069265541),(45,4612154448318401183750),(46,7674638256168789745804),(47,905319193217540233),(48,8560194570494498078865),(50,900803498022609028),(51,5704785945),(52,119311307448416),(53,14610114067294798987270),(55,633902378359572659782424928328),(59,794709),(60,77379443782593027605930080),(61,77380661380312224085975136),(62,864785696656367660),(63,1823983139865886726),(64,74357940975869038209417318),(67,140203907735654),(68,1004424227301351521),(70,11678236816),(72,37782916828106971838201860),(73,12953460894),(75,9076897086833690034331),(81,8560230599291517042833),(82,8449626716386238865554),(83,9445732885817342435424),(84,9445732883617782431840),(91,11602063183101902525606392041279253093315919413254),(94,73752592536779443454279831),(95,633902378027351097178099327012),(98,117658147291287),(105,4612068860682953924614),(108,729663412841750553),(115,139105067114709),(118,589316889170314816692704206903),(119,12282331180),(120,130306959990909),(121,9335106463470297022591),(125,10256632915856673923090),(126,84023517550922875531362322),(127,4685909880174259937286),(128,633902378359595177780024975504),(129,9076770979995400216723),(133,1031444722734342188),(134,819742003801809042),(135,963857191877664914),(136,633902378359590674180397605008),(138,68726389776429),(139,9076897086833958805682),(140,6510256196),(146,1135024762163830869),(147,73753182891143744343056404),(150,8449631219985866236036),(153,16106659884),(154,7859155233203050152083),(157,986391133604241540),(158,1053962173867958469),(159,9076870068534930620518),(160,8523358267),(161,16980599013),(163,3726539565755516715014),(166,1841997538375368710),(167,549474892626935839),(168,125909316288644),(169,34636696854548),(170,69827175915551),(171,626468995062080380987152965652),(173,954873080688738369),(180,75566055071195379098968215),(182,2555739608036477271283402713202694),(190,77380144776890474221011040),(191,1967621532168809665323795308871686),(196,77380144776888824685133920),(199,631424986016823653483358371992),(202,95668317397088),(203,106113677910112),(204,88520954880096),(205,106113677860960),(206,106113677795424),(208,1807979099049630498822),(209,12886425645),(211,20771155055678128895442060686624292870),(212,117661100335271),(213,563003285440053254),(214,4612145421327467470854),(218,100067035111527),(219,75566940623001156505100451),(220,130857253134438),(229,170159296342070068353503555246717845684228),(241,1324087980348203042),(242,1099004218328031365),(243,8560081979953923776648),(244,999917329072070758),(245,240180317295729881412288954372),(246,12282290278),(247,100616522457190),(248,819750800901554279),(250,77077913330996215406927968),(251,1148550411902787767),(252,9408924960013986291808),(253,6778404909),(255,311979932621640291905047756806),(258,247607957014865770605359185924),(260,2576029445582633020405649082851334),(261,72846340880414341605138534),(267,562985691509088262),(268,8560320691627378286695),(272,75564874330933331513000077),(279,7449616431),(280,990909027553189932),(286,633902075796053851399440171111),(290,1062975420436422758),(293,117112149655684),(298,1139536613565079654),(300,1031445275377049801),(303,11878793260),(304,1783450743219552262),(308,132503030833310),(309,5192893615759615162255549444726960),(311,77380661380311127191576749),(319,14499438109751106387972),(320,30239120072723),(322,9224403478281526370406),(324,5192925798573748424815567262957664),(330,1783483732595408962),(331,1139536063003131962),(334,5192893612737263701714228334493792),(339,163427731927492529322532585476),(340,2150158270166174178965900937543686),(347,11543257147),(348,34088820228122),(349,1765436344710070278),(351,1085478024403689568),(352,9445818464106941358256),(353,12483739684),(357,15906611325),(363,824250548412547173),(364,141304358510688),(366,72846488526425625502113970),(368,2535524052635555917020898711977990),(378,1076489516108578987),(379,8389492813),(380,2535524052635555917019248505012230),(381,11207630870),(382,141304224686176),(383,311980235037580650697946431494),(384,20937876475001057692959566288476381200),(392,140200551833744),(395,7084410011900531949695),(397,139103053717600),(401,88515048620080),(404,77380661420846271743967328),(406,297273313695555590),(407,89070240825411),(412,108312768168068),(413,109412279795844),(414,116009349562500),(415,124805442584708),(422,9003002018649833939091),(423,9076798002144061595846),(424,8389492787),(425,119311307055200),(426,8389238829),(428,116559776292908),(429,141303418986592),(432,1031438677367636101),(434,68725987065888),(435,1805968741356404742),(437,954875284611965060),(438,1026932878649892996),(439,125358554259597),(442,179226167279687),(443,490949539156009030),(444,118210990497894),(445,14362935495),(446,9076870068534930358374),(447,1071984267951915110),(451,69825297080375),(456,9408979020804116889702),(457,88859885128367218314625058),(459,311992929976338370547667189790),(460,563003834994483255),(464,941360630995689542),(467,1837526928123854914),(469,77380661434344975260450912),(470,1769972933713297474),(471,262472306053458114634186244126),(475,32947139744651717296799788),(476,463922444504809545),(477,262470491963644309505084358662),(480,15089733908563195240454),(481,69823350923296),(482,6509764630),(483,8892299034559366611040),(485,132506789159014),(487,9408979022454189818076),(488,122610379333728),(490,604186074354943536047022768328),(491,9224444023324234039398),(492,74356870965626973914816608),(494,9445872513899808071776),(497,1648386740300103743),(498,141304358903904),(499,74357018553099709329178777),(501,8449599696438547783828),(502,14610393299268996825094),(503,32039744327097051387052036),(504,2535541380773754550894716847783942),(505,139103053652064),(506,130307496837164),(507,1099010815598895206),(508,1085496715363328102),(509,163421989087109483268233281540),(512,1085478021853487244),(514,4686036000755170156606),(515,1513262256791060496),(516,55531042127945),(517,69825565704251),(518,132505178579040),(519,121510330736736),(520,132505178546272),(521,14610384323408709820482),(523,132505178087520),(524,941364485729419361),(525,5192923331760982445056161855635552),(528,68725584338964),(529,5704810515),(530,8449514103848586190892),(532,141302211256416),(537,9335151500017132019908),(538,9224371956933029175443),(540,77380144830940816776732848),(541,3984951630217771237382),(543,563005483187994630),(550,990910679573102740),(554,12913288357932669026327),(556,4686036001306335256631),(558,77380587534778690275287240),(560,9335160512713541959782),(565,128108474212454),(567,140202699579488),(568,140202699612256),(570,119311441764448),(573,119311441666144),(574,119311441272928),(576,122610244640864),(577,140202699120736),(579,119310501748832),(580,977398781111894113),(582,4362469401),(583,42540468488705584409246073594341556414),(588,2435262984144053018630),(589,131953946157188),(590,73752334255334215747051668),(592,9076793500193768792262),(594,1071984267951890534),(595,139654889193573),(596,9003002018649834406021),(598,14610384323408374276162),(599,9408965510002616615008),(602,3006729),(603,77379222417164391754752096),(604,122610379268192),(606,8892303531561588949088),(608,9408965510004295057504),(609,1031441426146427043),(611,119311038685280),(614,311992325771710000214114377734),(617,121510733455456),(618,139103053766752),(620,121510599204960),(621,118210990202982),(622,122610110832736),(624,995415378645057633),(625,1135028616763637857),(628,141302076940384),(629,8892393620597372223599),(632,1967557159286139573194001637064710),(633,122610110439520),(635,140203907113062),(636,69825498456119),(637,14757962765303624187934),(638,12913288357382577635358),(639,122610245099616),(640,9445723876418527690848),(641,9445732885817342951520),(642,9445732885817342558304),(643,9445732885816805687392),(644,8191345279406278180960),(647,1004422578033639521),(648,1144036915529629793),(649,76473450380646053376155735),(650,1157564759123951713),(656,17282053276050488806794379043757146116),(657,4021858639060616716361),(658,132506520682669),(659,1026937271796539457),(660,9076766468696171503718),(661,9408924949568222445664),(662,563005483188150278),(663,16577388646),(664,604187585586018543077418508493),(665,19949268479188367631859716),(666,77379369959587935748825184),(667,77380661420849021799030880),(668,139099764170796),(669,1148555909863497830),(670,138552693588012),(671,9445818463005349118048),(672,42540468506039465743406384600403583072),(673,9445881516151193395296),(676,1076416942367760457),(677,563008784206323785),(678,9445881521099398430822),(680,15638012006),(683,15638241382),(684,15235047526),(685,1058448727910678691),(687,1148550411298848870),(688,1148557009375182950),(690,8389435437),(691,9076798001594171441305),(695,8117540287056951681060),(696,8892393603553935360096),(697,9445818464105330507878),(701,1062977070777794724),(704,563000536660983814),(705,1148550411499913318),(706,2150175605558333572413412574863366),(707,1783494180170465346),(711,1062975420436652134),(712,1099008066819752038),(713,59380406493220),(714,16175145062),(715,16577650790),(716,17114783846),(717,132507192090726),(718,314456719431473757373736329222),(719,16107708471),(722,486445391383535689),(725,140203773485158),(726,132507191599206),(727,7969961829224621981798),(728,20771155050723043823357217581513940998),(729,1031441426146426982),(730,1807988108997664309254),(736,819749700382498860),(737,139646433468517),(739,61030076661810),(740,1031444725486919776),(743,549493036850831410),(745,204819),(747,131403183644834),(758,696379),(762,77380144785897674012991584),(763,8744788135112649056320),(764,9261296970277437530260),(770,8892398116500686610516),(772,116561655931021),(775,77380660758732454326886425),(779,604183656060523896177241456840),(780,8389492833),(781,2535524052635556007099489067450374),(782,5192928272638740665725609300033561),(783,1648386740300103726),(784,14610114065644726198278),(786,1148545463496335462),(787,134706349072486),(789,255035597656455968619560566788),(790,9003074083389892231270),(791,9003074083390160969830),(792,292751569643012113),(793,9371999953267587006560),(800,29017208385589903601303558),(822,1148550411500175462),(829,5172611201320038829902006472933420),(833,9445881521099397914726),(836,1139543212245418086),(837,9003096605238198829158),(839,9076883580983482564710),(845,70730314867715268701585452),(846,1004359347591594057),(848,481919248948936746),(849,109963645722696),(861,68726725189652),(866,262470491963567748312358699024),(867,262470491963644302907209203716),(868,15053106174029839482925),(869,292764215704543254),(882,774687862364610604),(883,633902378027490734609299660896),(887,1153061708313116862),(888,1026904280944386072),(891,32039854998554296940249104),(892,1148557008100139191),(893,119688268314308807794114605),(895,3578965623610865254406),(896,571993440922050566),(898,77078245480487479047340134),(899,139104396026076),(900,42207938370871595054947435077063131232),(901,15905824865),(902,247607956756579826726766428164),(903,72846340952480183121256612),(904,14499438098204019703812),(905,68725651382317),(906,68725315903513),(907,132504104607902),(908,14794586003383372529668),(909,9335106465118758625376),(910,33551713334925124348428332),(911,15089733908562725355524),(912,9076798002144061595798),(915,3318025),(916,1967621534586735046491702955327494),(917,119990389093253819870257158),(918,9445818464106941382814),(919,9445881521097653338208),(920,77380144857966260683677792),(922,628945781908712744723743039585),(923,12819161143),(924,1085496717242605670),(925,9003069581441411424420),(927,3350807),(929,77380144785897670455730272),(930,69823350890528),(931,13221625997),(933,3252519),(935,3006759),(937,11216075287318893994000),(939,563006585048506404),(940,3350833),(941,1148550411298725990),(942,8389492821),(943,9445818464107209760944),(944,9335137999113988767828),(947,8389304340),(949,1153060609002873052),(950,141304223744096),(951,954832945628586009),(952,106114550341728),(953,55531042054169),(954,2760999),(955,4058752127208773902383),(956,77380144857966262831390878),(957,8154447287659701805158),(958,69219378967641615043338372),(960,122607426191521),(961,9445818459157528182957),(962,140200686117008),(964,69827377856604),(968,140200551866512),(971,12819243169),(972,9445881516151260160102),(973,963859390498111574),(975,8781695138458540515430),(977,77078245480487477638078566),(979,9076829499850306502758),(981,1024091),(985,864780198695960640),(986,9445818463005819084973),(987,14647169694373309988870),(989,954852191243370580),(990,77380661420849018107584608),(991,8191327264458147430550),(992,391858252256043027),(993,1139532766214004890),(995,819744202422255670),(997,3837377684774920232965),(999,9335106465120100548692),(1001,9003074085041038983270),(1002,9445818464107209531494),(1003,69823350890521),(1005,9408902456309097799782),(1007,7822239212209657356313),(1009,5192923331761572853465307472789606),(1015,729666712316706840),(1017,5192901046120561239042211402498253),(1018,70125667436400930001584260),(1021,116560715481153),(1031,120409074065540),(1033,297273313494228998),(1034,16174686366),(1037,5192928282312693472392635766644832),(1039,8560081978854344818790),(1046,1058471818124632210),(1048,495452590436966473),(1049,108314177724548),(1052,5192928283521803781967649508352096),(1054,125907370434662),(1060,9445818464107209818270),(1062,633902076238838760655649767508),(1063,1108016365787439206),(1068,855784546460942438),(1073,1053962173800874068),(1075,1108018015256371302),(1076,619044377583661507287331586230),(1079,4612176966316538036230),(1081,9076883580983482826854),(1087,604187585659792006923167563976),(1089,72845602992630947130671200),(1091,8707894651364685938852),(1093,1787965339372404740),(1094,68726255329325),(1095,7933059316282608001171),(1097,8449599696438547857609),(1098,1071982619825324134),(1099,571993440922296326),(1101,75566940582470409327886514),(1103,572010484828872721),(1105,8191345281055680061594),(1107,35737819275309),(1112,633901773896676368766224408678),(1117,68725986828313),(1121,8707894648615906992292),(1123,9335106465120168443968),(1124,1148550409419677798),(1127,8560320691627378376857),(1129,81915763957782),(1131,139104127500332),(1135,77380661402831871087665254),(1141,1085491768299282534),(1146,1085478024404041873),(1148,7933059333877948137574),(1154,633902378359595188225049870480),(1160,75566866754954021261688934),(1162,128108474204232),(1163,1085498365368909926),(1165,436896996973273119),(1166,391858252256043033),(1167,76473782561672965071151297),(1168,864796144299327633),(1171,1026937271796375576),(1172,73753182891143743470338120),(1173,5192928283521803781967651320692928),(1175,140200551833772),(1177,15905824890),(1178,633902378359595188228338483302),(1180,6510092350),(1181,12818587713),(1183,4362584089),(1184,140754468954238),(1185,450580),(1186,483364),(1187,53332622876737),(1188,9076770979996407218326),(1189,69823350890544),(1190,53330676531225),(1191,696370),(1192,14647012050793696116740),(1194,75566940623001157109244051),(1195,9371783728250885775415),(1197,483348),(1201,3020103685),(1202,14966546578),(1203,9445818464106941382849),(1206,8389361689),(1211,56631627382820),(1213,53332018757652),(1214,8449514106052710547592),(1216,1787965338969907206),(1217,1139543212648046694),(1218,55531176370249),(1219,9003002020299303198868),(1220,1148557009375502556),(1221,4161200166),(1222,77078356138431172374741088),(1223,9408979025752523022519),(1226,1139539913710674121),(1227,68726255214637),(1228,69827377799213),(1231,8389402649),(1232,9445881522748867313884),(1233,8597119583838905966732),(1234,4686036000755170156603),(1236,9445872508951737270445),(1237,633901773896676296738548031508),(1240,9335137998565373460582),(1241,1139541012483932224),(1244,1022438076189417620),(1246,1085497817693896837),(1247,12214345753),(1248,9335137994715606622310),(1249,2415992837),(1250,1139541013222129728),(1254,9335151512112631939174),(1256,8389361715),(1260,571991241496346666),(1261,696325),(1262,468414498119122961),(1264,10846928735012479344649),(1265,8523849836),(1268,59380540940324),(1269,1053962173263970376),(1274,499958389288804420),(1275,77077470564091997629104212),(1276,9003074086690306465988),(1277,9003096604688644874436),(1278,9445881521099398168678),(1284,9408979020804519690448),(1285,77078245480487477100920976),(1286,1044961022799683717),(1288,9003002020299101339717),(1289,73752924596188818204934349),(1291,1148548761762881719),(1294,1139531116543770772),(1296,3691397127),(1299,752158319288533062),(1300,9445818463007429755073),(1306,454914145604149268),(1308,486445941273698372),(1309,50583374045252),(1311,141304224292990),(1312,50583374045204),(1313,6510092336),(1315,35738087776294),(1318,409625),(1319,483353),(1320,391843406298685460),(1322,6778478637),(1324,60480052568134),(1328,954865383973331028),(1329,16980598910),(1331,463926292795432998),(1332,391847256133091353),(1333,6174711828),(1337,450596),(1339,563003285574426644),(1340,1351735),(1341,68726725247027),(1342,468430992672432175),(1345,3691298838),(1346,77380144853462115059105968),(1347,8389607521),(1348,8389402683),(1349,753749),(1351,9445872512250876231885),(1353,105014568083506),(1354,14351864145614343290884),(1355,69827377741886),(1356,53332421566534),(1359,954846692409614360),(1360,609131789255712062669834403895),(1361,8389361684),(1362,633898146676459607517467213856),(1364,8523849820),(1365,77380144848956865426071728),(1366,9003096601389707141321),(1367,8389361700),(1368,47834460635158),(1369,15905841277),(1370,696375),(1371,105565330776128),(1372,6174728277),(1374,8560284664479895593158),(1375,122605680648274),(1376,116559306727570),(1378,14832099453),(1379,9076798002144061104275),(1380,8560262142083443769353),(1384,3210102802482041643047),(1387,1130524467246309524),(1388,1810517),(1391,8892375604548789969060),(1392,9445881518900375281854),(1393,77380661380311125580972207),(1394,9445881518899032973502),(1395,14831755284),(1396,66195256380948201331654803),(1399,1024085),(1402,9076653868811560558742),(1404,9408965512754617630815),(1405,1076417492459208742),(1416,1053962173263855674),(1417,1139548708125474840),(1418,1053962173263740972),(1419,1053962173263904832),(1420,1139541013557887076),(1421,116556756066369),(1422,463926291855884326),(1424,1044931881579372553),(1425,1053962173263822902),(1426,963857191877664917),(1429,1677885447),(1432,9224362949183414198299),(1434,572024229194113083),(1435,8187830322),(1438,141304223744064),(1441,68726255485005),(1442,141304224292960),(1445,139104126533676),(1446,999917878961954963),(1447,141304359002208),(1448,102266796236867),(1451,53330676416537),(1452,139104127500388),(1454,14647169694374115295238),(1456,9445872513900143747292),(1457,1135035763589218428),(1459,328780366661976081),(1464,549484237871685667),(1465,1157550457016320096),(1467,9445881518900375281886),(1468,77380144857964063338397841),(1469,8389304379),(1471,131400163344478),(1472,8523849813),(1476,3984965149814021595204),(1478,5192928283521803164900276073914438),(1479,1022435876964696212),(1486,9261238419632245866620),(1491,4990007617582793082266799927664660),(1494,53330676473887),(1495,1148520721598955670),(1498,1144036915530088609),(1500,436900847076114497),(1502,68725181620269),(1503,53332152868889),(1505,9002970490153102155909),(1507,4058752127208035762198),(1508,617050328923709510),(1512,51682885673030),(1513,819742003801809045),(1515,68726725304412),(1516,9076770979996407218271),(1517,69825498456095),(1518,6778445869),(1519,1067479020399337619),(1520,1351829),(1522,4612172464368527310916),(1523,59380608049188),(1526,73752444949314399923814450),(1527,554002134774620228),(1528,1787965338365771780),(1530,59380608049197),(1531,8389402715),(1532,1031449121452834983),(1533,8560320691627646886052),(1536,391851654649405465),(1537,3800421132487614578713),(1542,8389484589),(1544,9445818464105330712752),(1549,68726456885293),(1552,9335115478367811158212),(1553,7084410014100092207265),(1555,38085258972452033805811718),(1556,57181383196708),(1557,8389484645),(1558,19),(1559,128108474138688),(1560,14647012056841010069508),(1565,8523849825),(1566,14228324373),(1567,83023127379993),(1568,40134322102277),(1569,119988322769652000655196164),(1572,1053968221517553861),(1574,572024229798092847),(1575,68725986951200),(1582,15302344762),(1583,436899746289295377),(1584,4949472510447701054496573549084804),(1586,9445872513899808121045),(1587,9445872506202085826686),(1590,563006585048735789),(1591,1144042962843959422),(1592,468429893161000965),(1593,1053962173935091798),(1596,8449581680390569533588),(1597,463926292661215268),(1598,1144036915731415198),(1601,1112518866104737967),(1602,71335183677956398759051412),(1603,8744815141316914987162),(1605,1085497816955330684),(1607,1085497817693896828),(1608,68726255525965),(1610,9003096604688644874404),(1611,563017030409355309),(1612,463924643527991334),(1614,6778363924),(1615,55528693014548),(1616,55529296994324),(1618,9372085528807870210174),(1620,294937),(1624,121510263521344),(1625,1026937273474383893),(1629,69823350890534),(1630,59380540940333),(1633,563005484933226569),(1634,5192928283521803768455752859795631),(1639,619044377030187124733630783666),(1641,77380144857966264442298513),(1643,1053967671761666148),(1644,1053962173263577112),(1645,9408839397670125191322),(1646,1153061708313092311),(1647,38387232159450402956763158),(1648,77380144848956864553558161),(1651,941309501624598596),(1652,9335106465120168116248),(1653,79792941346134117385961476),(1657,125355869315179),(1658,117661972045910),(1659,6308945927),(1660,117656267792451),(1661,138552693219425),(1662,3837386685926861209608),(1665,3837386691973973581859),(1667,73753109063630655013429452),(1668,114905475416096),(1669,53332622581777),(1671,72846230213461798211363014),(1672,53332153114644),(1673,463922444504834121),(1675,1085486270942593169),(1677,837739356458065985),(1678,60480119693379),(1680,7859177755599434850368),(1681,3837283095438648811537),(1682,57181383196717),(1683,837769594772398143),(1686,8191327264457341788313),(1687,9335106469518751998149),(1688,138546988474418),(1689,1220663),(1691,1031424381300129846),(1693,1112518865903722669),(1695,436899744678412305),(1697,463926291520135173),(1698,12483739699),(1699,59380406493229),(1700,163859),(1701,59380608049219),(1702,696339),(1703,534852968530387177594783252633),(1705,138548733771830),(1706,125357748199527),(1709,75869098223371226418159803),(1714,51133398310982),(1718,1053968221181878363),(1720,896319142197739652),(1721,391847256401567769),(1724,116560514154520),(1727,125354594041910),(1728,75566940623005555088785586),(1729,9297978736455878959163),(1730,12483076181),(1732,1135032458946576469),(1733,3800484189480675581997),(1737,1135007169977688089),(1739,138550679928852),(1741,35738289037351),(1742,3691356195),(1744,76473782494107421224206360),(1746,5192893615759615162255549243400368),(1748,450585),(1750,1085493418573504685),(1751,4949492321115697420277812380860564),(1752,12818325529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475663 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138a291c5a70a45 0x171434b83b7079a 0x157440686c30d7e 0x12cc29c88230216) (w 0xf3400385c0879b 0x205c07784251022 0xf3629c882315de 0x103c58a85ef1041)) (q (w 0x2c544fc810b079a 0x1a041e6810b081e 0x19d4052442586ba 0x1a042128893069a) (w 0x19b22e0c3cd06a6 0x150c40c837b0a46 0x1b0c41083b707ca 0x2c5434a8697104a))) (q (q (w 0x12cc20786bf1552 0x20342e08811000e 0x42c2ae85391046 0xf942a14007879a) (w 0x208c00383588217 0x32c52840078a72 0x60c12c844d1032 0x1f940778807084a)) (q (w 0x205c1ae83cd00d2 0x1f618c800700fa 0x10962158475089d 0xf94397861d13f9) (w 0xb7c17688250d62 0x1f4408893f1042 0x201c1e680070fca 0x1e15b880901de)))) (q (q (q (w 0x1c40e85a90dc9 0x69a03ec5391046 0x24e419285e305d2 0x1f920d3c18b0c32) (w 0x27f44df8049057e 0xb7c176882507ca 0xf3607788071042 0x5e42da822b1315)) (q (w 0xf3418f83210132 0x1c40e880d034e 0x208c3d080ef100e 0x206403e88110a72) (w 0x139c54b8824834f 0x5d40c4850907ca 0x104403484b30642 0x14e441188210992))) (q (q (w 0x27f42d1805a8457 0xb7c176882507ca 0x20840d384c90456 0x207429c8823101a) (w 0x1e840778807000e 0x112a03ec07d1022 0x8c4408813d00d2 0x209458a8001081e)) (q (w 0x19c435986b10d6a 0x3bc403807d0cbe 0xd6440c82b71012 0x14f203ec5391046) (w 0x1a6c28141a78a72 0xf94237810b0bea 0x1bda115c4770822 0x1b0c19283d3013a))))) (q (q (q (q (w 0x8ac264818b0a3e 0x1f440688210702 0x1c67987ab034e 0x290a115c5391046) (w 0xba426084c90e52 0xd3a118c2df05d6 0x11d433d846f008a 0x8ac40882311272)) (q (w 0xadc40486b10d0a 0x69c03e87a11042 0x3bc40385391046 0x2640bc83ba80fb) (w 0x10141908c4d09a2 0xbb4349894b1552 0x1eac679807d104a 0x3bc403880d0f42))) (q (q (w 0x1e00385391046 0x10ac03ec5971541 0x158c2e78294834f 0x178c1488aa90e56) (w 0x8ae34989e30bba 0x202a118c3c911ad 0x3543f280070566 0x97c3af40079286)) (q (w 0x1a541e983b6856f 0xd6654386190a3e 0x1a7c15e8b31070d 0x201a15ec27d05e6) (w 0x21d2003c0ef000e 0x30bc2bc40ef8012 0x19fc36888c70aa6 0x334c20c43878286)))) (q (q (q (w 0x1b3453c8386879b 0x3bc3684387938a 0x27140a18681070e 0xe1e208888281df) (w 0x30c432981c30521 0x1912291c6fb0d7a 0x21c2ca89350126 0x24aa049c6830b32)) (q (w 0x166404386450e2e 0x1a1441b45398d06 0x1c9c3a6453d8d0e 0x78a2a1c39319d6) (w 0x87419242338466 0x151c2d485690ada 0x8de11b87768ac7 0xee22b1c18b0ac5))) (q (q (w 0x1fc2e0c46302ba 0xe4c299874d084e 0xdcc2c482350086 0x9fc21385c680ff) (w 0x246c2c282bb0e22 0x8d454c804300fe 0xe4a03fc3730b12 0x57c175851d0706)) (q (w 0x1716249851c8b0b 0x187a2e7cc5f0806 0x2c7230ec78f07da 0x12541c1865b035e) (w 0x161428c851d092e 0x125e2d4854709da 0x196c58e81af0725 0x146428e84950706)))))) (q (q (q (q (q (w 0x309c36b86d505da 0x10c30e874b092e 0x16a42e783b50a8e 0x125e2b18321076b) (w 0x6be0d7827f03c5 0x162213fc5c50a3d 0x1b5c27e44ed8706 0x162c1c184970a3a)) (q (w 0x62c2b18b1d14ce 0x944127814d0f0e 0x151c2d480431486 0x2d405d8144892f) (w 0x14741c185890b8e 0x254403f82ed09fa 0x27a40df821b03c6 0x1e1c1a283bb0bbe))) (q (q (w 0x62c24b81af029a 0x944130874b0576 0xcc41a58a43049e 0x151c2d480430ac6) (w 0x9fc1da84ec80ff 0xeb205dc5a90a8e 0x1d2405980b50b8e 0x86c0f18533028a)) (q (w 0x1e341f140b3837e 0x2cc4f485df075a 0x14741c18b1d0b12 0x2f6c5d6815f02b2) (w 0xcc42a380bb00fe 0x16a42b1834b068a 0x24e4521824f0316 0x2ce2d487ca80ff)))) (q (q (q (w 0x20ac05ac2b10fd9 0x1fdc23a87f88177 0x5660e28bf0828b 0x11bc40281af87da) (w 0x1fe40a2868d069e 0xa6c05d82b10fee 0x11bc1f2848e84ff 0xbb421588050d0a)) (q (w 0x1fdc3fc81451002 0x210a1a5c2df0fce 0x6be5ee80bb035e 0x11a447086710981) (w 0x11f4342846f069e 0xe0c5ee88368707 0x9fc1a582df035e 0xd0469241af808a))) (q (q (w 0xbd4324427f889a 0x2d8c4b28c87059a 0x32c13f840f0972 0x13fc07581090236) (w 0x1a34141834f1292 0x8542ae841b1082 0x252217ac42b08ea 0xd2e3338b9d187e)) (q (w 0x10a407588d304fd 0x2104346834f1292 0x11d41a582f505fa 0x109213fc045004a) (w 0xc6c33f8949187e 0x9fc413885d0d1a 0x56213fc04508ea 0x2664173827f110a))))) (q (q (q (q (w 0x1fc2d4838107da 0x56616f85470166 0x23944468a5504fd 0x16a41c08bdd02b2) (w 0xb7c128824d00fe 0x9fe23a834e82b3 0x741f286a50e5d 0x1a14237827f11c2)) (q (w 0xe04022821502b2 0x23ba0acc2df00fe 0x1ac43528853132e 0xd2e63688ee85eb) (w 0x31cc1a5860107b9 0x1bb437584710c46 0x2f7429e434b87ca 0xb7c03f82f50696))) (q (q (w 0xbd438088f085eb 0x56447688d91112 0xc941908251035e 0x16a41c080430166) (w 0xc920acc07f0a8e 0x13320acc1591b16 0x151c02184371636 0x1aa40798940835f)) (q (w 0x190217ac3dd0d4e 0x27d42f383ef0b82 0x10c2c485690712 0x1fc1b985470b52) (w 0x151c2c48235037e 0x277453383730b52 0x350c4bb83730b52 0xe3404d811e8697)))) (q (q (q (w 0xb5442e409b80a2 0x35464e434f859e 0xe365278c5c8707 0xdf21dac2d5000d) (w 0x8fe2eb8211047e 0x1a11dc23b0dd5 0x17cc40d43ef85a6 0x123e2648bb88853)) (q (w 0x247a167c2cf000d 0x20e4214449789be 0xc4437644298c46 0x99e133800689db) (w 0x13f61b98b8d1a25 0x1a28cc1430fc5 0x19541dc456395be 0x131438945859062))) (q (q (w 0x2fdc262c8a70b62 0x17060ca80a88b63 0x5542f484930c35 0x2a5c4a58aa90642) (w 0x556176869313c6 0x171620883e50a05 0x193c3288ad11931 0xbdc1d345cf86e6)) (q (w 0x30340a687ab0d92 0x230a0a6c31f04a2 0x21b217bc42d0bee 0x75400345d786e6) (w 0x1fe403388d883ab 0x179e03387fc8bbf 0x6400780170675 0x99419580aa8bef))))))) (q (q (q (q (q (q (w 0x7460e8800684cb 0x166c2cb837b06fd 0x104429a461d8d1e 0x1dac69785188a6b) (w 0xa32320c6890cfa 0x16643d140c18182 0x199e2dc8d3a8cb7 0x109420681230a11)) (q (w 0x137c1e746178c2e 0x10442e0467b8cfe 0xae068802a8b83 0x19fc034831b18c1) (w 0x17fe2ff800681a3 0x1a0e1268d090c99 0x2438383250966 0x1a3e0c585fb0b72))) (q (q (w 0xb4c0038251028d 0xc8417782e70fd2 0x1e743f6832517b6 0x1b3455242d38316) (w 0xb4c402469b8966 0xdec3d384c285a7 0x130e215842f0496 0x1fc235ac68d04fd)) (q (w 0x2f9c2b785a900d2 0x180c0038a9f038a 0x200417e83dd0bb6 0x2d822b7ca9f0636) (w 0x36843fe46cd85fa 0x15be54f831b0ade 0x1924283824d0645 0xc6c40082fd081a)))) (q (q (q (w 0x185436e84e71626 0x2a7c17386910db6 0xc8e2b786ab0fd2 0x2c4c19186011001) (w 0x1a444943238ade 0x32546b686c68adf 0x9e414c81bb0386 0x113c5f680cb04f6)) (q (w 0x1b2236ac6810896 0xbc405c80fb0e7e 0x2a5c1dc84651aca 0xdec41e80b706e6) (w 0x1fc436a8475028a 0x1fb416e85b90ade 0x12cc54f84370f3a 0x1ff460686930d7e))) (q (q (w 0x17a42ed88011332 0xa6c191880313c6 0x2de0a087e90506 0x229c19081790299) (w 0x2dc0aa87e68173 0xc8c401879d0fda 0x9142a587f0816f 0x5145ec40fb9b5a)) (q (w 0x3ec36c80450ff2 0x1c746d68667048a 0x10dc3f687fd076e 0xf6c2ed80070d26) (w 0x2a7c437880113c6 0x1a4c35f84bf13c6 0x1e741918803016e 0xbbc20240b78fda))))) (q (q (q (q (w 0x2da07dc693189a 0x3ca0a0c693150e 0x20020a6c5f10c02 0x1b4c16987fd0d1e) (w 0x5060a08803016e 0x15320aac3cb0f3d 0x3362122c3e508de 0x1a9404942d38c02)) (q (w 0xb742f882d285bb 0x3362169c08719ba 0xdec46442dd87e6 0x24a169c38105a6) (w 0xb4c40186991266 0xb4e34388df0fd2 0xec191c5fd0fe5 0xb4e29d82d2880b))) (q (q (w 0x19342dc8c9f0ff9 0x1fa4003827704da 0xf7c30082d105aa 0xf7e300867b187a) (w 0x1c1688ca10fd1 0xf7c4c482d50ffa 0xf7e300867b187a 0x26241b98a590ff9)) (q (w 0x33642858ae50ff2 0x7dc4c7861507be 0xb4c34383050df2 0xdcc52c41f78d4a) (w 0x141c0ba815907bf 0x135437486150c6e 0x18040038cd908e2 0xb4c34386030be2)))) (q (q (q (w 0x5660fb87eb0d4a 0x18542c58d9b0a65 0x31c437482df0382 0x11bc39784230ada) (w 0x1fdc1a384cd0ff2 0x7dc3f5815907ba 0xa6c3ce87ed0d4a 0x151c2d386870da6)) (q (w 0x45402d415985a6 0xb4c2d3879d0fda 0x5660ac8803022b 0x5640fb893b0fd5) (w 0x1fda211c1151006 0x142c66c867b128e 0x188c52c83730ff2 0x1bb437584e70c2a))) (q (q (w 0x1c30186a50d0e 0xb4c0fb87eb00fe 0x108c08a880302b2 0x1ff429f87f1022b) (w 0x7de26a82dc82b3 0x168c03f81c50051 0x8a611485b485a7 0x1ff43018bdd000d)) (q (w 0x1a6a16ec8010bf6 0x1fda211c325049a 0x14ee18d8533956a 0x1a1c214892f0dd5) (w 0x1a9417e853b0fce 0x2122214c1f70c46 0xee43f8453b881a 0x14ec043863d0a7e)))))) (q (q (q (q (q (w 0x180433d87f7083e 0x11c424187f919b2 0x152e17e84e708de 0x5642b7cab50fcd) (w 0x18f431a83dd0fee 0x10a45b0854b0dd2 0x1f9a0acc2fd0d4a 0x197434383cf05ba)) (q (w 0x1cc20acc42902b2 0x120c2a5c08d102a 0x17645bb86eb0482 0x188c4d086610cba) (w 0xbf421481590be2 0x1e5c28341598d4a 0x193440a84830dda 0x1a940ac89a10cba))) (q (q (w 0x4542b7442985fa 0x1fdc21484110fe2 0x1a945b087fd07ba 0x24bc376442985fa) (w 0x180c16e87e70d0e 0x336423882fd0d4a 0xb7621486010be2 0xf542d384cd0ff9)) (q (w 0x1fc45bb86690cba 0x14e43fc84110972 0x1fdc2f8810b1412 0xb741f9831b03ee) (w 0x1e7436986a502b2 0x21fc3fe410b85fa 0x30f43f887f7146a 0x5642a987fc82b3)))) (q (q (q (w 0xfcc2598c3d146a 0x7dc2f8831b0fee 0x30f451a41598fe2 0x12cc0ac867d0ffa) (w 0x10443f8831b0fee 0x1fc451a87fc82b3 0x9b4326853f0b72 0x201405b87eb05fa)) (q (w 0x17c43fb84b30216 0xc6c61e815903ee 0xb4452a87e882b3 0xb54003876b0ffa) (w 0x201405b87eb02b2 0x2de40082fd0216 0x319c33d862319b1 0x200437a86030dd6))) (q (q (w 0x37406781eb000e 0x62c190829305be 0x1a9405b879d0fda 0x56613b8141100a) (w 0x5640f5c0770fed 0x6ec0304159816e 0x205448285bd017e 0x162c0ee8baf02e2)) (q (w 0x4542d185470fe2 0x1bac30a86ed11be 0x1860a088050616 0x1ff43b58ce903d5) (w 0x1bd4375862300c2 0x1fa418586a5016e 0x20040a0880502b2 0x18415687ea80c3))))) (q (q (q (q (w 0x2fe0a087ea80c3 0x18208ac1dd06fd 0x1a1c03041598a5e 0x19d45e1812c83ef) (w 0x16dc326412d8d02 0x26cc1ee42d58822 0x163216ec8770d4a 0x20a21bfc333066e)) (q (w 0x1643fa44298562 0xde4031855109b6 0x86202cc5970a52 0x9443a42198b76) (w 0xf04364852289b7 0x2fdc14981bd019a 0x136a066c2750522 0xab441f43c18b3e))) (q (q (w 0x1f21e0c4db0782 0xaa203ec42b08f2 0x17a42f082990f56 0xa4c4f1827b04f2) (w 0x9e417c42a981aa 0x17a4618858685f3 0x2460e580908a53 0x1a29bc6850a6d)) (q (w 0x764003426384c6 0x7360e6800683b3 0x1a0e9c1d3000d 0x17cc003456f8c06) (w 0xb6e10a82da8b3f 0x1a0edc21503b5 0x182c00345f38c1a 0x1b603680068c07)))) (q (q (q (w 0x842112c225000d 0x8541094211842a 0x182e10a86128427 0x1842111c223000d) (w 0x834003460d842a 0x1ce10a8072841b 0x1a12bc257000d 0x25f4003421f843e)) (q (w 0x184e4d480068c23 0x1a134c269000d 0x322c003463d905a 0xfde1fb80068d1f) (w 0x1a34dcbfb000d 0x149400346c99b5a 0x1b5639d80068a4b 0x1a36bc783000d))) (q (q (w 0x88400346dd97be 0x1b7e3ea80068443 0x1a1fcc3f9000d 0x9bc00346e58fb6) (w 0x1bee40f800684df 0x1a00ec2150039 0x1ed400347138f32 0x181630280068e3b)) (q (w 0x1a393c779000d 0x85411f434f869e 0x8fe17b8006842b 0x1a132c265000d) (w 0x179c43840078cce 0x13f62a384fc85ef 0x5c00780d90fdd 0xbde17b88dc81b3)))))))) (q (q (q (q (q (q (q (w 0x20a441a80670fcd 0x199e26a8b168bcf 0x19f430383f31341 0x1ca62dc8c948c0f) (w 0x162a06cc01901b1 0x1d4a119c3e30466 0xc7c1908a7d0132 0x1d543c787490466)) (q (w 0x10c13d888b0e22 0x7040e485470b46 0x1fc403388a88467 0x1a942b783dc84f7) (w 0x200c03388e28e57 0x319c33d80d88e5f 0x3e4365467b8da6 0x3214019877c81f3))) (q (q (w 0x158e2ff85630aee 0x12b62568c910b0d 0x10342fa8bb50a01 0x112c254836d077a) (w 0x45630a811486db 0x161e2e987b70959 0x18ba365c6810e11 0x27ec63780490bfa)) (q (w 0xd7468785c90d96 0x1a420886810b6e 0x1c2629788668d97 0x98c1d181a90405) (w 0x4840dd81c5009a 0x3544a188430532 0x1b2c48180690822 0x192c1ad82b48353)))) (q (q (q (w 0x16241c986150536 0x98c3b1874906ea 0x7040e481c50e22 0x168c2a385d30052) (w 0x16f40d48457078e 0xe0420886cb1206 0x10dc45087e10226 0x6a6167838c8053)) (q (w 0x4840a980510b69 0xdd606a8051845a 0x3544ad82cf10bd 0xc941ba83208727) (w 0x22dc3f0839310f2 0x3540a943758052 0x7fc6ce83fa8727 0x31041c988a10fc2))) (q (q (w 0x1264128824f0642 0x22dc45087e1064a 0x210a014c3750052 0x21e41bac943055a) (w 0x10e2014c0d50052 0x36c1ba4393881a 0xa4472806710f2 0x30c429484128053)) (q (w 0x217a1bac523181a 0x21e21d1ca4f05a2 0x1f8406a83a30dfe 0x243a1d1c0291142) (w 0x60c01483a3133e 0xa415688788053 0x14d2014cda91086 0x5741cb43a386b6))))) (q (q (q (q (w 0xe5e34387bc82bb 0x24a1e3c2630a7d 0x1c9a1fdc0090ade 0x10ac47c4413881a) (w 0x148e2ff868a8873 0xf721fdc6a507f5 0x260413046cb969e 0x5760ae84628dff)) (q (w 0x18c2398c17b0b69 0x64421146218c42 0x174c4b183748c63 0x1cee5a283dc8e67) (w 0x1d0a39fc2770455 0xa41e0419d833a 0x210c1588029900a 0xa1450684c28e83))) (q (q (w 0x155c0f6804b0a5e 0xb4c1f74285907a 0x1b5c39a86448987 0xfdc13185ff0d36) (w 0x131434087290b72 0x233c15988790a2a 0xf040d585b911ca 0x240c5fb82910376)) (q (w 0x1d0413a88a10fc2 0x243a262c5c30d6e 0x255a2abc4c5076a 0x7ec2ab887907de) (w 0x1314487874104ea 0x6ec3948ca48aaf 0x9d455a829111ca 0xf04383867d0e82)))) (q (q (q (w 0x243c2ab89030b87 0x15bc42644c5898a 0x25043a08bdd156a 0x1db41e085c31206) (w 0x91c1014557898a 0x79e0e781e68b87 0x294071842f0939 0x129a052c68106ba)) (q (w 0x18cc6d7449d8aae 0xd4c01c87290bb6 0x2ad406788e50d02 0x250c0dd80270196) (w 0x9d445087e10522 0x155c48784c50e82 0x127448183c10b72 0x31f405440298052))) (q (q (w 0x1d9c09240398a02 0x37c64e412581be 0xca61948028893b 0x26ac059802b0ad9) (w 0x31e2015c3470876 0x186a059c42b08ee 0xbac19287ab06aa 0x180c43140b98172)) (q (w 0x1f1444285b086ab 0xa4a21dc83511c6 0x1e02253c0db14f6 0x19240be8a8f0476) (w 0x131617e860107e6 0x155e26a83f318e5 0x1a943748ab50a79 0x12e4424453d85fa)))))) (q (q (q (q (q (w 0x15b62f882fd0906 0x176437582410a95 0x15b41e786610cba 0xbf435284830be2) (w 0x31cc300853a8483 0xbf435285370482 0x21b2120c4710906 0x90429e453b8bbe)) (q (w 0xb140d1821e8483 0x1bbc334807b0bb2 0xbf42f886490dd2 0x1974662407b8d4a) (w 0x105c1e7808d0cc2 0x17c435282fd0972 0xbf424188490906 0x21aa29ec5f10c46))) (q (q (w 0x183c432454b8ff6 0x153408585e700ce 0xb142a582410d0e 0x1bbc37486690bb2) (w 0x1a942f886cb0a7a 0x4ba2b6c62305fa 0x169c52080cb1792 0x5bc32e89a10966)) (q (w 0x1bc1b983fd062a 0x308c05484110ada 0x152c1208c830d0e 0x1ba433485d9058a) (w 0x188c2f886cb0dde 0x1a9417e853d0a9a 0xc561a3834a858b 0x1bbc162819d0f09)))) (q (q (q (w 0x67631182fd0a7a 0x1ea162c27b10c9 0x19744d0819d09b2 0x188c2f8853d0dd2) (w 0x199a03dc6a505fa 0x1a9417e86cd0c0e 0xfcc58b419d80f6 0xac432434b89aa)) (q (w 0x29a424880b7090e 0x19244368b170ade 0x197434286e3151e 0xd2c28381010f2e) (w 0x67443885470b46 0x1eb4422882904fa 0xbf42a6807b10c2 0xc443c882df0d4a))) (q (q (w 0xd9c24884fa8057 0x3e418e825119ae 0x1f4442b827d0772 0x15bc20f83151076) (w 0x2a3c32482270482 0x4043cb8c230dc6 0x1b4c5b0850702ea 0xc443c882df00f6)) (q (w 0x19c05b848700de 0x1a9417e854d0056 0x12cc55c8556844f 0x19c05b847d044e) (w 0x67a015c07b0056 0xc6c1a9850702ca 0xbf43c8802b0a96 0x89e16387c28057))))) (q (q (q (q (w 0x89c41a8bdd05ed 0x15bc06c81a30616 0xb1e03d85fb0c02 0x20d417b8bdd07dd) (w 0x152c3e7830b16c2 0x1a9417e82c70cf6 0x1f3c28342c780f6 0xbf416383530332)) (q (w 0x2c8a163c02b00f6 0xc761858311956a 0x2d641b3c67d10fd 0x248434384fd19ae) (w 0x5c2d3833f063a 0xfcc2ab8019001e 0x66403785070756 0x19c05b848708fa))) (q (q (w 0x153403d82c7086e 0xb1e01586a505fa 0xc760858a4f1089 0x219414f804f0c55) (w 0x21b430a847b0b16 0x46c09080f50482 0x35c18e830b0bce 0x218404782df086e)) (q (w 0x67443885a30a8e 0x42c35282fd0a9a 0xb7411381a2809f 0x664027886b0e56) (w 0xb1c1a5850702ea 0xbf403d86b70056 0x13e61e89428057 0x18a434381950569)))) (q (q (q (w 0xac17e86ed0dde 0xc44431419d8d4a 0xeac1f9831b044f 0x1a1c03d819d0a0e) (w 0x1a9401582fd0dda 0x1bbc3c881a28057 0xa74365872b0c6e 0x1a9426c8417098e)) (q (w 0x3640c7802b05fa 0x11426c840d00f6 0xbf42a6802b0822 0x63c436419d8d4a) (w 0x2c5c43285471062 0x103403d819d10e2 0x2d842a68411008a 0xbf4352802b09b2))) (q (q (w 0x1e440d1872a831f 0x185429b86ef053a 0x136420b84c7031e 0x63e17e86a50056) (w 0x26820cec68709d9 0x1bb4377865d0c6e 0xc5466b429d8d4a 0xd241a186c6853f)) (q (w 0xe2407b81df040e 0x4c415282a30572 0xdcc14f849119b6 0x215c438827d0b4e) (w 0x169441d87d11122 0x268412085db0ade 0x1ec32e866b0dc6 0xbf43528b610a9a))))))) (q (q (q (q (q (q (w 0xf7c66b40f785be 0x198c0b584b118e6 0x18dc31483cf011a 0x152c07b86e90c2a) (w 0x11f4037829d0f22 0x2d840ce818f06a6 0x103420b841109b2 0xbf42a6802b07fa)) (q (w 0x1a8a015c07b0d4a 0xac24384e71a26 0x1be35286cb0a96 0x714036826900b9) (w 0x18a413b8291011a 0x23a4639824110a6 0x11bc03d854b00de 0x137427984710906))) (q (q (w 0xf4435286cb16c2 0x31ea02ec2fd0056 0x23a445588d9038a 0x17424e83ee80df) (w 0xee432c82908263 0x139c09888a9038a 0x121c02e83ef00de 0x1a941e88b610d96)) (q (w 0x4c6015846f05fa 0x4c446e8d13115d 0x139c02e83ef00de 0x1a943658b6108de) (w 0x121c01583d105fa 0x71438e405d931a 0x1be43580db0532 0x19c2a5838307dd)))) (q (q (q (w 0x42c24582f700de 0x137423786cb00ba 0x1a9401583d116c2 0xa7c2af405d85fa) (w 0x121c1a989eb0ec2 0x31cc06c833f0676 0x26cc00c800f002e 0x2d8402e86010ade)) (q (w 0xac237847107a2 0xae03d86a505fa 0x5c19f833b0abd 0x15342388019001e) (w 0x180403d86a505fa 0x1e4407b810080bb 0x237445783fd033a 0x140c28280a7053a))) (q (q (w 0x11c426a85410b8a 0x1ec35282fd19ae 0x1be30085fb0056 0x71402e85db13d2) (w 0xf3a02ec06f0ade 0x1be28280a70222 0x1a9417e847109aa 0x1ba07bc05d0056)) (q (w 0x17401586a505fa 0x18ec6108cd680df 0x27ac05485a709fa 0x18a42ab85c1032a) (w 0x36401586e908d2 0xcfc19c833d162e 0x3c00c80170676 0x3dc02e86cb10c6))))) (q (q (q (q (w 0x1a9417e854d00f6 0x1a1c113410180de 0x1a9402e86cb0202 0x2122080c07b01ee) (w 0x17424182fd0dc2 0x1922088c1010972 0x1a72098c6290476 0x218c2378c73083e)) (q (w 0x4c46a789eb0d96 0xbf4352805d0222 0xcec08084830972 0x5c00c800f0672) (w 0x3dc0158b1701b2 0x44602e898d00f6 0x353a0b5c05d1319 0x5aa0c7c4110262))) (q (q (w 0x19740c789eb1a26 0x120c6398111079e 0xcec08084e708de 0x5c06c88630672) (w 0xbf458b8019001e 0x174365802b00f6 0x177a07bc0f70d4a 0x133443641019062)) (q (w 0x1b4c08087ad10d6 0x168417b82c50a8e 0x23432680491a2e 0x11bc30a8087032a) (w 0x131409881670f02 0x1034547817d00de 0x1b2c07b83f30c0e 0x1a9417e802b00ba)))) (q (q (q (w 0x17612e8ae28057 0x7d4280846f0915 0x19742418a0a80df 0x1a9417e83cf053a) (w 0x3de01584170f0a 0x1be44f5860f1645 0x3dc25c84d50aae 0x10443c285610982)) (q (w 0x1ec17e840d082e 0x8a07bc6a50056 0x31ec52781c5059e 0x14fc0498cd713d6) (w 0xfcc3e7801104da 0xeac35286cb00f6 0xbf4015805d0ee2 0x15c2008c10b01ee))) (q (q (w 0x7d403784830e2e 0x3dc02e87710022 0x1a9436582fd0216 0x4601582b30056) (w 0x196c4f5405d8d9e 0x1a9458c85a90b46 0x7e414e406f8c02 0x17401582fd03ea)) (q (w 0x2c640378bf480bb 0x176c2b7805d08e2 0x4603d802b0022 0xc6c1a9867f1a0d) (w 0xac15882268057 0xb445278b108057 0x2da015c02b016e 0xbf43b582b3071a)))))) (q (q (q (q (q (w 0xae01583f305a2 0xb202ec26d0a7d 0xd9a016c4110796 0x1be2f883bf0aa6) (w 0x1bc03dcbdd11b9 0x17c4353873b00ba 0x3514149409385fa 0xed404980f781be)) (q (w 0x3dc41a409385a2 0x1a9c39d809301ef 0xac15882d10be2 0xb617e802c8127) (w 0x2dc02e806f0719 0x1a9c39d82d10126 0xae17e802b0be2 0x176438852711b9))) (q (q (w 0x1f144428701124d 0x10a405b409390d6 0xfbc55a8845149e 0x24c2938101893a) (w 0xefc2f882f500ba 0x42e008802905fa 0x10dc293810100b9 0x40601580110052)) (q (w 0xdb41a9819f0511 0x19fc015801105fa 0x5f409180bc8223 0x2f623a84251292) (w 0x11c042808b0221 0x10340d182630c92 0xf7433880bd0d56 0x180408080930cfe)))) (q (q (q (w 0x42c079871b151e 0x11401580110052 0x127402e40bd85fa 0x16f411e41018052) (w 0xac17e80f30c02 0x2f420880110052 0x32740898c3c8217 0x40443589270223)) (q (w 0x48e008802900ba 0x4c617a82fd078e 0xbf408583bf0be2 0xb5205ec0bd0056) (w 0x1c6c037872903fa 0x1dac33e85fb0636 0xa401582fd017a 0xb41ea406f8022))) (q (q (w 0xec1f9831b0e36 0x1dac33e85fb0096 0xac008802905fa 0x165c1bd402d80de) (w 0x87a05ec84f094a 0x166c4d886450202 0xa417e806f0126 0x1654015802d0022)) (q (w 0x1274309410180de 0x103402e806f0b2a 0xa417e810101e6 0x24c015802d0022) (w 0xac0088029005a 0x1bc2ca864c805b 0x53401682f5081a 0xbf400880290056))))) (q (q (q (q (w 0x1bc0d1826280df 0x53401683dd0d56 0x4401482fd0056 0x5843e1804e8057) (w 0x9341928829102a 0xb6279802b02ea 0x12c433c866b15e9 0x20543cb816102c6)) (q (w 0x135435484f3005a 0x198c368402d8056 0x59c28184b10c7e 0x1aa4016881502c2) (w 0xb617e802b09aa 0x249c037cbdd1051 0x203c14184a900ba 0x4063b586650cf2))) (q (q (w 0x140c208845d0245 0xa408082cd0956 0x13543b586a90022 0x21aa080c2fd0056) (w 0x42e02e8927093a 0x8e40d1810106a6 0xb4089819504ae 0xbf401584d50ed6)) (q (w 0xb63cb80110052 0x249c435849d04c5 0xac26a876b00ba 0x406008802905fa) (w 0x10b41a981890835 0x1dac35480b70202 0xb417e802b09aa 0x141c24088148203)))) (q (q (q (w 0xb41de82f50c7e 0xb617e802b09aa 0xb402e83830201 0xbf401584d50ed6) (w 0xb613180110052 0x7142c9815b10c9 0x406014847500ba 0x29e28280a7033d)) (q (w 0x4e4053847b0201 0x1b442ed856f0346 0x12c400882fd0ed6 0x135427f86a90862) (w 0x2192080c1130056 0x24e04985270ee6 0x40433f805d08f6 0xbf401584d50ed6))) (q (q (w 0x29a080c0110052 0xbf4080850502c2 0x13fc35484310962 0x406089802b09aa) (w 0x2dc083847d08d9 0x13fc218868d0202 0x261443241018056 0x174493886b10da)) (q (w 0x140c208813988ba 0xbf401584d50ed6 0x56e08080110052 0x4e6014876b0271) (w 0x13543b583bd0261 0xa2098c2fd0056 0x4a44c3410b8216 0x4c42b7810b0cfe))))))))) (q (q (q (q (q (q (q (q (w 0x1dac09c84110072 0x40400882fd09aa 0xac0ad8481016e 0x13543b581228073) (w 0x24a085c2fd0056 0x174085856f0262 0xbf401584d50ed6 0x24e01c80110052)) (q (w 0x25dc2d081ed0405 0xc8443881c517ea 0x27c10982cd05be 0x540cf81db010a) (w 0x5d424084ab0346 0x6241a088330a06 0x12a42ed856f0822 0xbd422e8433130e))) (q (q (w 0x44c049867f085a 0x1aa41e483bd0072 0xac26a876b005a 0x2244380401585fa) (w 0xb60c1803d197a 0x2c94087800b01a1 0x19dc475403986a6 0x40400a806906f6)) (q (w 0xd4c6d880b68127 0x12043e1409f802a 0x10b41de80c50072 0x27c42c403986a6) (w 0x40400a80390126 0xac17e84d50ed6 0x176c26a876b005a 0xbf41de82f50ade)))) (q (q (q (w 0x541a980b70056 0x2192016c0110052 0x15bc01688711a8e 0xef417a80690bb6) (w 0xbf401584d50ed6 0xb60858015802a 0x15bc098840910c9 0x21ac436841f005a)) (q (w 0x1dac00a805d0202 0xa417e802b09aa 0x149c3b7402d8022 0x540168039924e) (w 0x13543b580110052 0x1f7a00ac2fd0056 0x21aa016c9270a4e 0xa40168093956e))) (q (q (w 0xac26a876b0022 0x21c2016c01505fa 0x5426a876b00de 0xb41de82f50ade) (w 0x1c02037c02b05fa 0x543eb882b0f4a 0x46008802900de 0x11744c381290311)) (q (w 0x1dac00880b706a6 0xbf4016867f09aa 0xb441c640118056 0xac26a876b0022) (w 0x117200ac0b705fa 0x1dac00a853506a6 0x4417e802b09aa 0x23742f68296802b))))) (q (q (q (q (w 0x4417e80150ed6 0x8a00ac02b09aa 0x714015c2d1128a 0x441da8015005b) (w 0x1be4a18834802b 0x1f9a04fc5ad0c89 0x31641a88370e2a 0x340a068c72f10ed)) (q (w 0x103c50941018a9e 0x1a4c59a410b8d02 0x48e156882e821f 0x22d2094c59d12b5) (w 0x24cc3454131802a 0x2d64647890a8273 0x3242248b4c82b7 0x4242158097022e))) (q (q (w 0x32626b8706812f 0x113a084c41519c1 0x45e216835309a6 0xa4a0b0c3cd0c85) (w 0x2ad46bf416b9966 0x5ae13b816b11ba 0x36220bac0770029 0x23740b5885705a2)) (q (w 0x121402c405d80ba 0x5ae237802880b3 0x1b4c1f282330e25 0x136c13a8c2b0aca) (w 0x194c35e85db0632 0x2a5c31083ec82fb 0x124c0be802901f6 0xa3c59587b70396)))) (q (q (q (w 0x30ac2b285d30392 0x194c35e89d104f2 0x16d207dca4d1952 0x54c1168095812a) (w 0x60c49f83250242 0x3ec3d8817d81aa 0xf42c340fb8aca 0x2b220c7c0fb0322)) (q (w 0x3ac28e811f07fa 0x7a41bc85af09ce 0x47e23b842b0796 0xe5428e868517b1) (w 0x191410183fd0a2a 0x7742ed85bd0c8e 0xdfc2b481bb0c2a 0x47c2d189771a3a))) (q (q (w 0x47e19b833108ee 0xdfc1f1874f03c5 0xecc00285a31a3a 0x1c143398858833b) (w 0x139c4158687033a 0x117c48e802901d6 0xccc4448cf908c6 0x67616f8899066a)) (q (w 0x34c459b86b90601 0x27746148569051e 0x47c43d85a900a2 0x9341168565033a) (w 0x3ec4a68191064a 0xcdc1d888851132 0x63c19987b10662 0x3ee35b80670632)))))) (q (q (q (q (q (w 0x17dc29886750215 0x10442db8d0f13f6 0x1a042e4806906ba 0x27843ba84068217) (w 0xdfc1c58389045e 0x4e42d389dd1a3a 0xa644a186530376 0xea419883330526)) (q (w 0x2264085887b0d02 0x221407d88911176 0x16d208fc0d500ce 0x12545b8418f8dfe) (w 0x1a5c3c586bf12a2 0xa20cec3b70bd6 0x8341eb419f87ca 0x76e00a83c08397))) (q (q (w 0x20d20fac2b10281 0x22143e281f5112e 0xbc40c7848c83eb 0x1c040fa418f927e) (w 0x23720fac7c5110a 0xfbc3fd40fb81f6 0xf0207dc0fb11c6 0x12b429541f98b2a)) (q (w 0x29cc42882df16ba 0xfec4718217065a 0x7d401488850f8a 0x80c05782fa83fb) (w 0x1eec02b81d31286 0x98c2ca84f703fa 0xa415888350782 0x3ec3fb88dd03ea)))) (q (q (q (w 0x2b40fe83c0815f 0x23741588835015e 0x238a057c0fb0fee 0x214402d81d387de) (w 0x168c15888351026 0x1fdc44287c5015e 0x1fda02dc8dd01f6 0x16c46e82b10222)) (q (w 0x3ee16f832c815f 0x2bc41a807b00b5 0xc64358854a80b7 0x146203dc1f50052) (w 0xfc44c540af8dea 0x290c12880af11c6 0xfdc3ad81dd106a 0xa444287c50b06))) (q (q (w 0xf0402d804b03ea 0x19b4122837a815f 0x16c05783c10223 0x2be03d81f50052) (w 0x7d4014845713ed 0x4ba0fec05b015e 0xa2c04080c70186 0x654243885100c6)) (q (w 0x7421d81ad0fee 0x20d431287c511c6 0x16ac42787bb0372 0x11ac0fa80290b32) (w 0x2bc02d804b03ca 0x1bcc39b88348187 0x31e2cc8a1706fa 0x11ac31686d506a9))))) (q (q (q (q (w 0x18bc3728862835b 0x7640e887bb0dba 0xe4406141ad835a 0xa402d81fd0782) (w 0x13dc3dd40c383ea 0x218c4aa804b03ca 0x2ab403d85990186 0x16c1e080af0096)) (q (w 0xda061c1f50052 0x6b43e981d112aa 0x166406185ff0a46 0x1ec02581f50052) (w 0xf0402d80af08d6 0x25140dd8138806f 0x238c01b88510d32 0xa40fe83c10722))) (q (q (w 0x153201bc05b03ea 0xf9425784110dce 0x11ac03d843b0782 0xa400e87f70562) (w 0x16c01b867d03ea 0x30e00e8d78815f 0x29ca0d6c1f50052 0x229c0e8cbad09e2)) (q (w 0x4440ee82930502 0x20d41e082750b06 0x2bc00e87f70562 0x7d401488850f8a) (w 0x16c01b867d00f6 0x214427380c6803b 0x444544818b06ca 0xa41e0803b010e)))) (q (q (q (w 0x238c03d804b03ea 0x2be02d80370cfa 0x13240c58a9906b1 0x27dc1b8853907ca) (w 0xa4442866d0bfe 0x238c03d855d03ea 0x11ac00e80370cfa 0x761e0805b015e)) (q (w 0x6f417480cf054d 0xcb405c8037804e 0x22143e2894314e6 0x80a03dc1db11c6) (w 0xdac006802f03e2 0x14941e3826f0726 0x16e41f285ff04c6 0xa6c03d83c103aa))) (q (q (w 0x7402d81f50052 0x11c41c98862805f 0x2b841cb86ed102a 0xc2c1e085b907ca) (w 0x1ac401788350d0e 0x16c0fa80290ff6 0x1b5c1fe848e805f 0x139c4c488e30186)) (q (w 0x1a1c01786ed15ca 0x7d4014830b0d62 0x267c3fb407b80b6 0x1bd447182b1015f) (w 0xa4017886300f6 0x1bd40d6407b83ea 0x188c2ec8ae1041a 0x1a1c02d85530bde))))))) (q (q (q (q (q (q (w 0x7d4014830b0d62 0x1bd455589888187 0x22ec47140c78bfa 0x1ec15887f7018e) (w 0x16e40fa8029005e 0x1fda03dc0c300b6 0x1ec12682b116ae 0xc642a583c1005e)) (q (w 0x146c0038af880f7 0x1b0c1e0809d0bb6 0x22143e284c907e2 0x20d402d81f50052) (w 0xb7c017818b00f6 0x77c2c5861503a6 0x16c2ae870d0a9e 0x740fa80290d62))) (q (q (w 0x24e452187c5110a 0x29cc4a180dd019e 0x30e03d8835005e 0x892035cc4300d5) (w 0x1d1c30880c7836a 0x17fc292808f00c6 0x169c1e085b51152 0x3740dd806b0186)) (q (w 0x9341748c3d019e 0x24e45d6894314e6 0x1ec41a805b1486 0x1f14442801d005e) (w 0xbe03b801d8ff6 0xfc0208a830f49 0x1a041df8530807f 0x37406786c68083)))) (q (q (q (w 0x19c01780b680b7 0x15bc099407b803a 0x44600481328187 0x1fa40fb88130fcd) (w 0x188c318879d0fda 0x19fc365801b079e 0x1c0200dc23107de 0x50452788470f52)) (q (w 0x6e1f7801b0052 0x44633f81110da1 0x6c06c85f309be 0x135c06181108037) (w 0x2cac04a401b8036 0x8b464e812102a6 0xc940c180d5127e 0x1f4438040958306))) (q (q (w 0x5b2061c0951122 0x1264128824f04ea 0x354192893f0526 0x1f4406181118306) (w 0x5f2061c0951122 0x25604a80c30fa2 0xd42061c4b312d9 0x32c09382930bb6)) (q (w 0x1a444983eb0cea 0x7406180950d02 0x111c443412780ce 0x1a0449441338cea) (w 0xa20a9c067003a 0x10d4380816d88e2 0x19a42aa8ccf0672 0x4cc254844b02a6))))) (q (q (q (q (w 0x6ec13987b9023e 0x194c35e85db0532 0x256c4258d5b0526 0x30c04a8681024e) (w 0x7ba099c067003a 0x156c2ec81dd15f6 0x27ac2d0824b041e 0x261c2bc836306d2)) (q (w 0x4cc4dc844d089e 0x30c04a86811ab6 0x212c32b8067003a 0x20bc14c81bb12b6) (w 0x1af42ed81271286 0x221a099c2930ca6 0x228a0bec6750886 0xce409d8135157e))) (q (q (w 0xda43348555199e 0x1a042fc845302a6 0x212c32c82730186 0x49c23a88ab12b6) (w 0x1af42ed813302fa 0xa640dd82930ca6 0x30e033801d012a 0x11242bd81271229)) (q (w 0x19c00e81330186 0xa4c32986bd0bb6 0x35414c81bb012a 0x30c02883208187) (w 0x1af414c821d1656 0x14606a82930ca6 0x29f4028818d0e61 0x1af432b8b2b043a)))) (q (q (q (w 0xa640dd81390b4e 0x3541498653004a 0x19c00e80950d02 0x63c0ff40518186) (w 0xc7c0c6817b046e 0x4e42d38051064a 0x250c32986570376 0x2cac149895b0532)) (q (w 0x1a04061802501aa 0x47c033801d012a 0x30e34083f680a3 0x6a028c99f00a1) (w 0x19c00e811301ce 0x47e57c802881cf 0x3540a5821b0531 0x1c1c0c884b3064a))) (q (q (w 0x25418c801101ce 0x1c040884011804a 0x14400887dd113a 0x48400f8204804b) (w 0x942e982990526 0x2542ae80d50306 0x144008889d0fba 0x7e09680a48023)) (q (w 0x21aa012c1db10ed 0x2c6c00e4051803a 0x2962f889b0812b 0x1a073c67d1399) (w 0x15740ad40078bfe 0x48613186d68223 0x125a093c26d0ae1 0x1acc0e5412d8cfe)))))) (q (q (q (q (q (w 0x4d633e85188267 0x82a0a9c67d1161 0x1a4c36d415b8aa2 0x5f624385c082f7) (w 0x158a0c6c04b0809 0x4407f418f8d02 0x25e143809681ff 0x520c8c3530c2d)) (q (w 0x11dc39041ad8846 0x74e35880288397 0xa20ecc6870051 0x1ab401441df8d0a) (w 0x7be357802883cb 0xa20fac5990051 0x1bf401441f78dea 0x7fe185802883fb))) (q (q (w 0xa2043c0870051 0x18a401442058c46 0x82e1828028840f 0xa2106c3030051) (w 0x142c014420f8a1a 0x87e18980288427 0xa2113c3070051 0xc3c014422f8612)) (q (w 0x8ce18680288463 0xa211cc2d90051 0x1bbc014423b8906 0x9063758028847b) (w 0xa2122c6ed0051 0x1b4c02340298dd2 0x9363698510808f 0x21b212bc6d30a29)))) (q (q (q (w 0x4f2134c6151062 0x59c0b68815150a 0x10440c485bd0a06 0x18541ef8086827b) (w 0x6262cf872682cf 0x21b2137c8151821 0x2a413e847b14d2 0x8c40b28829108a)) (q (w 0x2420b2c2df043e 0x306c21f8c2d0382 0x8ec04640919856 0x38413c86c6843f) (w 0x8f2070c2990522 0x5c4126427d8c2a 0x10bc31e823e849b 0xa060ff8240847f))) (q (q (w 0x1efa144c4cf1571 0x11d40ef816b0396 0x21c48b428b8856 0xa5e00a84da851f) (w 0xf2c5bc429d8632 0x20d41588158853f 0x221400a8bdd01fe 0x165451441598f8a)) (q (w 0x1dc0ac88dc8547 0x543818135076a 0xbcc03e88e8826b 0x215c41d869f0002) (w 0x3fc3fe82d10562 0x260c32087d11122 0x1f600a81350e06 0xec0a9859b02c1))))) (q (q (q (q (w 0x540a186410bf6 0xb6016807c826b 0xed203ec2d10045 0x9340f4402d805a) (w 0x15640db41538872 0x236455a883682b3 0x6dc00080f6836f 0xb44156801501ef)) (q (w 0x128455e84e0836f 0x1741688d8483d3 0x1f1407f87f680bb 0x7a423f805d110a) (w 0x541e5859706f2 0x46202ec02d036e 0x5402e86890682 0x3dc23f877a8233))) (q (q (w 0x1f1407f87f7055e 0x9542708119110a 0xb4168801500ba 0x137c4c1801880bb) (w 0x145a07bc05d09ae 0x8440528c730a26 0x12cc1da82d101ee 0x17426b815309be)) (q (w 0x1761fe8015005a 0xa8a04fc25d013d 0x1c0c367809f00ba 0x1002016c02d0796) (w 0x17647a832b06de 0xa4c16180d50de1 0x14c1da82d11a8a 0x2ba2016c2ad005a)))) (q (q (q (w 0x5a204fc017026e 0xacc01640f782e2 0x20ec3b987e6805b 0x90208cc82f106a) (w 0x1c0c5318087064e 0x4fa016c02d03ea 0x7bc0f281378bee 0x9120a9c1f50cde)) (q (w 0x2c5a0b4c1d90416 0x7d409b40d981b2 0x4de0cf81530652 0x90425c81730e59) (w 0x5c62ca81f50052 0x16f4208835b12cd 0x8bc113808c82e7 0x134c54588e2836f))) (q (q (w 0x76414041e98966 0x5ac0ef827e8423 0x78c21387c0844f 0x71c3c7874b12a2) (w 0x27a40d282350c3e 0x23bc53383731062 0x5c40228547044e 0x543ee889d116a)) (q (w 0xee20d2c19f0bb6 0x5761b9834502ba 0x17442e682cb0349 0x541f4860b0b7e) (w 0x6943618900834b 0x69600a85db0966 0x15a40ae808702e1 0x193c32886950d2e)))))))) (q (q (q (q (q (q (w 0x1e6c2d486c10d22 0x5c4f58227065e 0x335c2fb800f0032 0x12cc0d2859f0d1e) (w 0x134c0cf83e90bb6 0x5ac0ef802882bb 0x16a41a38b88834b 0x78e45a890111c6)) (q (w 0x9362ed84b317c9 0x9562ed84b317ad 0x1b044a1869500b5 0x127c2518169106a) (w 0x7140e086050922 0x1f1402882550ad6 0x352c1268347068a 0x78c0cf85db0966))) (q (q (w 0x5425985db02ba 0x7bc0f289ea849b 0x12440e4809084ab 0x173404389eb13d2) (w 0x12cc2ed81e307d2 0x9343dc887b002a 0xa240f1409182ba 0x22ac45484b30bb6)) (q (w 0xfa412a8091034a 0x540ae824d033e 0x21c0a981708123 0xfa404885a11aaa) (w 0x2bbc46e4091833e 0x540ae81e30122 0x442048c5db0966 0x24400a82cb03d2)))) (q (q (q (w 0x364105810c8123 0x11cc23e823d02de 0x17dc0b581df08d2 0x6dc06c410d802e) (w 0xf4424380a1047a 0x192c19c839b073e 0x26f42fb8019002e 0x67c1f485ef0b6e)) (q (w 0x362050c0910822 0x192c1cd8267090e 0x3c19c85f70822 0x182c2de8019002e) (w 0x284048819f07d2 0x16f4048400f802a 0x6636180d0802f 0x8f43cb80a900d2))) (q (q (w 0x10440cf826f0476 0x12cc02482bf002a 0x10440cf864b0bb6 0x17440cf81710122) (w 0x6dc11d823c8143 0x192c05082710e2e 0x10440cf800f002e 0x5cc048400f8122)) (q (w 0x28656c88d8802f 0x121c054812b0739 0x28ec1a080190822 0x124050801700a2) (w 0x127c25184d30652 0x176c2598015001e 0x432007c091033e 0x69433881ef03ca))))) (q (q (q (q (w 0x3e0cf83e9001e 0x9ac0348ad910c5 0x244208819f07d2 0x3c31c85cd0c6a) (w 0x20d46d487f6802f 0x32c40b48ad90033 0x127c0be84d30946 0x3c1038091002e)) (q (w 0xb2c39740a1833e 0x127c269817d0142 0x2440078207002e 0x72007c015033e) (w 0x760a0801780ce 0x54545878911c5 0x134c00785db0966 0x286078800e8123))) (q (q (w 0x1a3c2ed8d471169 0x24405081111202 0x17340b940f1802a 0xfa404880a116c6) (w 0x2102095c0f1002a 0x54384815d97ba 0x5bc2d18a3882df 0x2d8c03183a50682)) (q (w 0x16f4034841107d2 0x240409588770072 0x3c048868f0222 0x3c405080150bb6) (w 0x52c058895081e3 0x94410d82610292 0x6fc0e382ef05e2 0x2c64f48321064a)))) (q (q (q (w 0x2c438487451081 0x21dc07880bf0306 0x2d8c34789010256 0x2843ee889d0222) (w 0x176c1f4800f0122 0x191a048c4b3002a 0x2c6048864509d2 0x24e2078c93903b5)) (q (w 0x20ea095c2b11a4e 0x1f441588149912e 0xbbc0a3414b9122 0x33dc5ed8939113e) (w 0x115c277832519f2 0x13e441b41478316 0x1620b7c1470562 0x1e940b784370986))) (q (q (w 0xe40c587450562 0x50202cc12b0296 0xc6414b80590022 0x4ae68d829c80b3) (w 0x11e45f385a91155 0x242ed814d08ba 0x1fc2cd81ac8283 0x2941648080829b)) (q (w 0x22ac169842b0b2e 0x135c079814d0f72 0x51c0a086d109be 0x2fc33f84370316) (w 0xfbc0e286ab0022 0x4ac18c80390012 0x20614e831909b6 0x2fc49c82ed1afd)))))) (q (q (q (w 0xa7404083190022 0x264114405980b2 0xc7c0a781fb13b2 0x9dc34f82e70786) (w 0x200c44b8d528103 0x1643ee889d0022 0x296156887680b3 0x8241a740f380b2)) (q (w 0x9d44a181fb0522 0x22743ee80f31082 0x3ce480805910ee 0x9d4095c2ad1081) (w 0x21c0fe82408283 0x4fc0d2837a828f 0x53e008886c829b 0x21720b7c0870481))) (q (w 0x5ac12241719b06 0x185452c80868307 0x5ac113823d06e2 0x342c2da41ad833e) (w 0x139c0c581bf864a 0x2104175802f0ace 0x23bc0ef87dd0562 0x1c780b2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(3,135805861142572),(4,17249050865),(7,1085497817156272224),(8,532505),(9,990910679572963476),(10,16980516960),(11,14227611673),(12,116560447602772),(13,9335178518312065179692),(14,116558434132033),(15,125908377215129),(16,247617327481424532671255748614),(17,12483076154),(18,105561438552128),(20,9445859000902036996222),(21,139101173751844),(22,139104395731046),(23,14227873857),(27,1338799985088728350877099434876934),(28,125358553686081),(29,132506789388390),(30,2147688455),(31,1490951),(32,8892375604550803562701),(33,57181517660167),(34,13423403111),(35,1076488965479981159),(36,14362927207),(37,15369789542),(39,14228324407),(40,14228652116),(41,1139543212245614785),(42,436895895246807060),(44,125352849408065),(45,32039854976030798694752262),(46,72846193301952654541856913),(47,905319193217540233),(48,1139545957937119256),(50,900803498022609028),(51,5704785945),(52,119311307448416),(53,1338799980857119011311776815955972),(54,112709673787436),(55,116560447045652),(57,112159649464365),(59,794709),(60,77379443782593027605930080),(61,139102449238081),(62,139101173751866),(63,3800484196077745479725),(64,572012682375815174),(67,132507191197798),(68,1004424227301351521),(70,11678236816),(72,132507057758304),(73,116561118937152),(74,14228119617),(75,4990076945549871640387038838448275),(77,3837251568588969656337),(79,70729687520766035332595859),(80,1085497817156264032),(81,8560230599291517042833),(82,138550747037760),(83,633892403614643588182983245920),(84,9445732883617782431840),(87,954846692275658836),(88,8892402627797499379808),(89,1031442526463664276),(90,12281471000),(91,139098422247448),(92,37781367125939106739388422),(93,4496736280),(94,1071984268086108262),(95,105563317854232),(96,837769598262853781),(97,1085493418572693548),(98,7896161326734450335798),(99,584362711161498060632718368812),(100,1139543212245606613),(102,37782510828575276358901766),(104,1135023667216056444),(105,4612068860682953924614),(108,1053962173263904920),(112,262470492295730749823648940038),(115,1139543212245155942),(118,589316889170314816692704206903),(119,9335083942722574745655),(120,16979075134),(121,138553766961276),(123,9224362949183414722711),(124,391848905400533023),(125,860223817074008070),(126,84023517550922875531362322),(127,572010483419389958),(128,468430990793285667),(129,9076770979995400216723),(132,77380144848956864083796113),(133,1085493418573504608),(134,5192886188723731665802674693980256),(135,572025878461554747),(136,130307497607292),(138,1044943972651024423),(139,9002997513396912554080),(140,8412670170695935918134),(143,9224480053217744371807),(144,1153054011127627820),(145,109964115378230),(146,138552827191381),(147,1085497266058829920),(148,38385830008724823898161158),(149,138551418126390),(150,9335178533709322756289),(152,1085477469681352776),(153,8781713157802972463148),(154,9445872508951535878246),(155,4888650044669473167813821923639392),(156,73753367358550390671884390),(157,986391133604241540),(158,42540184512681865496795869200620961888),(159,9076870068534930620518),(160,138551418126387),(161,16980599013),(162,8006571527915635900440),(163,75566940609472214338617446),(164,68915486904888825922199558),(165,1026904836203642945),(166,42540367076656659825509152104693678176),(167,117660629778457),(168,125909316288644),(169,9261337509270549151846),(170,8892402624498562048102),(171,626468995062080380987152965652),(172,75566940622992357526364262),(173,8892290026260601020518),(174,1135007169977819181),(176,633898146676459638310974324833),(178,348486034023162925492795563587565005570073),(179,8892407073114956685385),(180,9445858987704877244542),(181,122609975935072),(182,122610244370528),(183,77380476935391134193008742),(184,9297996782744185086015),(185,1085498365570457696),(186,16980516949),(189,69827377872958),(190,77380144785889425058111584),(191,1967621532168809665323795308871686),(193,77380476935376840541847648),(196,77380144857965713075453996),(198,77380255551942604891988070),(199,596757225082672621383140450348),(200,332155637733148062439801547676107001749600),(202,95668317397088),(203,106113677910112),(204,88520954880096),(205,106113677860960),(206,1393944955634440848813387998661230381689257988),(207,141303418437728),(208,1807979099049630498822),(209,12886425645),(210,9445858996502446194784),(211,534855084592973564704562069559),(212,125357277937689),(213,563003285440053254),(214,72845713691104285574340704),(215,31435871794170939535073345),(218,100067035111527),(219,106115691053182),(220,130857253134438),(223,240188779776408636472539987974),(227,343042512870481789928790896847225612517420),(229,9076798001594171465878),(230,11074297900),(232,240180317295711867565347323910),(233,16845856894),(234,15369281580),(236,16577388670),(237,2072672),(239,16577650814),(242,16846250110),(243,8560320671284668424328),(245,116558433886232),(246,12282290278),(247,16846119038),(248,819750800901554279),(250,16576921702),(251,141304224686206),(252,1908838),(253,6778404909),(254,141303418986622),(255,105015911309438),(258,132507192090750),(259,132507191599230),(261,106115691372670),(262,106115691405438),(263,122609976205438),(264,9445858996500567613566),(265,122610245099646),(266,609136625364710828609026965549),(267,562985691509088262),(268,1031441426146336871),(271,1004398384079945824),(272,75564874330933330237825068),(273,15905955884),(274,8707655929794820931628),(275,968391031161602144),(277,4686036000205414219782),(279,106115691176062),(280,105015911112830),(281,105015911243902),(283,468430992672546863),(284,141300197212256),(285,122606217838688),(286,1153052361390276734),(287,581901037621721930034454200364),(288,9445859000902036734078),(290,9445859000900962992254),(293,117112149655684),(299,1157563655585259617),(300,1031445275377049801),(303,11878793260),(304,1783450743219552262),(305,16174686252),(306,7674714809115245346860),(307,132504104607788),(308,72241213793185400758018112),(311,9445818464105330712734),(317,954873082366459969),(318,1153043563149246575),(322,1126025815219691622),(325,968391027940376672),(327,1085476372988543078),(330,1783483732595408962),(331,16980115552),(335,77380144857947019230191718),(340,4686035980962551242758),(347,77380144857966262360735788),(349,1765436344710070278),(350,75565981279710531260211255),(351,1085478024403689568),(352,9445818464106941358256),(353,12483739684),(354,954873085051469896),(359,12953542700),(361,31133566534274938283859974),(363,824250548412547173),(365,16912957485),(368,2535524052635555917020898711977990),(380,2535524052635555944046893583187974),(383,311980235037580650697946431494),(395,7084410011900531949695),(401,633899053481513820926045339853),(404,77380476912861037133086816),(406,297273313695555590),(412,108312768168068),(422,9003002018649833939091),(423,106111194054700),(425,119311307055200),(429,141303418986592),(432,1031438677367636101),(434,68725987065888),(437,954875284611965060),(442,309514329593181919065613058052),(443,490949539156009030),(445,14362935495),(446,9076870068534930358374),(449,6778363929),(451,8892285521561193054304),(454,15302344729),(457,77380144830940816575168608),(460,563003834994483255),(464,941360630995689542),(465,8892321545959897243744),(467,1837526928123854914),(470,1769972933713297474),(471,262472306053458114634186244126),(474,16980123692),(475,32947139744651717296799788),(477,262470491963644309505084358662),(480,240),(482,6509764630),(483,9445818463005348462636),(485,132506789159014),(492,74356870965626973914816608),(499,74357018553099709329178777),(503,16980074540),(504,2535541380773754550894716847783942),(506,130307496837164),(508,1085496715362746412),(512,1085478021853487244),(517,69825565704251),(520,132505178546272),(521,633898146676459623464479490092),(523,132505178087520),(524,941364485729419361),(528,68725584338964),(530,9003002018100078084192),(532,105563384447030),(543,563005483187994630),(554,12913288357932669026327),(556,4686036001306335256631),(560,9335160512713541959782),(570,119311441764448),(573,119311441666144),(574,119311441272928),(579,119310501748832),(580,977398781111894113),(589,131953946157188),(595,563009333223923737),(596,9003002018649834406021),(602,3006729),(603,77379222417164391754752096),(604,122610379268192),(606,8892303531561588949088),(617,121510733455456),(621,1966272),(624,995415378645057633),(625,1135028616763637857),(629,8892393620597372223599),(639,122610245099616),(640,9445723876418527690848),(641,9445732885817342951520),(643,9445732885816805687392),(644,8191345279406278180960),(647,1004422578033639521),(656,17282053276050488806794379043757146116),(657,9003096601385545547820),(658,132506520682540),(660,309522188311985688956211609604),(662,563005483188150278),(663,16577388646),(665,116558433542168),(669,963886881375977558),(671,9445818463005349118048),(673,17282053276051395648796103996287942660),(676,1076416942367760457),(690,8389435437),(691,9076798001594171441305),(695,139104396091436),(697,9445818464105330507878),(701,1062977070777794724),(704,563000536660983814),(706,495452590168531017),(711,1062975420436652134),(712,1099008066819752038),(714,16175145062),(715,16577650790),(717,132507192090726),(719,132507057872940),(728,37782510828580774588293126),(729,1031441426146426982),(730,1807988108997664309254),(737,8818588599115484266632),(739,61030076661810),(743,4538362960727824130103),(745,204819),(747,7896071211305891586112),(762,77380144785897674012991584),(763,128657491853511),(767,132507057823788),(772,116561655931021),(774,9298240007368015970349),(780,8389492833),(782,8892389116997207900262),(783,1648386740300103726),(787,134706349072486),(798,1058471817587605548),(833,633898146602654573393074331680),(839,1085497816954929196),(845,8560320691627646812204),(848,481919248948936746),(858,8191322759758202986592),(861,68726725189652),(866,262470491963567748312358699024),(867,262470491963644302907209203716),(868,1085493418573504556),(874,9003069581441411350572),(879,9445818464107208949804),(891,32039854998554296940249104),(893,8560081973354974461996),(899,139104396026076),(900,132506923229286),(901,15905824865),(902,247607956756579826726766428164),(903,72846340952480183121256612),(904,14499438098204019703812),(907,132504104607902),(908,14794586003383372529668),(911,15089733908562725355524),(915,77380144857966262831267884),(916,1099010816002007204),(921,37782510936667714729746438),(924,1085496717242605670),(927,4686036000205414293510),(929,77380144785897670455730272),(939,563006585048506404),(940,3350833),(942,8389492821),(949,1153060609002873052),(952,106114550341728),(979,9076829499850306502758),(981,1024091),(985,864780198695960640),(991,8191327264458147430550),(995,819744202422255670),(1015,729666712316706840),(1034,16174686366),(1048,495452590436966473),(1049,108314177724548),(1054,125907370434662),(1063,1108016365787439206),(1076,619044377583661507287331586230),(1081,9076883580983482826854),(1095,7933059316282608001171),(1098,1071982619825324134),(1099,571993440922296326),(1101,75566940582470409327886514),(1107,35737819275309),(1117,68725986828313),(1123,9335106465120168443968),(1160,75566866754954021261688934),(1166,391858252256043033),(1168,864796144299327633),(1180,6510092350),(1185,450580),(1186,483364),(1191,696370),(1192,14647012050793696116740),(1211,56631627382820),(1213,53332018757652),(1219,9003002020299303198868),(1221,4161200166),(1226,1139539913710674121),(1227,68726255214637),(1228,69827377799213),(1231,8389402649),(1233,8597119583838905966732),(1234,4686036000755170156603),(1248,9335137994715606622310),(1249,2415992837),(1256,8389361715),(1261,696325),(1262,468414498119122961),(1265,8523849836),(1269,1053962173263970376),(1277,9003096604688644874436),(1286,1044961022799683717),(1288,9003002020299101339717),(1294,1139531116543770772),(1296,3691397127),(1299,752158319288533062),(1311,141304224292990),(1312,50583374045204),(1313,6510092336),(1315,35738087776294),(1319,483353),(1324,60480052568134),(1328,954865383973331028),(1329,16980598910),(1331,463926292795432998),(1332,391847256133091353),(1333,6174711828),(1337,450596),(1339,563003285574426644),(1340,1351735),(1345,3691298838),(1347,8389607521),(1348,8389402683),(1353,105014568083506),(1354,14351864145614343290884),(1355,69827377741886),(1361,8389361684),(1364,8523849820),(1366,9003096601389707141321),(1367,8389361700),(1368,47834460635158),(1369,15905841277),(1370,696375),(1374,8560284664479895593158),(1376,116559306727570),(1378,14832099453),(1379,9076798002144061104275),(1387,1130524467246309524),(1395,14831755284),(1399,1024085),(1402,9076653868811560558742),(1419,1053962173263904832),(1424,1044931881579372553),(1425,1053962173263822902),(1435,8187830322),(1438,141304223744064),(1441,68726255485005),(1445,139104126533676),(1448,102266796236867),(1454,14647169694374115295238),(1459,328780366661976081),(1465,1157550457016320096),(1469,8389304379),(1471,131400163344478),(1472,8523849813),(1479,1022435876964696212),(1491,4990007617582793082266799927664660),(1494,53330676473887),(1502,68725181620269),(1503,53332152868889),(1507,4058752127208035762198),(1512,51682885673030),(1513,819742003801809045),(1518,6778445869),(1520,1351829),(1527,554002134774620228),(1531,8389402715),(1532,1031449121452834983),(1536,391851654649405465),(1537,3800421132487614578713),(1542,8389484589),(1549,68726456885293),(1552,9335115478367811158212),(1557,8389484645),(1558,19),(1560,14647012056841010069508),(1565,8523849825),(1566,14228324373),(1572,1053968221517553861),(1575,68725986951200),(1586,9445872513899808121045),(1593,1053962173935091798),(1611,563017030409355309),(1612,463924643527991334),(1620,294937),(1624,121510263521344),(1629,69823350890534),(1630,59380540940333),(1633,563005484933226569),(1639,619044377030187124733630783666),(1643,1053967671761666148),(1644,1053962173263577112),(1647,38387232159450402956763158),(1651,941309501624598596),(1652,9335106465120168116248),(1653,79792941346134117385961476),(1658,117661972045910),(1661,138552693219425),(1662,3837386685926861209608),(1672,53332153114644),(1675,1085486270942593169),(1678,60480119693379),(1680,7859177755599434850368),(1681,3837283095438648811537),(1686,8191327264457341788313),(1688,138546988474418),(1689,1220663),(1691,1031424381300129846),(1695,436899744678412305),(1700,163859),(1702,696339),(1705,138548733771830),(1706,125357748199527),(1714,51133398310982),(1720,896319142197739652),(1721,391847256401567769),(1727,125354594041910),(1728,75566940623005555088785586),(1737,1135007169977688089),(1739,138550679928852),(1746,5192893615759615162255549243400368),(1748,450585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475663 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98452184031a45 0x118c2138a7316ba 0xac442082eb0542 0x1f740e38a6706e6) (w 0x11403f855d113a 0x168c2a382370702 0x71e008880280ff 0x8ec696407f80fe)) (q (w 0x54c0a341e388fa 0x7a60fa8087036e 0x11141b48833199d 0x82c0ec82408413) (w 0x66c1ad80a88417 0x15941fc88448153 0x66e43087ad0e7e 0x17c4004859502c1))) (q (q (w 0x21c40cd8877002a 0x209a10dc59b077e 0x20442388970e12 0x1ec44d287a88103) (w 0x166c4cc81330102 0x52c040c9e30bb6 0x86c02c8011017e 0x1c2441441338e72)) (q (w 0x21b443b80150002 0x643881330336 0x1f4444887090291 0x600080590102) (w 0x2064c581a1063d 0x313a099c3f11485 0x4cc0c98325013a 0x202099c7d11122)))) (q (q (q (w 0x4cc18f83210132 0xeea04cc7d1175a 0x1a540c38179177a 0x1afc05c88a70d2e) (w 0x139c13e40b9899e 0x4ce16f8465178e 0x192c160841703d1 0x5447f4149810e)) (q (w 0x5e63548c648297 0xb44159838d0ff9 0x64e1068240830f 0x23c17182e50b69) (w 0x16f420c8321064a 0x81413186450c92 0x5e436884df19ae 0xfbc42b88ff1696))) (q (q (w 0x1adc02c8a630fa2 0x52c017867f0316 0x23fa047c18710e2 0x29ca047c08f0012) (w 0xc941968943006e 0x61c5218870806f 0x30b40e8419b8296 0x33c06e806a8343)) (q (w 0xcb44a18a7305d6 0x66c12781a080d7 0x21c40a588910fa2 0x1ff46bf808f030e) (w 0x23e0c388710022 0x3ee44887d101f5 0x9b42ca82390291 0x1f4444b88708293))))) (q (q (q (q (w 0x41c145414b9122 0x61e11d817c820f 0x1854043858511d1 0x91412084e702d6) (w 0x9c080870c8337 0xdcc5398943185a 0x77c0fa88e91aaa 0x74c45780fb0336)) (q (w 0x240447f821710ae 0x3ee44887d1011e 0x18c050813d0979 0x23fc07d8101878e) (w 0x23741a9808f1202 0x3ee00887fd156a 0x1f4407d806b006d 0x28428140379122))) (q (q (w 0xde5b980368143 0x35407dc2b30ff9 0x20ec01b894310e2 0x4415887fc806f) (w 0x21c20cdc037027b 0xde01b819b055a 0x52a0cdcda90ff9 0x66c41d80370566)) (q (w 0x4f609e814b9076 0x215c14c82e1059d 0x134425f827704f2 0x3545548c2d0526) (w 0x4f443882b10ffa 0x23c48088910fa2 0x1bda01bc14b006e 0xb040f4413d87a6)))) (q (q (q (w 0x52e0fe83cb053e 0xa441ba819d0d85 0x194c34a80dd07fe 0x30b435f8aa30a3e) (w 0x66e0c584c917ee 0x23c48080991075 0x20ec2d88871006e 0x1f44448808f1202)) (q (w 0x1ff41588871006e 0x3ea04cc8710022 0xdc0478901133e 0x8c404640378132) (w 0x7bc194408f8492 0x3ee0e982108133 0x61a05bc0b71005 0x12e40c4408b8116))) (q (q (w 0x6920c3c2050476 0x29a0c4c1e5040a 0x3640f784d301ee 0x10ac23a85f50312) (w 0x325a053c16b0516 0x3de2f2834717de 0x3c347816d0a05 0x104a0d0c727033b)) (q (w 0x11b4347810d020a 0x77c0d2867103de 0x4160c4847d02d6 0x187a086c4d11685) (w 0x16c6a441d18b96 0x7243d58c2b0d8e 0x436086843f0382 0xf020f4c0870dbd)))))) (q (q (q (q (q (w 0x21840864211833e 0x8a601b821b8f5a 0x133c07b4237804a 0x694047824481ef) (w 0x23e0b581df03a6 0x9ba0d2cbdd006d 0x104404382498116 0x1b7c04c868e849b)) (q (w 0x22d42d48167035e 0x10440ce853e835f 0x6bc0cec263090e 0x14457788ef0782) (w 0x9ec2ed83c6835f 0x133c66186c30782 0x93e0288067016e 0x30ac07081c10d8d))) (q (q (w 0x12ec2658d4d13b6 0x19c3ce87ed0b02 0x8440d7824e81c3 0x1044050853e835f) (w 0x6660cc87428143 0x20bc3dc82171095 0x66404784cf1986 0x1441e082630142)) (q (w 0x844158847d02d6 0x1140f14217835e 0x6641038087011a 0x5ac1e0819d020a) (w 0x6bc10b821108fa 0x2da0d7c037046e 0x19c01b81af01c2 0x15ca070c23700a2)))) (q (q (q (w 0x12404341af810e 0x104404582bf04de 0x85e208824883c7 0x2e207bc5a901ed) (w 0x3dc41787b910f6 0xac41e0819f03c6 0x93205cc237006e 0xac40ae41e3833e)) (q (w 0x2e601b80b902bb 0x5f2124c9971095 0x23c12480a104b6 0x3dc1e0819f0332) (w 0x2e423e816b006e 0x384028803702ba 0x2dc2f2875c811f 0xdc02880e100ce))) (q (q (w 0x19e0ed8237011e 0x165443982c11b01 0x23e19481f5010e 0x28644487c90a59) (w 0x2cdc2e789dd0101 0x434199833110f6 0xa6c2d1803f01f2 0x19dc047408184ea)) (q (w 0xf8409f81530cc2 0x7a40438595035e 0xdec050808103ea 0x402040c3c104c6) (w 0x2642fb408f86a6 0x89c0c485f5008a 0xf04047808102d6 0x8dc0338353006e))))) (q (q (q (q (w 0x12e40d040818422 0x1974335823b089e 0x2660cf8241047a 0x8c404684170341) (w 0x67c0e980990466 0x187c0e886a08133 0xa3c2a381e11062 0x21740b88a4703ba)) (q (w 0x33c38f87950132 0x7040e482930196 0x23bc1bd816714e6 0x22741e082750536) (w 0x21a04cc8b50fba 0x2641138105008a 0x2041e0819f033a 0x19c1a98237006e))) (q (q (w 0x21ea040c03717ba 0xc00283310a86 0x151c021810d0666 0xca459140038b46) (w 0xf842cf815303da 0x21c2ca81af051e 0x98c1bd800303d2 0x1e940864003833e)) (q (w 0xc08380bb000b 0xdc1e0819f011e 0xe0408d5300ce 0x21c10b82b1105d) (w 0x71460d87570b52 0xc6a983c1033e 0xda001c0370102 0x1e743f68067821a)))) (q (q (q (w 0xe00188030103 0x23e3ce87ed0219 0x76c11b80110005 0x26610381728007) (w 0x1f9a050c3270005 0x32f40a440b997ba 0x27aa05dc2cf0bca 0x9940368c7302ce)) (q (w 0x61c393864d0402 0x8e42808d170122 0x8ec0a4804904da 0x268a036c41702da) (w 0x386393864b0446 0xe343fc81670fe1 0x1a402e40f7806e 0x105c03680e101ee))) (q (q (w 0x9b411c8037011a 0xc0a480490566 0xa84232405d8476 0x1fc4076837314ce) (w 0x2641c687f90fce 0x8c273805d040e 0x52401b826d0566 0x3c283405d8006)) (q (w 0x8f407b853f0822 0x9b411c82b300ba 0x2ad40a2400f8006 0x11a423d8119071a) (w 0x19c430a8a5906e2 0x5ac0d68245047a 0x524007845703be 0x2ec01186990566))))))) (q (q (q (q (q (q (w 0xcac0018239006e 0x2ec16d400f8006 0xc1e080a1001e 0x3e00182ad006e) (w 0xf0202ec1df0305 0x36a440140698292 0x210400182b300db 0x76c00182ad001e)) (q (w 0x23402f80aa8007 0x231c10280fa801f 0x21c0aa405f8346 0x2ae0ec80608143) (w 0xa205dc1f502dd 0x22604380bb0112 0x21dc43087ad0355 0xdc10d887681c3))) (q (q (w 0x3de0af86c481db 0x28845d68d3f0b69 0x62c1928939045a 0x94a07cc4c913a2) (w 0xe9c086875900ea 0x1d4158882a80eb 0x24e41168bf701f2 0x178c2ee818b064a)) (q (w 0xc01b808f0c32 0x47c0df407581da 0xb7c0b882eb03a6 0x1f74521832d045a) (w 0x7d40c5829b113a 0x171c30f408f810e 0x3f42c6858b08b6 0x16f410181dd1506)))) (q (q (q (w 0x22d43c7873d00c6 0xba403f89510e32 0x6ec0e481c1019e 0x9d45398943065a) (w 0xf04401889d0fba 0x98c04785a30a8e 0x1d44018d530782 0x440768003006e)) (q (w 0x77c287407581da 0x20c4908241047a 0x81415b86490832 0x5e436884df118e) (w 0x1dc028867f07de 0x15bc12f8a630536 0x10a403fcb3d0782 0xc03f80748107))) (q (q (w 0x185416b82aa80ff 0xa0c0ff80fb01d6 0x20a40ec838d078a 0x168c04187eb00fe) (w 0xf0459e856f03d2 0x1fe03a8003006e 0xc84192804302fd 0xfbc36880230966)) (q (w 0x62c01785a30cfe 0x15bc0fb81e90a8e 0x1d4531807f0782 0x57203ac003006e) (w 0x10c169407f8aca 0xb7c32b80bb0b46 0x7dc53180f103f6 0xbc21b803700ea))))) (q (q (q (q (w 0x71a041c3c10006 0xdc041807f0aca 0x83c122407f80ea 0x23e2f286188107) (w 0x10a401b8bdd00e9 0xe0c3f540ed80fe 0x1fc01b807501da 0x20ba03fc2b300eb)) (q (w 0x2e2076c7f11b52 0x1fc01b83830156 0xb601683c080ff 0x20bc3dc887b0199) (w 0x1c5c0a587f1116a 0x7d40a3820b045e 0xa4205cc08703fa 0x74c0c940f18282))) (q (q (w 0x71404780f081f3 0x1fc03a8003006e 0x1fc1da807480ff 0x23c1598802811f) (w 0x1fc03a81a900ea 0x3c61038644811f 0x1fc1678a890045 0x23c01b800300ea)) (q (w 0x7bc10982448007 0x694214407583be 0x210203fc00300b2 0x251413a82af00fa) (w 0x1fc01b81c503f6 0x1eb407f80be80fb 0x3fc401407f90c2 0xac047c7dd113a)))) (q (q (q (w 0xdc0e2807d00fe 0xa015c00300b2 0x1f2015c02b1876 0x1f601b80031332) (w 0xac05b8383006d 0xdc001899900fa 0x35c0c280548057 0x1f6121804680ab)) (q (w 0xed207ec3b51081 0x9d411541018056 0x41e01581a8820b 0x9415980151006) (w 0x4661e0800300b2 0xacc08c81070101 0xdc008821a8103 0x20408c8003017e))) (q (q (w 0x47e3d68066820f 0x51608c80810451 0xc2a380430209 0x20a443080370b46) (w 0x52e1588106820b 0x159c3df865d0321 0x4320aac42b06a6 0x139c54b82ed1056)) (q (w 0x1140218ac502aa 0xc01b85470b46 0xdc4158004821b 0x1417681a6800b) (w 0xc1a98693021a 0x11644448896821b 0x151c2d18043000a 0x5ea021c003006e)))))) (q (q (q (q (q (w 0x141768cbb022a 0x4341bd80430b2a 0xf0408c81450006 0x882002c14b020e) (w 0xc5c00788450276 0x189c04f82bd032a 0x134c4c3801315ae 0x46908339162e)) (q (w 0x20a408286fb02b6 0x1044015800304c6 0x12f41af83570b7a 0x80a021c35300c6) (w 0x168c4bb81bb144e 0x88401141058a8e 0x3c27384ab021e 0x27c0ca83170a12))) (q (q (w 0x261c0098ad70c4e 0x38c00085f709a6 0x10c08286fb0672 0xdc41a0835706be) (w 0x16f403182bf097a 0xd4c0a580050822 0xdc1318081020e 0x4641e0802b0006)) (q (w 0x1609888b28003 0x40018039046d 0xac455a80fc801f 0x8a009c02b001e) (w 0xdc01582cf16f6 0xd3a009c013001e 0x3c00980b7149e 0x2e04001400f8056)))) (q (q (q (w 0x54470400f801e 0x19a009c001001e 0x4c47188850f8a 0x23a000c00f0002) (w 0xc000800f9876 0x4001807f0202 0xc61d80f28027 0xac09440238002)) (q (w 0x8a01bc00304ea 0xfba011c02b076a 0xdc42240398056 0x20a408f88770072) (w 0x4a011c0230f5a 0x162009c0230562 0x8e00080031876 0x2d4413a83ef1a61))) (q (q (w 0x4c001882b0056 0xb44423402b8046 0xc4cf889d0816 0x218419b83350002) (w 0xac05a80230026 0x1574000c0230026 0x4e06180008007 0x1040438873026d)) (q (w 0x40fa804b0076 0x7f407c82da8047 0x2015c1f5010e 0x16ec00040378d02) (w 0xee1ae80008073 0x2021c67d0001 0x16e400040598bf6 0x2062ff800080cf))))) (q (q (q (q (w 0x204fc5530001 0x15ec00040b58aaa 0x3ce2bf80008187 0x207cc5790001) (w 0xda400040fd8aee 0x4162ba80008203 0x2083c3630001 0x16dc000410d8bfa)) (q (w 0x4560eb8000821f 0x208cc1cf0001 0x2834000411f8afa 0x4c644d80008253) (w 0x20a2c003076d 0x1dac000414b955a 0x56e3d3800082ab 0x20aec3610001))) (q (q (w 0x964000416787ea 0x5be624800082db 0x20b8cd370001 0x149400041738d92) (w 0x5f636a800082f7 0x2090c1210001 0x16cc000417f9842 0x8600180208307)) (q (w 0x2025c04b0001 0x20f400041878b22 0x64e44a80008323 0x2073c0e70001) (w 0x864000419993f6 0x55e0ab8000833b 0x20d0c70f0001 0xc8c00041a38372)))) (q (q (q (w 0x50e0a18000834b 0x2077c0ef0001 0x118400041a78b1e 0x6ae38380008353) (w 0x20d6c69b0001 0x1c000418d831a 0x6be31e8000800f 0x20dcc9950001)) (q (w 0x79c00041bf83aa 0x2ce05980008383 0x20e2c3930001 0x7c000418f831e) (w 0x71e1428000803f 0x20e4c5230001 0x270400041cf8e52 0x446088800083a3))) (q (q (w 0x2085c10b0001 0x10400040c98192 0x4e609c80008083 0x2001c0030335) (w 0x544000405380a6 0x4d609a800082a3 0x20cdc23f0001 0x2fe400041d58412)) (q (w 0x4e00983c08003 0xdc4f185db030d 0x29cc65487e683af 0x21020eec1d70376) (w 0x79e0ee806d80da 0x41c30641e98566 0xdc0c3811f0b9a 0x75a08fc1f90096)))))))) (q (q (q (q (q (q (q (w 0x4e426d418794f2 0xd3209cc693006e 0x6c40f987c70162 0x66430e859b0202) (w 0x1654020810b1646 0x136c1a9804b006e 0x5c2058c037022e 0x61c09c80b101c6)) (q (w 0x2c60f381e91876 0x21043ee889710ed 0xf02058c1e90162 0x47a09cc0370392) (w 0x2b43f780bd010e 0x2fdc1ba81f90252 0x4e453980cd0386 0x2c40258183007e))) (q (q (w 0x72441f40bd94f2 0x2fdc39940cd806e 0x47c0df80cc823f 0x2f605e87a50fce) (w 0xdea066c10b0781 0x67c01181370312 0xf040258041010e 0xf02011c1f9019a)) (q (w 0x2f4011406780ce 0x226205ec6b70162 0x44430820d028e 0x22242cb8c3b03a6) (w 0xccc1cc891d108e 0x20ac3f68337066a 0x77401140bd817a 0x3bc41440bd817a)))) (q (q (q (w 0x79c07383c081df 0x4de0dd8ca881cf 0x39c09b802d017d 0x59c0d340e783ce) (w 0x4440f780b8826f 0x200c00888771216 0x2e61c081a7026e 0x4fc088821306f5)) (q (w 0x6340a981610052 0x242c0fe80870b2a 0xdc05c81f50096 0x200c008887701ce) (w 0x5244854029817a 0x200c00888770052 0x302014c0e7017a 0x6a401981b30936))) (q (q (w 0x60c088842d143a 0xce01d81a703a2 0xcc1e081f70269 0x39c01481f5017a) (w 0xce15680be8053 0x3f41bd809702dd 0x14bc01b804b034e 0x71c0ad85d51566)) (q (w 0x68c0fc81d70322 0x44052852f03da 0xce01480330052 0xa40198143038d) (w 0x68c04383c08067 0xa60198029012f 0x2c441582751a61 0x29615880288067))))) (q (q (q (q (w 0xacc01440338066 0x2e66b889108163 0xf0205ec70b034d 0xae00980330056) (w 0x4a442780b906f5 0x4fc0148037003e 0x7d404385950096 0x30626d80b983a6)) (q (w 0x68443481050bb1 0x38c56384510426 0x24440ac8215051a 0x54c1bd84790856) (w 0x1654020813f06fa 0xa401b804b010e 0x2f426d804183ea 0x2e448540bd8182))) (q (q (w 0x242c00f80408173 0xa401580bd0172 0xcc01180130066 0x2409a4013814a) (w 0xa400f84db0047 0x33ec009c0130162 0x1dc028401f805a 0x7e00f80130053)) (q (w 0xdd2015c2cf14c1 0xa44013802b185a 0x238c13a8bf70526 0x9e00988850f8a) (w 0x54c0c98a930175 0x21c0fe826d0582 0x49413a83c103f2 0x2102013c01f004e)))) (q (q (q (w 0x4c013883515de 0x2bbc43b4027805a 0x9c009802f00a2 0x6ac0508088804f) (w 0x7d402583c1167a 0xae009802f0286 0x9c01580230781 0x9d4069401f803e)) (q (w 0x21c0cf814c8047 0x8a013c1f50096 0x8e41488610f5a 0x21c0cf81a502a5) (w 0x9e013865f0096 0xd6c1368ab30a7d 0x20d4159804e8057 0x2540498b810026))) (q (q (w 0x5044a7402d8026 0x25401688e310ee 0x1a4028402d8026 0x20d2019cab50026) (w 0x7c019801315de 0x9c0f180d08067 0xf040fc80130292 0x76c016801f0066)) (q (w 0x2bc471401f803e 0xb6156801e804f 0x199414381af01e5 0x1445c088768067) (w 0x76009801d005a 0x7a020c077004d 0x2ac200ec01d012e 0xac400e404b88aa)))))) (q (q (q (q (q (w 0x221407f401d803e 0x14403b802480d3 0xb400e807b0d6e 0x4e00f82b10026) (w 0x19bc33b809f1b01 0x52a00fc669003b 0x232016c66f0cbe 0x49a03dc71701e2)) (q (w 0xab46c940878102 0x2e9a044c10b11c6 0x3694271408d83be 0x8bc5e981ca8127) (w 0x7f404980750426 0x5b41368c3b03be 0xf0401c80b308ee 0x232049c2ad0082))) (q (q (w 0x200c06a8185011e 0x5b425984770856 0x23401088e2811b 0x22743ee84571082) (w 0x8604982ad1006 0x1b0c0dd85db0185 0x267c3f382750522 0xe4156803b0992)) (q (w 0x1fe461e8a76811b 0x840468027133e 0x200c6d4812a8043 0x20c03d40218042) (w 0x8203dc109036e 0x43c0c740218566 0x23606f8d968107 0x20e242803b0105)))) (q (q (q (w 0xaa047c0210199 0x1c5c29f402b8042 0x133c01588e08127 0x192a015caa9011e) (w 0x139c0cb871716fe 0x25e1ad85030a02 0x11a42fb802d0781 0x1d402e867103ca)) (q (w 0x5ac0ef8079036e 0xb6010823908f6 0x17661682f90525 0x1cc2838401043d) (w 0x49c0ae8771021a 0x104404382390132 0x24404940738042 0x2440394075896e))) (q (q (w 0xb40248021024e 0xae01580130782 0xe8c208835b00e9 0xb601084870782) (w 0x2af4054849f09c9 0x121c1d18411021e 0xb601680490042 0xac01080891005)) (q (w 0x4c016802b1216 0x86015808f1216 0x4b40bf8179003d 0x50c021870300b2) (w 0x8401c83c1003f 0x14cc3f3402b8076 0x35402a806e805b 0x1a201cc02b005a))))) (q (q (q (q (w 0x1840c2803d00aa 0xac01c80210d1a 0x34443e280688073 0xe467a81eb01aa) (w 0x43c03d40398056 0x8451f814300b2 0x55c46c403b83be 0x29ac5df8834807b)) (q (w 0x127c1228669007a 0x1242448abd09c2 0x42401d84b3036e 0xf0402c8053021e) (w 0xac06a8a3f0286 0xf600980210072 0x138402484891579 0x14c087803b093e))) (q (q (w 0x50c01e81690782 0xac0108039147e 0x2ac016403b8026 0xac01080390076) (w 0x86159802103b6 0x3a015c1bb039d 0xac0b7400f8566 0x324168801f0586)) (q (w 0x7e02183c100ce 0xfc00f80690fed 0x3e15682b3001e 0x7e05a81cd01f1) (w 0x28a007c077001d 0x3e420c82070002 0x6fc09081ad0c8a 0x99c040803700ce)))) (q (q (q (w 0x3c01383c103fa 0x102000c2ad0042 0xdd2000c001086e 0x30b455187ed01ba) (w 0x1b44cf84c917ee 0xacc1568001007e 0x36a467485328003 0x1f9c5278826804f)) (q (w 0x9b43228205004e 0x164168805300ce 0x400783c1147e 0x48a000c2b3055a) (w 0x843f880d51286 0x8940068070801f 0xab40da824703e2 0x105c1c7804d0406))) (q (q (w 0x19140e2834107fa 0x19c0bd8121037e 0x4c133808106b6 0xf04007800d8b4e) (w 0x22d2007c0130002 0xf0400a8021001a 0xacc007400d8026 0x124c0af83ae801f)) (q (w 0x191430a86d90db6 0x278c60683db0bb6 0xaa2013c6930d7e 0xae3f8887b0f72) (w 0xcc42598ce7012d 0x169c01386bf0666 0x1a4c1ad80210056 0x6400084750026))))))) (q (q (q (q (q (q (w 0x400a806d1702 0xf04033826d055a 0x9b4013402b801e 0xac44488ef00ce) (w 0x41e0835b002a 0x2d9a013c2b3001e 0x170c023402b8302 0xdc08081cf00ca)) (q (w 0x13c062402d8026 0xab43228417005a 0x19c0bd8121037e 0x204000835b0042) (w 0x115c1e0800d04ce 0xa4a006c001004e 0x20bc06a88310cae 0x16a016c0130fce))) (q (q (w 0x29cc4a18d31037a 0x278c2f48c0d04ea 0x185436c84f5005a 0xfc4f185db0c8a) (w 0x541ad80210d26 0x9d466f8a68805b 0x210407a85a706e6 0xab401680b7000a)) (q (w 0x54010806704da 0x172016c0130002 0xb41e0403981aa 0x36159800d004e) (w 0x2842013c02101d9 0x1c9466c8ceb09a6 0xdc1b98711039e 0x1fdc3fc80cb019e)))) (q (q (q (w 0x6ec0e181bd0fda 0x2bbc5398da91286 0x1482016c0130b4e 0xa6432b82790386) (w 0x174c06a83730526 0xb43f3882b106e 0xb600985a7007e 0x2bbc01682270031)) (q (w 0x3c0108045004e 0x3411c8067038a 0x4c1e0826d0002 0x152407d400d855a) (w 0x546cb400f8cae 0x3405b80d50782 0x615982ad0002 0xbfa006c04b17a1))) (q (q (w 0x119404d81e102be 0x6607a8c031802 0xdcc6b980f50265 0x2192010c0130b4e) (w 0xad2013c0010022 0x4443b402d8002 0x4077403b8002 0x10640428046807b)) (q (w 0x5cc08381cf0c8a 0x4840bd81bf04c6 0x4c03380370102 0x21843d6811e8083) (w 0x10400880438002 0x435b80bf04ae 0x33f45908c98808f 0xce42a283d9029e))))) (q (q (q (q (w 0x7c1a0810101f2 0x5ec00381bf04c6 0x169c02280370102 0x4c033810b004e) (w 0x5440d0404b8002 0xf6425484ff17c2 0x10ac35a8475084a 0x42c02280370d1a)) (q (w 0x359401c404d8026 0x12cc026814f06e6 0x1eb44f18aa90bd2 0x9c025806710c2) (w 0x4400080130216 0x405f8047005a 0xec03f8014804f 0x4400080bf004e))) (q (q (w 0x6aa013c001017e 0x36c577803b15ce 0x405f802700a2 0x32443a40278782) (w 0x9a4322402d8002 0x21dc4cf819f044e 0x219406c8545005a 0x6b40be80f9008a)) (q (w 0x1fac013803702e6 0x98c0df80670102 0xb6000801310ea 0x25ec22084cf0049) (w 0xd04016805101ae 0x443a87eb02f6 0x66c0198130805b 0x76446381d5013e)))) (q (q (q (w 0x50c01e815502f2 0xf2019c0010102 0x21dc59e815500be 0x1fac00088750086) (w 0xe60008027005a 0x169c3d680210031 0x66000801306e6 0x293c149800f1089)) (q (w 0x20a4000801301aa 0x2194113886d0032 0xe40cf810b008a 0x443a87eb004e) (w 0x4014800f8026 0x9cc0ec8af48033 0x58c6d4894f1052 0x205411d81650a0e))) (q (q (w 0x9c0cf87eb00a2 0x860008cb10822 0x8432685db094d 0x133c013819f0fd6) (w 0x4208810f00a2 0x163411a82ba8043 0x46c1c281770b12 0xeb423980eb023a)) (q (w 0x17a42f0841d0caa 0xac2208421087a 0x14ec35d81df02d6 0xb1402285a71482) (w 0x9406b84cf0042 0xb400780510032 0x1fac3d68861004e 0x3e000801310ea)))))) (q (q (q (q (q (w 0xad200cc03b1005 0x482010c0010096 0x136a012c17b0742 0x1fb400187f102e6) (w 0x400788bb0f3a 0x3c0a1801a8057 0x136a00dc02b0032 0x86000801b0042)) (q (w 0x169c3fc83730049 0x42c0cf87f1014e 0x8400d802709b6 0x4f200dc0010026) (w 0x147c30c869504a2 0xc5438bf7064a 0x132445d87ed0f3a 0xe007801b0316))) (q (q (w 0x582010c011001d 0x137c67482050372 0x19c0fb80590356 0x84000802709b6) (w 0x2da001c0030032 0xe001800f0022 0x2a8c36180dd0a51 0x30c2008cc2d0d7e)) (q (w 0x134402e829501ba 0x30b43d58c0d0022 0x843f6879d0033 0x2da001c01b0006) (w 0x14400b802f15de 0xe000800f0006 0x175c1bb400f8226 0x1a5409d8145111e)))) (q (q (q (w 0x2a2454386c3108a 0x1ecc33b84910992 0x7c08080f9162e 0x5ec0df81ad02fa) (w 0x19c43080370102 0x4c0ce88650b4e 0x4200bc0030002 0x21843d680170992)) (q (w 0x20c2008c0010782 0xe242a283fd09d6 0x5ec0df834101f2 0x169c040806704c6) (w 0x3da00bc01306e6 0x8b430c836507a6 0xc9428f8695013a 0x62c5fb8a871272))) (q (q (w 0x270a00dc0110992 0x3c1c58ceb0386 0xa4410e8618801f 0x6c5438a430ca6) (w 0x10401940118022 0x400888770012 0x23bc23c83e68037 0x3e4083801d002e)) (q (w 0x19c003817b037e 0x440b38037116a 0x426d8083008a 0x482003c0130006) (w 0x24259851f07fa 0x6c0c580070356 0xf2003c00109b6 0xc00888770562))))) (q (q (q (q (w 0x1ac6a940178002 0x443ee889d1486 0x1e0018007002e 0x62c03386830649) (w 0x1640d580090966 0x426d8017000e 0x6840b78b8e800f 0xdc08b8353039e)) (q (w 0x136c0338003000e 0x2abc6a940098002 0x92c22784b314e6 0x240dd8119022a) (w 0xc003803706a6 0x260008007052e 0xa642ed81bb01f1 0xdc14986530d7a))) (q (q (w 0x38c07281510196 0x4600180670012 0x32c00882b11b2d 0x1c14b80030012) (w 0x402840078002 0xbc0704009800e 0x460048001000e 0x15c01880c70405)) (q (w 0x5e0018013037e 0xdac11283bf00f9 0x6e00380130c12 0x119c04a8cb10a11) (w 0x7040248195025e 0x6c0318487057e 0xe1c0908647033e 0x5ec00880170672)))) (q (q (q (w 0x20403381bf04c6 0xc00080070782 0x241e081750026 0x5e15880028023) (w 0x5ac02440118022 0x104424382bf0a06 0x6e0018013033e 0x2400080230021)) (q (w 0x187a00ec00110ee 0x3474453800f096a 0xecc43d882b0b4e 0x25400c83330662) (w 0x660038013007e 0x24429f401f811a 0x67c045801b102a 0xf0400f801b8006))) (q (q (w 0x7e0038009012a 0x1c008801d005e 0x52008c0030562 0xf0400880158052) (w 0x3a2008c0070002 0x76003817b006a 0x44148d330021 0xf02010c0030562)) (q (w 0xbc00f8011003a 0x7600b80070042 0x2b0401a80670185 0x4400e805901d2) (w 0x22008c0070782 0x76000887715de 0x48200fc0070129 0x86003817b070e))))))))) (q (q (q (w 0xc23e81df0205 0x7c0cf80208007 0xbc008800b0782 0x30a005c007003a) (w 0x341a084910222 0x1c44391877f001e 0x6ec0de81c3152a 0x9d42d383730522)) (q (w 0x2274420800511de 0x11400c803f0006 0x2b41e080670036 0x1c0098009012a) (w 0x7401780110016 0xf02001c017000e 0x1c0008003002a 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h84 h92 h94
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475663 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3956 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 (R u84 Z1016 84) 92),Z2026,Z2793⟩,⟨⟨(R u71 Z319 71),Z4082,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1251 57),Z2260,(R u121 Z2980 121)⟩,⟨⟨Z520,Z4156,Z520,Z520⟩,Z1579,Z2411,Z3304⟩,⟨(R u14 Z769 14),Z1818,Z2593,Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4013 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 Z1110 94),(R u57 Z2070 57),Z2833⟩,⟨⟨(R u71 Z366 71),Z4101,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1358,(R u101 Z2307 101),(R u57 Z3123 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2462,Z3328⟩,⟨(R Z808 u78 78),Z1868,Z2647,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1169 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2903⟩,⟨⟨(R u65 Z421 65),Z4118,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1472 u30 30) u157 157),Z2341,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u14 Z653 14),Z1712,Z2486,Z3443⟩,⟨(R u26 Z873 26),(R u101 Z1895 101),(R u37 Z2703 37),Z3919⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4065,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1220 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2932 121)⟩,⟨⟨(R u26 Z460 26),(R Z4136 u56 56),(R u26 Z460 26),(R u26 Z460 26)⟩,Z1554,(R Z2377 u78 78),Z3254⟩,⟨(R u71 Z733 71),Z1754,Z2547,Z3635⟩,⟨Z935,(R u101 Z1934 101),Z2762,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1046 u5 5),(R Z2036 u56 56),Z2797⟩,⟨⟨(R u71 Z328 71),Z4087,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1279 121),(R Z2272 u124 124),(R u121 Z3039 121)⟩,⟨⟨Z535,Z4161,Z535,Z535⟩,Z1589,Z2418,(R Z3313 u124 124)⟩,⟨(R u14 Z773 14),(R (R Z1839 u44 44) u164 164),(R (R Z2615 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4035,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1132 7),Z2086,Z2841⟩,⟨⟨(R u71 Z370 71),Z4105,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨(R u92 Z584 92),(R u94 Z1634 94),Z2466,Z3359⟩,⟨(R u1 Z819 1),(R u37 Z1874 37),(R u60 Z2661 60),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),Z2158,Z2909⟩,⟨⟨Z436,Z4122,Z436,Z436⟩,(R u94 Z1478 94),(R u14 Z2345 14),(R u94 Z3193 94)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1727,(R u57 Z2493 57),Z3500⟩,⟨(R u26 Z884 26),(R u101 Z1901 101),(R u37 Z2714 37),Z3923⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4069,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1224,Z2217,(R u121 Z2936 121)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4141,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1558,Z2383,Z3258⟩,⟨(R u71 Z742 71),Z1758,(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨(R u84 Z947 84),(R u101 Z1939 101),Z2773,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1070 u69 69),Z2054,Z2803⟩,⟨⟨(R u7 Z337 7),Z4091,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2276,Z3105⟩,⟨Z545,Z1597,Z2432,Z3319⟩,⟨Z777,Z1845,Z2626,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1145 7),(R u121 Z2102 121),Z2855⟩,⟨⟨(R u1 Z392 1),Z4109,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 (R u84 Z1428 84) 92),Z2325,(R u121 Z3144 121)⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),Z2472,Z3384⟩,⟨(R u65 Z840 65),(R u37 Z1882 37),Z2679,Z3911⟩⟩,⟨⟨⟨Z159,Z4056,Z159,Z159⟩,Z1196,Z2167,(R u57 Z2924 57)⟩,⟨⟨(R u14 Z447 14),Z4128,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u94 Z1530 94),(R u14 Z2349 14),Z3205⟩,⟨(R u7 Z710 7),Z1734,(R u121 Z2516 121),Z3524⟩,⟨Z897,(R u37 Z1907 37),(R u101 Z2734 101),Z3927⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4073,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1228,Z2221,(R u121 Z2940 121)⟩,⟨⟨Z499,Z4146,Z499,Z499⟩,Z1563,Z2389,Z3262⟩,⟨(R u71 Z749 71),Z1765,(R (R Z2567 u58 58) u178 178),Z3689⟩,⟨Z969,(R u37 (R u7 Z1973 7) 37),Z2781,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4009,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1083,Z2059,Z2821⟩,⟨⟨(R u7 Z342 7),(R Z4095 u56 56),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),(R u57 Z3112 57)⟩,⟨(R (R Z567 u28 28) u140 140),Z1606,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3323⟩,⟨Z802,Z1859,Z2643,Z3866⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,(R u71 Z1158 71),Z2124,Z2889⟩,⟨⟨(R u1 Z402 1),Z4114,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1468 u30 30) u157 157),(R u14 Z2333 14),Z3166⟩,⟨Z641,(R u101 (R u65 Z1692 65) 101),Z2482,Z3390⟩,⟨Z859,(R u101 Z1889 101),(R u84 Z2686 84),Z3915⟩⟩,⟨⟨⟨Z182,Z4060,Z182,Z182⟩,(R u84 Z1213 84),Z2183,(R u57 Z2928 57)⟩,⟨⟨(R u26 Z454 26),Z4132,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u94 (R Z1550 u78 78) 94),Z2366,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z719 7),Z1750,(R u121 Z2529 121),Z3551⟩,⟨Z909,(R u37 Z1911 37),Z2748,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4078,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2253,(R u121 Z2944 121)⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,Z1571,Z2404,Z3294⟩,⟨(R u14 Z761 14),Z1799,Z2589,Z3701⟩,⟨(R u92 (R u84 Z1005 84) 92),(R u101 (R u71 Z1999 71) 101),Z2788,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3958,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z1019 84),Z2029,Z2794⟩,⟨⟨(R u71 Z320 71),Z4083,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1274 121),Z2262,(R u121 Z3036 121)⟩,⟨⟨Z523,Z4157,Z523,Z523⟩,Z1583,Z2412,Z3305⟩,⟨(R u14 Z770 14),Z1819,Z2594,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4015,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u94 Z1122 94),(R u57 Z2074 57),Z2834⟩,⟨⟨(R u71 Z367 71),Z4102,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2310 101),(R u57 Z3124 57)⟩,⟨Z573,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2463,Z3351⟩,⟨Z811,Z1869,(R u60 Z2649 60),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4049,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1171 71),Z2145,Z2906⟩,⟨⟨(R u65 Z422 65),Z4119,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u94 Z1474 94),(R u14 Z2342 14),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z665 14),Z1723,Z2487,Z3445⟩,⟨(R u26 Z881 26),(R u101 Z1896 101),(R u37 Z2706 37),Z3920⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4066,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1221 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨⟨Z470,Z4138,Z470,Z470⟩,Z1555,(R Z2379 u78 78),Z3255⟩,⟨(R u71 Z736 71),Z1755,Z2548,Z3644⟩,⟨(R Z938 u20 20),(R u101 Z1936 101),Z2770,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1054,Z2048,Z2798⟩,⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1280 121),(R Z2273 u124 124),(R u121 Z3040 121)⟩,⟨⟨Z538,(R Z4163 u56 56),Z538,Z538⟩,Z1592,Z2420,(R Z3315 u124 124)⟩,⟨(R u14 Z774 14),(R (R Z1842 u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),(R u121 Z2093 121),Z2843⟩,⟨⟨Z386,Z4106,Z386,Z386⟩,Z1393,(R u101 Z2317 101),(R u121 Z3138 121)⟩,⟨(R u92 Z589 92),(R u94 (R u92 Z1644 92) 94),Z2468,Z3372⟩,⟨(R u1 Z821 1),(R u37 Z1876 37),Z2674,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4053,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1177,Z2164,Z2910⟩,⟨⟨Z440,Z4123,Z440,Z440⟩,(R u94 Z1481 94),Z2346,(R u94 Z3199 94)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1728,(R u57 Z2497 57),Z3501⟩,⟨(R Z887 u20 20),(R u101 (R Z1904 u69 69) 101),(R u37 Z2716 37),Z3924⟩⟩,⟨⟨⟨Z285,Z4070,Z285,Z285⟩,(R u84 Z1225 84),Z2218,(R u121 Z2937 121)⟩,⟨⟨Z493,Z4142,Z493,Z493⟩,Z1559,Z2385,Z3259⟩,⟨(R u71 Z745 71),Z1760,(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨(R u84 Z950 84),Z1958,(R Z2776 u56 56),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1072 u69 69),Z2055,Z2804⟩,⟨⟨(R u7 Z339 7),Z4092,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2278 37),(R u57 Z3106 57)⟩,⟨Z546,Z1598,Z2434,Z3320⟩,⟨Z778,Z1848,Z2639,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1146 7),(R u121 Z2106 121),Z2858⟩,⟨⟨(R u1 Z395 1),(R Z4110 u56 56),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u92 (R u84 Z1437 84) 92),Z2329,(R u121 Z3149 121)⟩,⟨(R Z625 u5 5),(R u37 (R u1 Z1672 1) 37),Z2475,Z3385⟩,⟨(R u65 Z845 65),(R u37 Z1883 37),(R u84 Z2680 84),Z3912⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4057,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1205 u20 20) u56 56),Z2168,(R u57 Z2925 57)⟩,⟨⟨(R u26 Z450 26),Z4129,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u94 Z1535 94),Z2356,Z3211⟩,⟨(R u7 Z713 7),Z1735,(R u121 Z2519 121),Z3545⟩,⟨(R u84 Z902 84),(R u37 Z1908 37),(R u101 Z2736 101),Z3928⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4074,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1235,Z2222,(R u121 Z2941 121)⟩,⟨⟨Z500,Z4147,Z500,Z500⟩,Z1566,Z2392,Z3263⟩,⟨(R u71 Z751 71),Z1773,Z2573,Z3691⟩,⟨(R u84 Z997 84),(R u37 (R u7 Z1974 7) 37),Z2783,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1088,Z2061,Z2824⟩,⟨⟨(R u7 Z343 7),(R Z4096 u56 56),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1341,(R u37 Z2287 37),(R u57 Z3116 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1614,(R (R Z2459 u64 64) u176 176),Z3324⟩,⟨Z803,Z1865,Z2644,Z3868⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u71 Z1163 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2891⟩,⟨⟨(R u1 Z405 1),Z4115,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R Z1469 u30 30) u157 157),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z644,(R u101 (R u65 Z1698 65) 101),Z2483,Z3424⟩,⟨Z864,(R u101 Z1890 101),(R u84 Z2689 84),Z3916⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4061 u56 56),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1215 84),Z2185,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u26 Z456 26),Z4133,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u94 (R (R Z1551 u78 78) u90 90) 94),Z2367,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z722 7),Z1751,(R u121 Z2532 121),Z3610⟩,⟨(R Z915 u90 90),(R u37 Z1913 37),Z2753,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4079,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 (R u26 Z1245 26) 57),Z2254,(R u121 Z2945 121)⟩,⟨⟨Z514,Z4152,Z514,Z514⟩,Z1572,Z2406,Z3298⟩,⟨Z764,Z1813,Z2590,Z3706⟩,⟨(R u84 Z1006 84),(R u101 (R u71 Z2000 71) 101),Z2790,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3959,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1023,(R Z2034 u56 56),Z2795⟩,⟨⟨(R u71 Z321 71),Z4085,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1276 121),Z2264,(R u121 Z3037 121)⟩,⟨⟨Z526,(R Z4158 u56 56),Z526,Z526⟩,Z1586,Z2414,Z3306⟩,⟨(R u14 Z771 14),Z1822,Z2607,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1125,(R u57 Z2076 57),Z2837⟩,⟨⟨(R u71 Z368 71),Z4103,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2311 101),(R u121 Z3132 121)⟩,⟨(R u92 Z580 92),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2464,Z3352⟩,⟨(R u1 Z814 1),Z1870,Z2650,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4050,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1172 71),Z2148,Z2907⟩,⟨⟨(R u65 Z424 65),Z4120,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u94 Z1475 94),Z2343,(R u94 Z3188 94)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1724,Z2488,Z3446⟩,⟨(R u26 Z882 26),(R u101 Z1898 101),(R u37 Z2708 37),Z3921⟩⟩,⟨⟨⟨Z189,Z4067,Z189,Z189⟩,Z1222,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨⟨Z481,Z4139,Z481,Z481⟩,Z1556,(R Z2380 u78 78),Z3256⟩,⟨(R u71 Z739 71),Z1756,Z2551,Z3645⟩,⟨(R Z940 u20 20),(R u101 Z1937 101),Z2771,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1058,Z2051,Z2799⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4089,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1282 u90 90),(R Z2274 u124 124),(R u121 Z3041 121)⟩,⟨⟨Z540,(R Z4164 u56 56),Z540,Z540⟩,Z1594,Z2427,Z3317⟩,⟨Z775,(R (R Z1843 u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1137 7),(R u121 Z2096 121),Z2847⟩,⟨⟨Z387,Z4107,Z387,Z387⟩,(R u92 (R u84 Z1425 84) 92),(R u101 Z2320 101),(R u121 Z3142 121)⟩,⟨(R u92 Z592 92),(R u94 Z1647 94),Z2470,Z3373⟩,⟨(R u1 Z823 1),(R u37 Z1879 37),Z2676,Z3909⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,Z1182,Z2165,Z2911⟩,⟨⟨(R u26 Z443 26),(R Z4124 u56 56),(R u26 Z443 26),(R u26 Z443 26)⟩,Z1499,(R u14 Z2347 14),(R u94 Z3200 94)⟩,⟨Z705,Z1729,(R u57 Z2499 57),Z3505⟩,⟨(R u84 Z891 84),Z1905,(R u101 Z2729 101),Z3925⟩⟩,⟨⟨⟨Z289,Z4071,Z289,Z289⟩,(R u84 Z1226 84),Z2219,(R u121 Z2938 121)⟩,⟨⟨Z496,(R Z4143 u56 56),Z496,Z496⟩,Z1560,Z2386,Z3260⟩,⟨(R u71 Z746 71),Z1761,(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨(R u84 Z952 84),(R u37 (R u7 Z1962 7) 37),(R Z2777 u56 56),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2056,Z2806⟩,⟨⟨(R u7 Z340 7),Z4093,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u37 Z2281 37),(R u57 Z3110 57)⟩,⟨Z547,Z1600,Z2435,Z3321⟩,⟨Z791,Z1851,Z2641,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1148 7),(R u121 Z2109 121),Z2886⟩,⟨⟨(R u1 Z396 1),Z4112,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R u92 (R Z1443 u90 90) 92) u124 124),Z2330,(R u121 Z3150 121)⟩,⟨Z637,(R u37 (R u1 Z1677 1) 37),Z2476,Z3386⟩,⟨(R u65 Z849 65),(R u37 Z1885 37),(R u84 Z2683 84),Z3913⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4058,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1209 84),Z2169,(R u57 Z2926 57)⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4130,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,(R u94 Z1541 94),Z2358,Z3226⟩,⟨(R u7 Z714 7),Z1737,(R u121 Z2523 121),Z3547⟩,⟨(R u84 Z903 84),(R u37 Z1909 37),(R u101 Z2740 101),Z3929⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4075 u56 56),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2250,(R u121 Z2942 121)⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,Z1568,Z2394,Z3292⟩,⟨Z758,Z1787,Z2586,Z3694⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u101 (R u71 Z1988 71) 101),Z2784,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4011,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1089,Z2064,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z344 7),Z4099,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1353,(R u37 Z2291 37),(R u57 Z3117 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3325⟩,⟨Z804,Z1866,Z2645,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4045,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1165 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2892⟩,⟨⟨(R u65 Z415 65),Z4116,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1470 u30 30) u157 157),(R u14 Z2336 14),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z646 u69 69) u78 78),(R u101 (R u65 Z1703 65) 101),Z2484,Z3427⟩,⟨(R u26 Z869 26),(R u101 Z1891 101),(R u84 Z2692 84),Z3917⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4063,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1217,Z2188,(R u121 Z2930 121)⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4134,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,(R u94 (R (R Z1552 u78 78) u90 90) 94),Z2369,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z723 7),Z1752,Z2541,Z3613⟩,⟨Z917,(R u101 Z1932 101),Z2758,Z3935⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4080,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1248 57),Z2256,(R u121 Z2977 121)⟩,⟨⟨Z515,Z4153,Z515,Z515⟩,Z1574,Z2408,Z3299⟩,⟨Z765,Z1814,Z2591,Z3750⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2011,Z2791,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R Z2035 u56 56),Z2796⟩,⟨⟨(R u71 Z327 71),Z4086,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1277 121),Z2267,(R u121 Z3038 121)⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,Z1588,Z2415,Z3310⟩,⟨(R u14 Z772 14),Z1831,Z2613,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4034,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R u57 Z2080 57),Z2839⟩,⟨⟨(R u71 Z369 71),Z4104,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2313 101),(R u121 Z3136 121)⟩,⟨Z583,(R u94 (R u92 Z1633 92) 94),Z2465,Z3357⟩,⟨(R u1 Z817 1),(R u37 Z1873 37),(R u60 Z2655 60),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4051,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1174 71),Z2152,Z2908⟩,⟨⟨(R u65 Z428 65),Z4121,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u94 Z1476 94),(R u14 Z2344 14),Z3192⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1726,(R u57 Z2490 57),Z3488⟩,⟨Z883,(R u101 Z1899 101),(R u37 Z2712 37),Z3922⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4068,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1223,Z2214,(R u121 Z2935 121)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4140,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,Z1557,Z2382,Z3257⟩,⟨(R u71 Z740 71),Z1757,Z2560,Z3661⟩,⟨(R u84 Z944 84),(R u101 Z1938 101),Z2772,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1067,Z2053,Z2802⟩,⟨⟨Z334,Z4090,Z334,Z334⟩,(R u26 Z1296 26),(R Z2275 u124 124),(R Z3050 u124 124)⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,Z1595,Z2430,Z3318⟩,⟨Z776,(R (R Z1844 u44 44) u164 164),(R (R Z2620 u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1139 7),(R u121 Z2100 121),Z2850⟩,⟨⟨(R u1 Z389 1),Z4108,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1426 92),(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨Z594,Z1659,Z2471,Z3382⟩,⟨(R u1 Z825 1),(R u37 Z1880 37),(R u84 Z2677 84),Z3910⟩⟩,⟨⟨⟨Z156,Z4055,Z156,Z156⟩,Z1184,Z2166,(R u57 Z2923 57)⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4125 u56 56),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,(R u94 Z1528 94),(R u14 Z2348 14),(R u94 Z3204 94)⟩,⟨(R u7 Z707 7),Z1731,(R u57 Z2503 57),Z3506⟩,⟨(R u84 Z894 84),(R u37 Z1906 37),(R u101 Z2732 101),Z3926⟩⟩,⟨⟨⟨Z292,Z4072,Z292,Z292⟩,(R u84 Z1227 84),Z2220,(R u121 Z2939 121)⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,Z1562,Z2388,Z3261⟩,⟨(R u71 Z748 71),Z1763,(R (R Z2566 u58 58) u178 178),Z3670⟩,⟨Z958,(R u37 (R u7 Z1971 7) 37),Z2780,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1080,Z2057,Z2817⟩,⟨⟨(R u7 Z341 7),Z4094,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u37 Z2284 37),(R u57 Z3111 57)⟩,⟨Z548,Z1604,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩,⟨Z794,Z1853,Z2642,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1149 7),Z2117,Z2888⟩,⟨⟨(R u1 Z401 1),Z4113,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1447,Z2332,Z3158⟩,⟨Z638,(R u37 (R u1 Z1678 1) 37),Z2479,Z3388⟩,⟨(R u65 Z851 65),(R u37 (R Z1888 u5 5) 37),Z2685,Z3914⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4059,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1212,Z2170,(R u57 Z2927 57)⟩,⟨⟨(R u14 Z453 14),Z4131,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u94 (R (R Z1547 u78 78) u90 90) 94),Z2361,Z3231⟩,⟨(R u7 Z716 7),Z1749,(R u121 Z2525 121),Z3550⟩,⟨(R u84 Z906 84),(R u37 Z1910 37),(R u101 Z2742 101),Z3930⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4077,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 (R u26 Z1242 26) 57),Z2251,(R u121 Z2943 121)⟩,⟨⟨Z509,(R Z4149 u56 56),Z509,Z509⟩,Z1569,Z2401,Z3293⟩,⟨(R u14 Z759 14),Z1788,Z2588,Z3696⟩,⟨(R u92 (R u84 Z1004 84) 92),(R u101 (R u71 Z1997 71) 101),Z2786,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4012,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u94 Z1104 94),(R u57 Z2067 57),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z365 71),Z4100,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1355,(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3327⟩,⟨(R Z805 u78 78),Z1867,Z2646,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4046 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1167 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2901⟩,⟨⟨(R u65 Z418 65),Z4117,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1471 u30 30) u157 157),(R u14 Z2339 14),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z647 u69 69) u78 78),(R u101 (R u65 Z1704 65) 101),Z2485,Z3430⟩,⟨Z871,(R u101 Z1892 101),Z2700,Z3918⟩⟩,⟨⟨⟨Z185,Z4064,Z185,Z185⟩,(R u84 Z1219 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2931 121)⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4135,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,Z1553,Z2372,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z725 7),Z1753,Z2542,Z3632⟩,⟨Z932,(R u101 Z1933 101),Z2760,Z3936⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4081,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1250 57),Z2258,(R u121 Z2978 121)⟩,⟨⟨Z519,(R Z4154 u56 56),Z519,Z519⟩,Z1577,Z2409,Z3300⟩,⟨Z768,Z1817,Z2592,Z3752⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2022,Z2792,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
