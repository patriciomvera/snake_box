import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2438361 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1053944579064422562) (lf 1843297) (lf 11274616839)) (node (lf 1695919) (lf 105015642742935) (lf 68726792478821) (lf 109962437656616)) (node (lf 12483543195) (lf 1564849) (lf 1720444884832075870) (lf 704579)) (node (lf 29139809902597) (lf 62128917192777) (lf 3547567) (lf 29139809902597))) (node (node (lf 11074183301) (lf 12819226795) (lf 13134568224772871192612) (lf 15033491552)) (node (lf 3422724115) (lf 12416622745) (lf 132507057627309) (lf 13892943916)) (node (lf 1302559) (lf 13758931077) (lf 1974497) (lf 704591)) (node (lf 125906229469349) (lf 120960776175764) (lf 3490135) (lf 125906229469349))) (node (node (lf 84122371432581) (lf 16174686381) (lf 130857387475110) (lf 100065759117336)) (node (lf 10537312389) (lf 3959857197) (lf 132507192090855) (lf 125356405981236)) (node (lf 18143888220177) (lf 876623) (lf 3244303) (lf 15435874390)) (node (lf 127004935774371) (lf 15101272265) (lf 3285391) (lf 127004935774371))) (node (node (lf 95118293049477) (lf 1387137825643986964) (lf 8120999977) (lf 102265050841116)) (node (lf 10330573015638421454868) (lf 11732412989545260630046) (lf 25233924184) (lf 136351656640566)) (node (lf 8264866511433774596240) (lf 14832738445) (lf 3195179) (lf 138553901154406)) (node (lf 6789194545579406164104) (lf 16980386013) (lf 3506553) (lf 6789194545579406164104)))) (node (node (node (lf 10872733828) (lf 130303739125925) (lf 12986944728738600517712) (lf 12080701492)) (node (lf 5435957257) (lf 101167352037526) (lf 68726792429613) (lf 123156577386536)) (node (lf 6241361941) (lf 1450145) (lf 17114718399) (lf 16643981379)) (node (lf 55528894275589) (lf 132505178579145) (lf 3227975) (lf 55528894275589))) (node (node (lf 188423) (lf 8781505959783715651750) (lf 15369535652) (lf 15436144742)) (node (lf 29138736029715) (lf 16711622825) (lf 139104127393965) (lf 126455380754476)) (node (lf 6375858207) (lf 98531217785703672605851654) (lf 3252619) (lf 15435874383)) (node (lf 125905692565637) (lf 12617996333166656798742) (lf 3318163) (lf 125905692565637))) (node (node (lf 110512261111941) (lf 132503030800529) (lf 6913040457) (lf 10201194520)) (node (lf 1237015) (lf 8389091373) (lf 8855513644349823500462) (lf 138550545711156)) (node (lf 10625473221738958618640) (lf 1925325) (lf 3358995) (lf 125359358771296)) (node (lf 127005875298467) (lf 16711884953) (lf 3457393) (lf 127005875298467))) (node (node (lf 918828891648401540) (lf 12349513876) (lf 7583899689) (lf 123155772080156)) (node (lf 119307817394327) (lf 12819325087) (lf 8389615707) (lf 109963645616186)) (node (lf 6644080675) (lf 663631) (lf 3424567) (lf 139654083887216)) (node (lf 828759099802173576) (lf 16980353181) (lf 3375485) (lf 828759099802173576)))) (node (node (node (lf 4630585349) (lf 1062944631225090188) (lf 8302034753247350751392) (lf 12483354682)) (node (lf 9731940489) (lf 101717107974313) (lf 139104127639781) (lf 136350717116456)) (node (lf 86322065875085) (lf 811075) (lf 2089201) (lf 13422477384)) (node (lf 125905424130211) (lf 8855378520966094717072) (lf 3260747) (lf 125905424130211))) (node (node (lf 1237127) (lf 11879702701) (lf 7449927751) (lf 16644104312)) (node (lf 10182836931262867980292) (lf 1531963) (lf 9298226494919463764140) (lf 139649520484396)) (node (lf 10671579287) (lf 5436416071) (lf 3350935) (lf 16643981391)) (node (lf 8412526037914533249156) (lf 53332287348761) (lf 3490145) (lf 8412526037914533249156))) (node (node (lf 110512261243017) (lf 3557187619) (lf 7584145449) (lf 126454038577176)) (node (lf 47832447000599) (lf 8389042205) (lf 62129856716849) (lf 109963377180726)) (node (lf 10805829785) (lf 6241787981) (lf 3424537) (lf 138553498501216)) (node (lf 8486322024707295297670) (lf 1810525) (lf 3424627) (lf 8486322024707295297670))) (node (node (lf 647215) (lf 34638307680295) (lf 7449976939) (lf 136349911810076)) (node (lf 7969822190145161576596) (lf 17114325175) (lf 8523833403) (lf 123157785346106)) (node (lf 11476967587) (lf 1712335) (lf 3195197) (lf 11476967587)) (node (lf 102816082665643) (lf 69825498701915) (lf 3359103) (lf 102816082665643)))) (node (node (node (lf 11074084997) (lf 7449600047) (lf 106993846205060452603936802) (lf 1105999)) (node (lf 14027071633) (lf 16711622839) (lf 132507057823949) (lf 100067101294636)) (node (lf 990879889489084564) (lf 15369576645) (lf 2072817) (lf 131954818023496)) (node (lf 99517413531813) (lf 1810629) (lf 3342673) (lf 99517413531813))) (node (node (lf 22541666164741) (lf 11879686313) (lf 15973802182) (lf 85772107743256)) (node (lf 99516071190661) (lf 12752216234) (lf 69826572574823) (lf 109963242962996)) (node (lf 8191210140627843104918) (lf 972891882211819656) (lf 3383707) (lf 17046683727)) (node (lf 56628540153895) (lf 66526963769417) (lf 3375461) (lf 56628540153895))) (node (node (lf 86321394720901) (lf 3691405331) (lf 8121098341) (lf 92369446043676)) (node (lf 86871620378758) (lf 34638576148527) (lf 1007715) (lf 123157516910646)) (node (lf 10805813393) (lf 14832771277) (lf 3178785) (lf 138553766936676)) (node (lf 2751782921) (lf 53332555702301) (lf 3408249) (lf 2751782921))) (node (node (lf 1433745) (lf 1396149973036711958) (lf 15906726059) (lf 98967321215016)) (node (lf 1269787) (lf 140200551866551) (lf 1711436586065690716) (lf 136351925076026)) (node (lf 29140078338083) (lf 1712209) (lf 3244351) (lf 29140078338083)) (node (lf 102816082649251) (lf 105785658228184424664121374) (lf 3506559) (lf 102816082649251))))) (node (node (node (node (lf 1106053) (lf 1417261) (lf 53332690051105) (lf 11275395112)) (node (lf 927837191354318982) (lf 855785096552431766) (lf 68727060930661) (lf 11274936360)) (node (lf 1286173) (lf 1564833) (lf 1720444884832075838) (lf 15301640259)) (node (lf 55528894308389) (lf 53331750363153) (lf 3227973) (lf 55528894308389))) (node (node (lf 13221798021) (lf 16040452267) (lf 15839568068) (lf 15301640199)) (node (lf 10109040946669330530323) (lf 16711622837) (lf 139104127590605) (lf 11543429164)) (node (lf 4228128799) (lf 15369543813) (lf 1144052860462170336) (lf 15034081376)) (node (lf 125905424130181) (lf 1540282755513507910) (lf 3539287) (lf 125905424130181))) (node (node (lf 92918464454789) (lf 132503030833297) (lf 130857387475110) (lf 102264782405656)) (node (lf 12147990677) (lf 3959857181) (lf 140203907735783) (lf 126455917625396)) (node (lf 53328528777241) (lf 876635) (lf 3260687) (lf 16107044950)) (node (lf 100617059377319) (lf 15101272217) (lf 3309935) (lf 100617059377319))) (node (node (lf 112710479093893) (lf 101716973625493) (lf 6778593321) (lf 109961632350236)) (node (lf 10330573011789929414664) (lf 11732696719070832476190) (lf 16711876792) (lf 138550679928886)) (node (lf 1335331) (lf 15906480269) (lf 3375413) (lf 139653412798566)) (node (lf 828759099802173604) (lf 15101304989) (lf 3539321) (lf 828759099802173604)))) (node (node (node (lf 1089541) (lf 792728653582860428) (lf 12986944728738600517664) (lf 12214255623)) (node (lf 3288604689) (lf 855785096552431766) (lf 132507057873125) (lf 125355600674856)) (node (lf 88521223397525) (lf 104465954111648) (lf 140203706269886) (lf 16912449603)) (node (lf 88253503491431971867082756) (lf 132506252353737) (lf 3342663) (lf 88253503491431971867082756))) (node (node (lf 319495) (lf 1450033) (lf 129757741613220) (lf 16107044871)) (node (lf 15944596496389) (lf 16711622809) (lf 9298240007368016167116) (lf 131952938975276)) (node (lf 10805829787) (lf 113263121064070) (lf 3260675) (lf 15436734566)) (node (lf 125906229436549) (lf 1777753) (lf 3342687) (lf 125906229436549))) (node (node (lf 92919001391241) (lf 16174686353) (lf 6913040425) (lf 13892780056)) (node (lf 30238247673875) (lf 8389091357) (lf 9372026984762365821102) (lf 139650057355316)) (node (lf 10625756950164884652048) (lf 1925327) (lf 3195157) (lf 126458870415456)) (node (lf 127005875364007) (lf 136903761928345) (lf 3482023) (lf 127005875364007))) (node (node (lf 253969) (lf 101167217803412) (lf 8120770601) (lf 125354795368476)) (node (lf 119307280507017) (lf 17114325179) (lf 8389615675) (lf 12482895930)) (node (lf 6644097059) (lf 647239) (lf 3506487) (lf 138555109113976)) (node (lf 828759099802157192) (lf 139103053652125) (lf 3391869) (lf 828759099802157192)))) (node (node (node (lf 2483200005) (lf 1062946280693858444) (lf 6913040483) (lf 1105987)) (node (lf 11879456905) (lf 136901614297269) (lf 130307900350637) (lf 138549740404776)) (node (lf 121506572230797) (lf 11953832472922519257092) (lf 2089185) (lf 123158724870216)) (node (lf 99517413499043) (lf 8855446076609906966672) (lf 3342667) (lf 99517413499043))) (node (node (lf 1368199) (lf 132503030849709) (lf 6912794663) (lf 16912449543)) (node (lf 86321931657349) (lf 4228341787) (lf 9298240007367613317292) (lf 100067638165556)) (node (lf 12819095707) (lf 972891882211819716) (lf 3416479) (lf 16644694136)) (node (lf 1368103) (lf 66526426882121) (lf 3514795) (lf 1368103))) (node (node (lf 6198790635083801870468) (lf 3557187603) (lf 8121016393) (lf 131951596797976)) (node (lf 47832446984211) (lf 8388976669) (lf 13577312605488510795824) (lf 12214460470)) (node (lf 88521223381137) (lf 6241755205) (lf 3490073) (lf 126459138850916)) (node (lf 1384489) (lf 68725987057755) (lf 3506547) (lf 1384489))) (node (node (lf 9961593105864873607174) (lf 34638307680279) (lf 7449960547) (lf 138548935098396)) (node (lf 7969822186296669536392) (lf 17114325167) (lf 2072701) (lf 125356808634426)) (node (lf 11476983971) (lf 1695943) (lf 3244349) (lf 11476983971)) (node (lf 102815948431523) (lf 69825498701911) (lf 3383707) (lf 102815948431523)))) (node (node (node (lf 10000375941) (lf 11879702695) (lf 1876069) (lf 1695879)) (node (lf 14027202705) (lf 101717107875993) (lf 132507057823917) (lf 102266124582956)) (node (lf 990879889489084556) (lf 13490495621) (lf 2072801) (lf 136352864600136)) (node (lf 95119098552453) (lf 1810581) (lf 3359063) (lf 95119098552453))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 15973802150) (lf 92369177608216)) (node (lf 10268876933) (lf 12752216218) (lf 69826572574767) (lf 13893009460)) (node (lf 1318945) (lf 972891882211803272) (lf 3326217) (lf 17047347326)) (node (lf 56628540137507) (lf 53332287234073) (lf 3391845) (lf 56628540137507))) (node (node (lf 95117487743109) (lf 1482805) (lf 7584129097) (lf 94568469331996)) (node (lf 100066162565254) (lf 69823216705591) (lf 1007667) (lf 125356540198966)) (node (lf 15100813469) (lf 15906513101) (lf 3359011) (lf 139653278580836)) (node (lf 10920688686960707141640) (lf 68725987057693) (lf 3424633) (lf 10920688686960707141640))) (node (node (lf 1302663) (lf 1396146124410372118) (lf 16040943787) (lf 100066832859176)) (node (lf 10404369013426501156891) (lf 140200551866543) (lf 16980476124) (lf 138550948364346)) (node (lf 55528894275619) (lf 53331750395977) (lf 3277119) (lf 55528894275619)) (node (lf 129205167055019) (lf 139653010940110) (lf 3539327) (lf 129205167055019))))) (node (node (node (node (lf 1335429) (lf 97318390292645) (lf 53332689952801) (lf 11543830572)) (node (lf 1187857) (lf 104465954168998) (lf 68727060930605) (lf 13892911144)) (node (lf 2214830107) (lf 1515697) (lf 1720444884831944766) (lf 15435874371)) (node (lf 29140078338053) (lf 62128917192721) (lf 3342661) (lf 29140078338053))) (node (node (lf 1105927) (lf 16040452263) (lf 15839568036) (lf 15301927012)) (node (lf 1220629) (lf 136901614280873) (lf 139104127590573) (lf 123156845821996)) (node (lf 6375612447) (lf 1630279) (lf 3195139) (lf 15301640271)) (node (lf 99517413499013) (lf 1540282755513507862) (lf 3391835) (lf 99517413499013))) (node (node (lf 92919001325701) (lf 11879653521) (lf 7584145509) (lf 10201096216)) (node (lf 12147925125) (lf 8389091381) (lf 132507192058031) (lf 131953475846196)) (node (lf 53328528777233) (lf 12175328519692063703106) (lf 3293455) (lf 16643981398)) (node (lf 127005338443943) (lf 16711885001) (lf 3342703) (lf 127005338443943))) (node (node (lf 112711552966797) (lf 101167217803412) (lf 8121098313) (lf 13892812828)) (node (lf 10330573015638421454856) (lf 12819325111) (lf 8523849851) (lf 139650191573046)) (node (lf 2617548835) (lf 8707854109071898083468) (lf 3522869) (lf 136355548954736)) (node (lf 792726454291169416) (lf 16980353229) (lf 3187075) (lf 792726454291169416)))) (node (node (node (lf 1409359877) (lf 1062946280693907620) (lf 12986944728738332016672) (lf 12214919222)) (node (lf 5436088337) (lf 104465886920854) (lf 139104396091627) (lf 126455112319016)) (node (lf 88521223397517) (lf 565315) (lf 2089213) (lf 13422420040)) (node (lf 95119098552483) (lf 132505178546321) (lf 3195211) (lf 95119098552483))) (node (node (lf 581639) (lf 62125695672361) (lf 129757741613220) (lf 16107233392)) (node (lf 29139004497941) (lf 136901614182553) (lf 9298240007368016167084) (lf 136350985551916)) (node (lf 10805829783) (lf 126457663250566) (lf 3285391) (lf 16107044943)) (node (lf 6641602578041397330052) (lf 53332287348809) (lf 3375457) (lf 6641602578041397330052))) (node (node (lf 110511187435657) (lf 3691421747) (lf 8121098343) (lf 10201251864)) (node (lf 30238650343447) (lf 3557138461) (lf 9372022478413690945710) (lf 102266795671606)) (node (lf 88521357631641) (lf 15705161932) (lf 3277077) (lf 131956428636256)) (node (lf 6715398561535624495238) (lf 8255168603) (lf 3359091) (lf 6715398561535624495238))) (node (node (lf 647185) (lf 12148048020) (lf 13282160192310947151912) (lf 126454307012636)) (node (lf 6789122479188201341064) (lf 12819292335) (lf 8523833451) (lf 13893058618)) (node (lf 87650737709102135901454371) (lf 778319) (lf 3522871) (lf 139654620758136)) (node (lf 1400875) (lf 1826911) (lf 3416479) (lf 1400875)))) (node (node (node (lf 4630683653) (lf 4228243495) (lf 7181475939) (lf 13422878792)) (node (lf 14026940553) (lf 12416639145) (lf 139104127639725) (lf 139649252048936)) (node (lf 121506572181645) (lf 13758963909) (lf 2072825) (lf 125357748158536)) (node (lf 125905692565667) (lf 1810649) (lf 3178833) (lf 125905692565667))) (node (node (lf 1630343) (lf 11879702697) (lf 61029808365639) (lf 16912539772)) (node (lf 99516339658901) (lf 94905178124557991190806554) (lf 1957999) (lf 102266661453876)) (node (lf 14966579355) (lf 936859236700815496) (lf 3449251) (lf 16912449615)) (node (lf 30239321546787) (lf 48934106505241) (lf 3539297) (lf 30239321546787))) (node (node (lf 7379382255801213173892) (lf 3959873587) (lf 8121016361) (lf 136349643374616)) (node (lf 47832447049751) (lf 1423169371576303644) (lf 16175194349) (lf 13893025846)) (node (lf 10805813401) (lf 7315628109) (lf 3522841) (lf 131956697071716)) (node (lf 22542605918217) (lf 53332555816989) (lf 3252619) (lf 22542605918217))) (node (node (lf 1187975) (lf 34638307581975) (lf 8255299691) (lf 139648446742556)) (node (lf 7969822190145161576584) (lf 17114325151) (lf 8389615709) (lf 126456320278586)) (node (lf 93469629776035) (lf 1827023) (lf 3277117) (lf 93469629776035)) (node (lf 129204227498147) (lf 53332690001951) (lf 3408255) (lf 129204227498147)))) (node (node (node (lf 11074117765) (lf 12819243183) (lf 6778806309) (lf 704519)) (node (lf 7674638256168252833928) (lf 136901614297257) (lf 139104396091597) (lf 11543273516)) (node (lf 990878240020267148) (lf 125907571875973) (lf 2040049) (lf 138551887888456)) (node (lf 125905692598437) (lf 1613973) (lf 3424599) (lf 125905692598437))) (node (node (lf 40134926082057) (lf 132503030833321) (lf 130857387475110) (lf 94568200896536)) (node (lf 12147957909) (lf 104466155389082) (lf 69826438324327) (lf 12080300084)) (node (lf 18144022470681) (lf 647245) (lf 3162383) (lf 15033172054)) (node (lf 96218610196643) (lf 66526963769369) (lf 3211625) (lf 96218610196643))) (node (node (lf 95118293082253) (lf 3557187621) (lf 7584129065) (lf 98966515908636)) (node (lf 1253401) (lf 69823216672815) (lf 203417839222834) (lf 126456051843126)) (node (lf 10805780625) (lf 13758931085) (lf 3227941) (lf 131956831289446)) (node (lf 92919941079177) (lf 12839492372788972978204) (lf 3449251) (lf 92919941079177))) (node (node (lf 1433735) (lf 1396149973036613654) (lf 130857723322538) (lf 102265856147496)) (node (lf 102815008792731) (lf 140200551866527) (lf 2089087) (lf 139650460008506)) (node (lf 29140078370853) (lf 62128917192781) (lf 3326271) (lf 29140078370853)) (node (lf 129205167022243) (lf 123160269275294) (lf 10201653272) (lf 129205167022243))))) (node (node (node (node (lf 1335431) (lf 97318390292621) (lf 53332555735073) (lf 12080021511)) (node (lf 2214731785) (lf 104465954168982) (lf 68726792429645) (lf 11274993704)) (node (lf 2214830101) (lf 1515681) (lf 1720444884026638398) (lf 16107044931)) (node (lf 55528894341157) (lf 101553901283135817486237712) (lf 3211591) (lf 55528894341157))) (node (node (lf 73735) (lf 16040583343) (lf 129757741613220) (lf 15435874311)) (node (lf 15944596496403) (lf 12416524441) (lf 130307497500845) (lf 125355869110316)) (node (lf 4228112407) (lf 56630687899719) (lf 3227907) (lf 15302516836)) (node (lf 125906229502117) (lf 1540279456911376406) (lf 3195229) (lf 125906229502117))) (node (node (lf 110511187370117) (lf 16174686377) (lf 8121016421) (lf 109961363914776)) (node (lf 810733705035423876) (lf 3959791645) (lf 140203773485287) (lf 136351522422836)) (node (lf 53328528744465) (lf 1695949) (lf 3326223) (lf 16912449622)) (node (lf 127005875314855) (lf 14564270233) (lf 3375473) (lf 127005875314855))) (node (node (lf 918820095555379332) (lf 12349513892) (lf 8121098281) (lf 10469687324)) (node (lf 10330573015638421438472) (lf 12819325103) (lf 8389615723) (lf 12482797626)) (node (lf 3422855203) (lf 1695823) (lf 3359031) (lf 138554572243056)) (node (lf 828755251310133384) (lf 14832738461) (lf 3219847) (lf 828755251310133384)))) (node (node (node (lf 2483101701) (lf 1062946280693907596) (lf 12986944727638820388896) (lf 12482723847)) (node (lf 5436219409) (lf 12416639157) (lf 132507057873069) (lf 131952670539816)) (node (lf 121506840682651) (lf 581699) (lf 2089209) (lf 13893173320)) (node (lf 99517145063587) (lf 8855446076609906966728) (lf 3244363) (lf 99517145063587))) (node (node (lf 1122439) (lf 97318524526761) (lf 1892455) (lf 16643981319)) (node (lf 29138736029701) (lf 9150418326558640242840) (lf 8855504637150434525356) (lf 138550008840236)) (node (lf 12819112095) (lf 1646665) (lf 3326211) (lf 16107823216)) (node (lf 8412490009117514285188) (lf 66526963769431) (lf 3440993) (lf 8412490009117514285188))) (node (node (lf 110512261177481) (lf 3959857203) (lf 7584145481) (lf 125354526933016)) (node (lf 47830836387863) (lf 8389042221) (lf 1974385) (lf 12214362166)) (node (lf 10805829789) (lf 1679437) (lf 3375385) (lf 136354475212896)) (node (lf 8486285992611741450374) (lf 12765696389844770185242) (lf 3391859) (lf 8486285992611741450374))) (node (node (lf 647199) (lf 1499191) (lf 1925227) (lf 131951865233436)) (node (lf 7969714099905612644488) (lf 12819292319) (lf 8523833435) (lf 12482953274)) (node (lf 11208532131) (lf 909391) (lf 3522875) (lf 139654889193596)) (node (lf 10994736881380318609451) (lf 53332690034775) (lf 3539325) (lf 10994736881380318609451)))) (node (node (node (lf 10000343173) (lf 7449468967) (lf 6778806307) (lf 1695751)) (node (lf 11879587985) (lf 12416639129) (lf 139104396091621) (lf 98967589650476)) (node (lf 720662262378037388) (lf 125907840344261) (lf 16980517089) (lf 126457259802696)) (node (lf 125906229436579) (lf 1777861) (lf 3244369) (lf 125906229436579))) (node (node (lf 1122313) (lf 16174686383) (lf 61029808136231) (lf 17046757502)) (node (lf 10537345173) (lf 105015911211163) (lf 69826572574827) (lf 12080144436)) (node (lf 12819095703) (lf 972888033719779464) (lf 3547567) (lf 16913129596)) (node (lf 30239724216359) (lf 66526426882073) (lf 3195235) (lf 30239724216359))) (node (node (lf 7379454317793297612932) (lf 3691405347) (lf 6912811049) (lf 138548666662936)) (node (lf 100615985504407) (lf 1564735) (lf 1085498367919390896) (lf 12214517814)) (node (lf 123705863938201) (lf 14027432133) (lf 3195163) (lf 136354743648356)) (node (lf 3288670247) (lf 68725987057741) (lf 3375481) (lf 3288670247))) (node (node (lf 1302673) (lf 1396149973036711974) (lf 16040960235) (lf 94569274638376)) (node (lf 7969822190145161560200) (lf 105015911309487) (lf 8389501021) (lf 131953878499386)) (node (lf 1351717) (lf 1958095) (lf 3211583) (lf 1351717)) (node (lf 129205167038635) (lf 69825498701855) (lf 3441023) (lf 129205167038635)))) (node (node (node (lf 13221601413) (lf 11745452199) (lf 7315693605) (lf 1106006)) (node (lf 1543675923) (lf 12416622761) (lf 139104396091565) (lf 109962706092076)) (node (lf 990879889489035404) (lf 15369609413) (lf 2040033) (lf 139651399532616)) (node (lf 99517145063557) (lf 14832836757) (lf 3473751) (lf 99517145063557))) (node (node (lf 79791760605864921497911300) (lf 11879686289) (lf 15503769766) (lf 98966247473176)) (node (lf 99516339626117) (lf 12550750362) (lf 110620845065368920025317422) (lf 123157382692916)) (node (lf 53328528793625) (lf 745551) (lf 3211535) (lf 15301640278)) (node (lf 100616656707747) (lf 66526426767385) (lf 3211631) (lf 100616656707747))) (node (node (lf 112710479126669) (lf 3557072917) (lf 8121000009) (lf 100066027552796)) (node (lf 18143619751945) (lf 69823216672799) (lf 2039929) (lf 131953610063926)) (node (lf 15100813465) (lf 15906611405) (lf 3522857) (lf 136354877866086)) (node (lf 101716705222823) (lf 15101305037) (lf 3473785) (lf 101716705222823))) (node (node (lf 1695903) (lf 11437260579116744491030) (lf 1941613) (lf 11274838056)) (node (lf 10604478619) (lf 1564857) (lf 69827243663423) (lf 1695811)) (node (lf 55528357437477) (lf 53331750395921) (lf 3350935) (lf 55528357437477)) (node (lf 1053937981860438178) (lf 139652943691934) (lf 10470088732) (lf 1053937981860438178))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dc636d84590dbd 0x1dce22c84470eb9 0x1dcc3a9844d0ea9 0xebc1de864c8eeb) (w 0x3441d883a68eef 0x1dee0cf80088ef3 0x1dea3bec1c703d1 0xadc107477b831e)) (q (w 0x1e062f685d88eff 0x14be00085310a5d 0xd1429385d50b1d 0x12741a647838002) (w 0x42948526893b 0x14942f3853e8a4f 0x159a294c00100e6 0x1e1e2eb87858be6))) (q (q (w 0x10923c4c5ed0bd5 0x13723c5c49b034e 0x742299c5330b9e 0x17404e41d182e6) (w 0x1e361ed840a8b9f 0x14c603985310a8d 0x9b22a3c05d0425 0x173426e478f8186)) (q (w 0x64400445cd8a72 0x1e4e1db87108f23 0x222b2c5370ac9 0xd323cac1970356) (w 0x17742ce47978946 0x15a23cdc5f70f33 0x1e762fb85698bba 0x1e5a3cfc3e909f5)))) (q (q (q (w 0xfcc20547978922 0x14e42cd83a48f43 0x223d1c3f30a73 0x17cc2f847a58042) (w 0x1e9e191842a8be3 0x9a22b6c5370ad9 0xe7421547a9817a 0x1eb61e484e28f57)) (q (w 0x10a22d8c5b30b61 0x4dc06c47af872e 0x16323d8c2850512 0x1cc1a2853f0bce) (w 0x159c2f9854e8f67 0x1ed616d85048acf 0x9b23dbc13501fd 0x17c42d647b98f2a))) (q (q (w 0x1b2428a86c68f77 0x1efe12381e88f7b 0x223e0c3190845 0xc6421447c38c22) (w 0x15862f385608f8b 0x22302c6050011 0x91c35547c78c12 0xa7c0f047c98472)) (q (w 0x3d23e5c2390332 0x18c400447cd878e 0x155e2f385568f9f 0x138a3e8c3af09c1) (w 0x14d42d747d38796 0x1f5e247834c8fab 0x99a3ecc2eb0575 0x1e4421447db831e))))) (q (q (q (q (w 0x17b42dd47918632 0x1f7611a80828b77 0x1f7e1b883730671 0x1f8611a81c303d1) (w 0xa223f1c2ed0505 0x4bc04147e5837e 0x70c3f147e7843a 0x1fa617480828fc7)) (q (w 0x82c106836300cd 0x1fb612682608fd7 0xce419b83150725 0x8bc0de81e48673) (w 0xf1427141bd831a 0x8e40cc81ea8727 0x1fc60cc82668fdf 0x1eb23f9c77b04d5))) (q (q (w 0x64c13342ad855a 0x1fde25284248feb 0x20a3fcc19304d9 0x6740f542218442) (w 0x7cc10647fb847a 0x1ffe0e180828ffb 0xe4a400c2e5050d 0x5bc0f548038552)) (q (w 0xbd4041480583d2 0xc641d0480785e6 0xf1c05b80ee9013 0xafc09782209017) (w 0xfcc28242218576 0x1fa617387e8901b 0x3ba0fcc1f90571 0x3f409c415782ae)))) (q (q (q (w 0x203e0d0826a8273 0x204624a84a90699 0xd12409c2f70571 0x6743fb48158b1a) (w 0x1fbe14f87ee8fef 0x9b2409c1f11025 0x176c2704817817a 0xb6c13c45358a6a)) (q (w 0x206626d85048bb7 0x132c11382230571 0xfcc283481b88ee 0x8dc041481d8972) (w 0xecc333481f8496 0x13841d786669043 0x209624584229047 0xcca413c1910849))) (q (q (w 0x19ac1c5832d0632 0x19b422684470cde 0xeac33486650bfe 0x1264245834c9053) (w 0x10ea415c3190846 0xd340e0882d8982 0x35c041482f8012 0xc5418d882e9063)) (q (w 0x118432c80510676 0x17fc1c5882b0cd6 0x20a41d586690cca 0x10a21c5c3b70c72) (w 0x1e4618c87910346 0x1164233866b0cb2 0xe2e2ff838b0cde 0x199a414c4c10871)))))) (q (q (q (q (q (w 0xe2e41184e10716 0xe2c331882109c1 0x68c19184288717 0x150c2e0857a9043) (w 0x15ee17282ba8a87 0x9ea2cdc5f30b35 0x842411c0290056 0xc74214482b83ee)) (q (w 0x154e2d98552863b 0xb660db82d904ed 0x1642417c0650425 0x10aa296c3450a5a) (w 0xd8c08f4591863e 0x20d60aa811e9067 0x20de0a1803d01cd 0x103a2c7c58f0689))) (q (q (w 0x69c13648398702 0x68414f82669077 0x20fe0e38284907b 0x9a2420c1350201) (w 0x14fc03948438186 0x14de29b85548a7f 0x20da2aac5dd0aa1 0xeec41c48378776)) (q (w 0x15442ee85af1073 0x8fc11880828aa3 0x211e0688278908b 0x1fb2424c1bf0f61) (w 0x32c294484b8306 0x1e04270484d819a 0x93413d45eb8bd6 0x213e24d842c8f03)))) (q (q (q (w 0x9922c9c5930689 0xd840334851853e 0x1f8e14a87e290a7 0x10e22cec7d50b39) (w 0x17542c147d58986 0x215627285048b07 0x7a242bc3ef0745 0x926124804f809e)) (q (w 0x82a42cc1f302e9 0x7fa42dc18d03e6 0x1844041485d88f6 0x2186025809c90bf) (w 0x1f72431c59b0bad 0x115438b47dd848a 0x114c34647178d02 0x1a2a38bc71708d6))) (q (q (w 0x20a432c18702fa 0xe92433c2ef05da 0x35c3ff48698192 0x11023ffc287050a) (w 0x109a220c37706e6 0x1e1c2704427833a 0xe361c685ce8f0f 0x1bc437e83f30ddd)) (q (w 0x21ae0c186a68b9f 0x1ca436c2af0615 0x21be17185438a86 0x1562213c49b084d) (w 0x5242acc53d0bca 0x1564039414980e6 0x21c60d981e88ab3 0x1982439c0ff0575))))) (q (q (q (q (w 0xae243ac2d1058a 0x1bb442f487783ee 0xc4019828290bf 0xd7c1b0820e90f3) (w 0x21f62f885d690f7 0x12fc2c685e70b7d 0x7d40ba4345868a 0xe36026838c8b1b)) (q (w 0x20a2dfc1f30571 0x13e2119c2430466 0x1f9a2f5c4e50bd6 0x16042b74097812e) (w 0x118423387548adf 0x21fe02181e08fcf 0x8a2292c5250001 0x150c1704881838a))) (q (q (w 0x220e06883a48a87 0x15a42ec22310b9 0xddc2664057805e 0xfee1ba83fa899b) (w 0xffa1fec37507f9 0xddc265437586ea 0x73601981cc87ff 0x73a264c3770991)) (q (w 0x87c0e841cf8066 0x36e01880da83a3 0xe3a06cc03101b1 0xdc41c8438f86e2) (w 0x15601780548723 0xca2029c02f00a5 0x9c01f4329805a 0xc361868312807f)))) (q (q (q (w 0x12fa189c36d07f1 0xda41c343f986de 0x10661888418870f 0x176a25fc2950fc1) (w 0x125441544cb84aa 0x1f861bb881a8bb7 0x21321a2c36f0689 0xa6c3ff481b8052)) (q (w 0x11dc26a83fe8fff 0x14ac00045098a12 0x14ae2a080728003 0x1ca29ec53d00e5) (w 0x152405140738a8a 0x5b62ad816c8147 0x10621e7c5a5079d 0x174426e44198b6e))) (q (q (w 0x13762e984dc8a83 0x5b2051c5f30145 0x172c2e4416d8be6 0x15262d985a08a8b) (w 0x15021e7c5ed079d 0x16042af45418bba 0x14f62f2853c8ab7 0x15c22a5c5e70a95)) (q (w 0x179c2d3455f8bce 0x14962f385248ae3 0x10622c0c5e71029 0x17542c444198bce) (w 0x15762ea855c8b13 0x1ca000c5c10001 0x15fc29d40738b52 0x15f62bf857c8a77))))))) (q (q (q (q (q (q (w 0xca61b5830f0651 0xcaa2bfc61b0011 0xdcc196432b86e6 0x74601981d0865b) (w 0x22113c2270a11 0xd400445098c26 0x169601280088b43 0xd322d3c6190011)) (q (w 0x185400445a98c36 0x16de30180088b67 0x222e0c6370011 0x17fc00445c98c4a) (w 0x174631480088b97 0x222e9c61f0011 0x17f400445d58c1a 0x179631a80088bbb))) (q (q (w 0x222f3c6210011 0x1f5c10745ed8c5a 0x7e00f80668be7 0x9e22fec24d04ed) (w 0x60c33545ff849a 0x36c076461b8cb2 0x20c07e82bc8c43 0x105c2e647d78fd2)) (q (w 0x20561f885930a5e 0x1f5a415c4150b99 0x272118c231047e 0xbe415c40438086) (w 0x9441298526909b 0xecc1df864c84a3 0x22143c98646910b 0xadc180820e8f27)))) (q (q (q (w 0x1b641de8640910b 0x17741db85d2910f 0x1c3c1dc8722876f 0x1c8c1de864a9113) (w 0x8e4153830a9117 0x211406b8286911b 0x223e17282970616 0x142628485a70a51)) (q (w 0x36a2d3c05d0415 0x118434448918262 0xa8c13448938e92 0x225e15186c4912b) (w 0x206e0db81b51035 0x1aaa1bec37d0f65 0x1eca44cc6a1093a 0xca244dc3f107ee))) (q (q (w 0x140a44ec52b0b12 0x1e6c1d1489f8972 0x10fc11283fe9143 0x203436b48a38872) (w 0x227e278889e8daf 0x2032452c29309c5 0x166c2a748a789e2 0xd32455c3a51153)) (q (w 0x4dc06c48ad8daa 0x38a457c2850512 0x1aec1a648b18192 0xc9425a84389167) (w 0x21ae0be886a916b 0x108a45bc49109f5 0xbfc1464317862e 0x22ee25c85009173))))) (q (q (q (q (w 0x17da45ec1a504c9 0x129427d45418a82 0x2306342834c917f 0x1402461c3110b99) (w 0x52a462c36f06da 0x494282414b8ab2 0x143436545598246 0x143428c8768918f)) (q (w 0x146c28c874c9193 0x233625287549197 0x99a467c28f04d1 0xb7429f48d1851e) (w 0x125c35348d385be 0x127c46648d58d56 0x1b1424b86c0919b 0x1d54393849c91af))) (q (q (w 0x2366397834c893b 0x236246dc4970946 0x39a24fc49f0952 0x12720a0c03b0282) (w 0x1cdc1a6449d91b6 0x9dc40d827891bb 0x151e2a3886684f3 0x1eca40dc59b074d)) (q (w 0x1c0e39287030c46 0x1022392c8230c15 0x1812411c36906da 0x237e0d581a7032e) (w 0xb6c28148e184ce 0x151e2a3830a91c7 0x149a472c1c90875 0xb62473c58f082e)))) (q (q (q (w 0x1e7442342d984aa 0x229e16d8255114e 0x213a474c4730b99 0x8940e6484f834e) (w 0x23b621f843911d7 0x17c41d188b50a01 0xfcc28048b58b36 0x23c62aa85ae91df)) (q (w 0x23ce2b585490749 0x23d612b82590a49 0xa1414381cb1061 0x7fa418c29710ce) (w 0x16fc2f248f782e6 0x23ee0c4826091f3 0xd9247bc21f11ed 0x10fc37a48fd8712))) (q (q (w 0x6540d4800891ff 0x240e14982689203 0x24160cf818f0f85 0x2122483c14301c1) (w 0xf1437448498522 0xe9445480e09213 0x242e06287c29153 0x159e13d856701c5)) (q (w 0x9342b381b3087d 0x243613386b48acf 0x20da487c3250751 0xe5c2114837815a) (w 0x244e1d883a49223 0xe141be491581a2 0x245e277850086fb 0x173c40e83271141)))))) (q (q (q (q (q (w 0x207637e86f10dde 0x1092450c4ef0f65 0x13b44504919833a 0x242648484e29143) (w 0x16d248dc32b0871 0xe04206491d8ada 0x24862618442923f 0x13e2491c50f0df9)) (q (w 0xec4377492589b6 0xa641d584e2924f 0x6fc48588ce9253 0x24ae0a1878c9217) (w 0x802496c0c10f85 0x184109820b08f2 0x1a6c11c87c30336 0x145437d8875059e))) (q (q (w 0x1bdc40e88fe8403 0xa1416b850f0a3a 0x1ba419584011252 0xa6430884e3078a) (w 0x12ec25b87b2903b 0x23fe14c83928977 0x24b41d0831b0f85 0x24a61e883db0cc2)) (q (w 0x1bf42e784e51175 0x80435a492d8a1e 0x20740e181bf1216 0x1ba41e289288403) (w 0x145437d840b123e 0x23fc23486e8903b 0x147437b82010cfa 0x23fe28f86f08403)))) (q (q (q (w 0x9442e642018402 0x24a609682869217 0xc2a497c51d0ded 0x190a498c2d70276) (w 0x24ce32182ab0f5a 0x24d60aa80b701e1 0x9ea482c9050d69 0x1524489493791ea)) (q (w 0x1bc42e7880d0bf2 0x804366893301a2 0x145437d84e509fa 0x24e647a853e9227) (w 0x145437d851f1259 0x24be228892e925b 0x24ee07180a504d1 0xe401d88f511a5))) (q (q (w 0x244c2d185371276 0x143c37e85cf074a 0x1b9c37586f10762 0x93435a82a30c1e) (w 0x804366893301a2 0xea247ac6ef0a3e 0x38c192854f0b36 0x80436680d10ace)) (q (w 0x1bd428f86f10762 0x159e3778933125e 0x15b413081d504f5 0xca41d485a30aca) (w 0xf401d852b0b12 0x23d430786eb0ace 0x173c37883b101a2 0x1bf448982df05ba))))) (q (q (q (q (w 0x24bc28f86ef0a1e 0x75610086cd1266 0x6d440e891d04f5 0x37c469852502c6) (w 0x183c37386eb0076 0x80436680d111ea 0x58e37789330762 0x3922b3c3b111e5)) (q (w 0xe140a3840d11e2 0x9ec0da852511a6 0x2bc05481630ace 0x1bf42e7891303aa) (w 0x1bac28e850f0dee 0x34447a860f0dce 0x1bc41d882010d9a 0x58e37789330a3e))) (q (q (w 0x6d60db81b50a51 0x58c35a82a31211 0x58e28e86f708d2 0x15b40728123108d) (w 0x3920eac0d10a6e 0xaa433e45299156 0x14dc072456782c6 0x23bc268840c9157)) (q (w 0x153c2aa85f10b5e 0x147409d86f701ca 0x139448982d70616 0x145437d86fd0b9e) (w 0x1b3406884010456 0x24cc37783b10402 0x8ae47f85670a1e 0x23fc268c9271265)))) (q (q (q (w 0xc2c09d85288aab 0x15541f9891305ae 0x1bbc36680d10de2 0x58c33e851f0552) (w 0x14a649182011266 0x1bd425a83931235 0x1bec272892d11de 0xaa437786f10a2a)) (q (w 0x18440b1867d0a3e 0x101c25d84d28aab 0xf4c1eb88ab028e 0x17ec2fa878909f2) (w 0x183c37386eb0aaa 0x8e434d84850456 0x91411a80830242 0x1bb428786fd09ca))) (q (q (w 0x1bec29482470dee 0x34437884d10a2a 0x58c33e851f0dde 0x80436689330c22) (w 0x48429c85c68243 0x134437785cf01a2 0x1b34287851f0de2 0x14e2090c9330402)) (q (w 0x1b3437785cf01a2 0x248c27e89330402 0x1a6c167890c8457 0x58c33e81eb0472) (w 0x2412242c5150df6 0x19f428a86fb059e 0x173c40e452982c6 0x158c2d6826101be)))))))) (q (q (q (q (q (q (q (w 0x1bdc49184fd1266 0x147c37884d10a3a 0x1ad4126818d02ee 0x1214294869b0fde) (w 0x48401b81630cfa 0x134411582010d9a 0x19f4154851f0de2 0x21c20640df82c6)) (q (w 0x68413340898112 0x58e24d89188243 0x46408b836100d1 0x8ae24d87c08403) (w 0x1bda1b0c14f0105 0xa7c0f144858a32 0x5641b044d1848e 0x14a60bd852686c3))) (q (q (w 0x155607b812d01e5 0x103a2b3c4c30875 0x13822d7c1070212 0x35c14545cf877a) (w 0x8d443380830517 0x17322fac2a7048a 0x1054473461189da 0x20761c084088dd7)) (q (w 0x1464455c4590ded 0xb4437d80df0df2 0x1846308858e91cf 0x60c12980a904c1) (w 0x23d60cb826684a7 0x223cbc7330f2d 0x19941a648ff8046 0x6442d0843e8ccb)))) (q (q (q (w 0xf2c3d849058346 0x71c21f80350656 0x24c0f343cb89c6 0xf1c1d047b183c6) (w 0x4c406c4909816e 0x244e02881ea921b 0x1da248dc51d0e99 0x1d4248ec50f0a3a)) (q (w 0x14743a149238a2a 0x147428a8766924f 0x24be1b0830a925b 0x24ce0c7819f0bd9) (w 0x170249dc85d0a15 0x1f1249ec18f033e 0x4c42bd493f8342 0x70c49782450106))) (q (q (w 0x25061728287050a 0x250e16282c90d2d 0x1b244a2c2c10d5d 0x17408d49479286) (w 0x78c00c81e89293 0x253606280089297 0x253e01880330511 0x17924a8c0c50bb9)) (q (w 0x21424a9c18f033e 0x152426e49558186 0x255e272850089bb 0x4de14481370509) (w 0xea24acc3f30745 0xe0c206495b8b3a 0x257e062826a92bb 0x25860e182f70509))))) (q (q (q (q (w 0x79a4b1c2e50509 0x12fa3d8c7b100aa 0xcaa4b2c07900aa 0x640f1432b806a) (w 0x12fc0e1823512ca 0x259e1f9868692cb 0x1f3a4b4c3f30749 0x252e4a581e3031a)) (q (w 0x1f3a43fc19b10fd 0x71c21f496b8182 0x6440d187ce92db 0x23404584d292df) (w 0xd9408780fe92e3 0x81410482bb013a 0x81602d80230032 0x1ae21abc3570721))) (q (q (w 0x1cec1a64391889e 0x12c06d80f492e7 0xec4483497580ee 0x155406d490781a2) (w 0x25de09d80f08aab 0x24e24bcc1f10571 0x73a49cc03b0072 0x1842e041cf82e6)) (q (w 0x37c37c497b823e 0xcb601a832c8df3 0xd3200fc35d003d 0x1bb41a6497d8e66) (w 0x2606350834c92ff 0x236a466c8cd11a9 0x125424f48d58922 0x236e24b8422893f)))) (q (q (q (w 0x226248dc51f1235 0x126418b4899893e 0xf2e14e83ca9307 0x259243fc23b10fd) (w 0xa544a04965852a 0xce63ef83389283 0x142244dc36d1135 0xac0da45098b4a)) (q (w 0xda61b4837c836b 0x1fc21bec36f0975 0x9c49c44bb853e 0x16961b68814804f) (w 0x12b625683490965 0x1692259c0071091 0x12c07645a59186 0x130423e4815854e))) (q (q (w 0x2372424c1f7091e 0x216249cc4a1091e 0xa5c1434859831a 0x126424588dc930b) (w 0x262601e80e4930f 0x9b40c981a50ba9 0x123c456498b8186 0x84c4c7c4a1131b)) (q (w 0x1acc12081a500c2 0x1b3416482c50d32 0x47a4c8c5190dc6 0xae202cc15900b2) (w 0x7c4105499388f2 0x26361af898c932b 0x83c10981710ba9 0x265e0608241022a)))))) (q (q (q (q (q (w 0x265a4ccc1930ba9 0xf9c456498d931a 0x266e1f486e2932f 0x1b8a4cec48b0849) (w 0x263434c8519059e 0x17524c6c0c30d66 0xae24cfc2b903fa 0x26863f481fb83f6)) (q (w 0x183436a82c50d9a 0x1e64cd899700f2 0x7dc107805d0fad 0x1b3434c8241091e) (w 0x265c03c82c5059e 0x1e64cd860d0daa 0x9b236bc4e50dad 0xb9c0fd49a38356))) (q (q (w 0x6ac24486da83f7 0x262c4cf85eb0d32 0x9b415082ff110e 0x266434c488784d2) (w 0x1b3413682c91322 0x1b9428e86e1110e 0x1acc1f189970a22 0xf444c6899b00f2)) (q (w 0x51c01d80e480f3 0x141410c85008077 0x26360308212910f 0x1e408c80fd1321) (w 0x4644d08100932f 0x1b54306808300f2 0x47c0348997115a 0xb24366499780f2)))) (q (q (q (w 0x266e28c86e30d32 0x3f404181f90ba9 0x183436a899b0fd2 0x1e408f80630232) (w 0x30c3594063932e 0x1a6428c86e3059e 0xafa031c06303f3 0x17c436b499783fa)) (q (w 0x188432085cf0bae 0x1b5e03b830b05ae 0xbfc456c99f1159 0x1b6412580910dae) (w 0x7e402c811f00be 0xb24366806300f2 0x1474370405f8d32 0x1b8a02fc52100be))) (q (q (w 0x17e02f80638a32 0x17e02f85110dc9 0x264402f89990f1d 0x7e416286b283f3) (w 0x7e636685190dc6 0x17408d898f0efd 0x1e430686d50fd2 0x92e0fc805f0482)) (q (w 0x304157885b0ba9 0x22b236bc11f016e 0x96c36b806500c2 0x1b5c4c586b28daf) (w 0x7e4125830b0a3a 0x17e03c805f0482 0xaf4086898f041d 0x9a4359407983e2))))) (q (q (q (q (w 0x1a6428c86e3059e 0xd840a7881f00f2 0x17c085860d0daa 0x88203cc05f060e) (w 0x1e40ac860d0daa 0x67c2ea407980be 0xb1437141f9831e 0x1b343c786b30a32)) (q (w 0xb24031422180f2 0x1aca031c0790d9a 0x1b344c882c51332 0x18c34c85190dc6) (w 0x17c18180790442 0x18e17382bc80bf 0x9da03cc2eb0571 0x118c38c422185b6))) (q (q (w 0x11a438a424b8eaa 0x1a32125c24b08ba 0x1b5e345868f088a 0x1b66225845d0eb9) (w 0x1b643a984510ea9 0x129c1a646d78dae 0x1b960c9878e8db3 0x17ce10784a10be5)) (q (w 0x274107835b071d 0x147418187e900ba 0x1402b81f3000e 0xafc099808280af) (w 0x6342d38055037a 0x7cc003800500ae 0x1c02e87e880af 0x169e1268846837b)))) (q (q (q (w 0x1a2a36cc4930db1 0x22b6267824b08b6 0x15a4c5c4e51019 0x15e0f980070462) (w 0x16460ca84a70b21 0x17ca02bc0570b7d 0x4cc0de80070466 0x263e0f982b9057e)) (q (w 0x7cc003823110b5 0xaac2714991837a 0x15e02b89998792 0x266e0ca86d90421) (w 0x5d202bc51f00ad 0xe4c0c6885b03be 0xe6408f417583e6 0x8c410541df873a))) (q (q (w 0x7cc15c81bd000e 0x26c0ef833a873b 0x25c10e80830126 0x5d436b4093878a) (w 0xae44c781bd1336 0x10ea04bc05703e6 0x24c1078097044e 0x5bc0de80070266)) (q (w 0x15c15f82b9073a 0xf9c1b2405783e6 0x1c0f982308127 0x25c2f986d6812f) (w 0x6f44c881f31336 0x1164347409b8b7e 0x7cc4cd868b0be6 0x7cc11880570d22))))))) (q (q (q (q (q (q (w 0x70442c4175800e 0x6f60de85be83bf 0x1f9c3ab845d0ec9 0x5d404b85f300ae) (w 0x6f44cd809b03be 0xa644b1405783e6 0x26e22b8718812f 0x1b0433c84610d8d)) (q (w 0x1a3c3f3876482eb 0x8761c9832a837b 0x1992113c29f0fb5 0x10e219dc6bb0f1e) (w 0x1cac1b2c37706e6 0x964065827a873b 0x263e151826690b3 0x1c9c28e84470e65))) (q (q (w 0x26461ce872f0936 0xd1c16782d30675 0x1a840ff81710696 0x2041a587371322) (w 0x1342040c72f0a32 0xb5c4c5433b8342 0x222644484e09323 0x266e28c82cf0e6d)) (q (w 0x12c44cd883d0d75 0x1a841a583470a32 0x222c02887de9337 0x222e4cd872e8fbf) (w 0x1f7e1d587df1111 0x192a444c88b0d09 0x14bc08680cb111a 0x5dc0bd81890416)))) (q (q (q (w 0x16920bdc6ff0c2e 0x77c280857f0016 0x9843958345013e 0xd9c2c9817b088e) (w 0x1a1411e86ff0c2e 0x178c2b285d70be2 0x139427c83d707a6 0x25fc04082bd049a)) (q (w 0x11fc1688665058a 0x126c39385d90f12 0x1cbc444849f1272 0xb7441583470696) (w 0x9342fe827b05ae 0x148439185d70f0a 0x1c9c288873b09ca 0x222424f89390936))) (q (q (w 0x111c395409f8e5e 0x1b5211ec1c702f7 0x1c9c342823d013e 0x6cc39788890936) (w 0x8f60cc878e813f 0x1fc11e80ff057d 0xb2c4aa866480ff 0xd1c0cc807f0dda)) (q (w 0x14843ef407f8696 0x1cbc342809f09c2 0x27c03f86ba813f 0x222424f89390102) (w 0x5ea03fc6850e5e 0x1fc24d87270882 0x1cca03fc72f1112 0x1fe397807f0a3a))))) (q (q (q (q (w 0x1732040c51d0e5d 0xae204fc4f1049e 0x1154395417b85ca 0x204399807f06ca) (w 0x20605e88ce80ff 0xfcc40689310815 0xd9e06188ce86cb 0x2632110c2550441)) (q (w 0x146439744418336 0xb4c42186648a5f 0x1a8418282cf0d76 0x135c120834b068e) (w 0xddc1b8807f0e5e 0x73203fc52f0e6e 0x105c0b6434782e6 0xd2e05a826482db))) (q (q (w 0xc2a1bbc16f115d 0x14be14b841782aa 0x41e08481070815 0x14922bfc2a10f51) (w 0x111439340d381a6 0x1c3c1e283330632 0xe741b98371089e 0x1134399437180fe)) (q (w 0x1fe1ce807f06e2 0x22321b8c2950509 0x13b41b4437382aa 0xa7614e84e2873b) (w 0x199230bc3f311e5 0x2372325c3e907ca 0x1a16325867307ce 0xd4620583510819)))) (q (q (q (w 0x1a8633883e90ed5 0x2334357849b0ecd 0x1b5604b86f88d77 0x1be2376c94b0d59) (w 0x1fc1a646ff8582 0x30419083a0869b 0x21ec010811e8e1f 0x1dba391c0650416)) (q (w 0x20a393c6b1059e 0x1fc3f4408380fe 0x1cbe03f881e8e57 0x1ffa119c07f0465) (w 0x1fc403473380fe 0x1cee03f88668e6f 0x1f5a3efc07f111d 0x1fc11847d780fe))) (q (q (w 0x1fa603f88448463 0xd823ffc07f1061 0x1fc4a0436180fe 0x17d603f85f4900f) (w 0x15a40fc07f125d 0x1fc2a3405780fe 0x17ce03f85f28a8f 0x204236cc07f0db1)) (q (w 0x1fc3ee481180fe 0x1f7618f834c80ff 0x20ae432886b0ced 0x732418c3e50699) (w 0x49c07241cd82de 0x12a424a897c908b 0x119c38c48658d5a 0xc6c1d0486788d6)))))) (q (q (q (q (q (w 0x129c249897c8637 0x21ee0e488ae90d7 0x1022387c3e70e1d 0xb443364889870e) (w 0x11ac23087149117 0x23ce254834c911f 0x10a2497c2d10ce1 0x128c1a649318fba)) (q (w 0x13ea49cc7c10922 0x116438a49419022 0xbe4146494b88ca 0x1d5422f871892ab) (w 0x7b4105494b9296 0xcc4b141ed856a 0x1bba15ac295100e 0x110a403c747058a))) (q (q (w 0x54c07b498d898e 0x10407b404d809a 0x267e0e4843e9337 0x54e12181530719) (w 0x1f3a121c3c301ed 0x122c4be438d8166 0x123c4be49a18932 0x20a4d2c6ad0942)) (q (w 0x10aa4d3c15d02a2 0x1be24d4c3230352 0x17d40f449ab858a 0x124c21549ad838e) (w 0x26c604a84d6935f 0xcd600c80230669 0x26ce0c7819f0f9d 0x72e0e582f70519)))) (q (q (q (w 0xbde44383450a01 0x26d60cb81ab0f9d 0x28a44ec36b1139 0x5144ae40fb81f6) (w 0x257647386f2828b 0xae24dbc1a50bcd 0xe920b9c28d02e6 0xb41d4486390c6)) (q (w 0x53408b49b98052 0xc3c4ac8700829b 0xa1410f81ce92b3 0x179a4ddc2b9039f) (w 0x13824dec1ab032e 0x67c2f349bf90c6 0xe4436249c1831e 0xfcc1d783a49387))) (q (q (w 0x23e047840c938b 0xd320a6c0fd0299 0x271e3e089830916 0x272634f844f0d55) (w 0x272e337844f0cc5 0x1f7245dc5411175 0x2ec3e749cd8922 0x274601780f2939f)) (q (w 0x1444e9c319066d 0x14e629c85ac93ab 0x275e0d581970b6d 0x23aa045c08b011d) (w 0x23e21f843902de 0x1c5c3af84570e35 0x65c0d585d091d7 0x276e0d2826c93b3))))) (q (q (q (q (w 0x1ff24eec1a50ba1 0x1e7428247fd8326 0x22f23cec4f10442 0x4cc07f40b98172) (w 0x1fd44ee82668267 0xd344248742917b 0x14c24eec7410d46 0xfe41a285c506fe)) (q (w 0x20443cf49df86d2 0xae409982be93c3 0x20c447984fa8267 0x1c2c27288c291e7) (w 0x1c3c0fb834c9187 0x278e02b80090572 0x20761f983ad1039 0x26524dbc9b704d9))) (q (q (w 0x70421f49e5845e 0x1b7c22786d093cf 0x27ae1c9871c93d3 0x1f12196c42f0659) (w 0xfc428249ed8f2a 0x12a427d49ef89de 0x27ce04480e493e3 0x22224fac4a309f5)) (q (w 0x1666298889b0b32 0x1332152c2a504d1 0x2fc2db48898446 0x226e32c867700ae) (w 0x27d24fbc0bf0bd9 0x1e6c40c49f587d6 0x27e623983448f37 0xd324fdc1970849)))) (q (q (q (w 0x64c2db49fd891e 0x18124ffc677034a 0x27fc0cc818f033e 0x275e0d089d68333) (w 0x27fe32c819f0b95 0x17b24d9c9b30d21 0x1a42500c1970356 0x64c3e74a0388ae)) (q (w 0x12c07b4a05834a 0x28260cc8266940f 0x22ca152c9f70549 0x1f3a4fbc4a70926) (w 0x8a2505c11f00c2 0x87c1a3422983e2 0xd1e24b8986843f 0xd2a456c32f1159))) (q (q (w 0x106c35d434b8542 0x23ae0e988ea8d77 0x227240ac15d1029 0x15c4bd402d805a) (w 0x1bae18886ea913b 0x26b23cec2db0f39 0xdbc4ef497b852a 0x81603b8204930f)) (q (w 0x27fa2ccc8230b31 0xe3450548238fb6 0x1f6c43c87a4935b 0x1e96148826704d2) (w 0x18e243cc8430c71 0x4b406c49df93c2 0x108c19181ac825b 0x27fe06085dc835b))))))))) (q (q (q (q (q (q (q (q (w 0x283645b89f50699 0x23fa4cdc0bb1335 0x283e2128423133e 0x284619180bb0741) (w 0x24c2509c0bb0635 0xed439e4931933a 0x3142f6473d8776 0x285e06285ca942b)) (q (w 0x47a50cc0c10bcd 0x3443a34a1b8182 0x206e068881a943b 0x287e22784510d01) (w 0x1c42510c08f0f5d 0x1cf4389873d0762 0x1cf606285e68e27 0x282a24cc4990845))) (q (q (w 0x3143e74a0b80ae 0x289647b828c9447 0x2832513c8b70699 0x1e6c48a4a2987d2) (w 0x282a3cdc617108e 0xd44f64a0b92d6 0x14c00c87c49457 0xc6419b8333012a)) (q (w 0x17b40c986aa8033 0xcce02b85d080a7 0xf1400c43378d52 0x28be3cf8668945b) (w 0x3441d883f30f35 0x28c650282668f37 0x28ce2f8898b0e89 0x4ca3d0c3b10f41)))) (q (q (q (w 0xd441c34a3583ee 0x28e600185dc946f 0x1cd251dc9d704d9 0x5b2462c8c509ca) (w 0x11ec47b416d83de 0x1c0430e87b283df 0x2fe05f89a28c3b 0x18724d1c86b0d59)) (q (w 0xd6c021461d8e42 0x11ec11184c88087 0x20ce41984fa8993 0x1d5249ec93d04cd) (w 0x127646a849d091a 0x127c44c848d0d55 0xae4111850a891b 0x1b64215422385f6))) (q (q (w 0x6260c485289133 0x1d5a294c3470ecd 0xf9c1a64a3d8f2e 0x29061d88744947f) (w 0x282a24cc7dd0931 0x124c2124a0b80ae 0x291602b85e69487 0x21123d5c6d90f55)) (q (w 0xa3c14248458246 0x29260b78284948f 0x1722121c0bd0485 0x2742525c5d1088e) (w 0x155407949d18062 0x15560cc88d081e7 0x1732526c5150d59 0x39400680b10142))))) (q (q (q (q (w 0x35401640a181c2 0x220a06ac3a50746 0x29461d88a4f87e6 0xd324a2c2c51289) (w 0x7c40314a53862a 0x8c4107406386c2 0x1cac4c94a5583ee 0x296628c865294af)) (q (w 0x2252dc78f0c71 0x47a52ec05700c2 0x23d44a84a5f8186 0x29861f983a891eb) (w 0x13e2531c0570c79 0x1e82532c4e70902 0x1f2422045398a72 0x3144ed44418406))) (q (q (w 0x52e043814a93b7 0x5dc0c387c903d5 0x29a6056890694cf 0x1b1a471c4f111c5) (w 0x29ae37c876b058a 0x1b8a536c0ff0579 0x2f40784a6f85a2 0x1e34168813b0d8a)) (q (w 0x16c443489350cde 0x262c1d685f90a92 0xf24155892707e6 0x246c38c850f0ed2) (w 0xaac1c985150ece 0x1440f348698a3a 0xf9c18a890883cf 0x249e01683a8862b)))) (q (q (q (w 0x46a49ac0b7023d 0x18450d4a7180c6 0x29ce02b85d11437 0x19b437a815b07c6) (w 0xb3c16882c50d52 0xddc2e84a758ec2 0x99a1bbc021017a 0xddc46749d993b2)) (q (w 0x73a1bbc28f04ce 0x1d4a0e7c2b90f4a 0x210c33647a593b2 0x22f435489d985a6) (w 0x29e61f4866c94ef 0x29dc3b085190ee5 0x14544ec87608ee7 0x22f435487730ebe))) (q (q (w 0x4f407047738f4a 0x6dc49b413d819a 0xe9c194802d0b0e 0x4f423580e30072) (w 0x1a3209ec0d10282 0xa8c3af829f08ce 0x4941d241418ee6 0x14dc2eb859b01c2)) (q (w 0x17aa066c0cd0bc6 0x14843ae412588fe 0xff411143a78282 0x1e5428884ac8f4b) (w 0x11843a948bd8f1e 0xb4c33685d1017e 0xae40fb81fd0d52 0x1d7c17f829f0d1a)))))) (q (q (q (q (q (w 0x14c20fec7730546 0xd141eb840f028e 0x17141f883f7130e 0x140c42a85c587f2) (w 0x7f437a82d905b6 0x133c3c285f10b62 0x139429185d70bc2 0x1c1431384f309c2)) (q (w 0x1b7414f868d0e52 0xe9c3a583bd06ee 0xa8432882a30ebe 0x7f627e846f0ee6) (w 0x1d723dac4f10f69 0x1d8428c898788ce 0x1d7c14f868d03fa 0x261a0fec7730546))) (q (q (w 0x1a340fe87630a22 0x1dcc151875f053e 0x13a41e984f883fb 0x261e41884fa89d3) (w 0x222426b83890699 0xbfc14f87170572 0x1d7428881fd060a 0x1dcc151875f0282)) (q (w 0x5c415c41fd88fe 0x297c00e85d11113 0xf441ed866d0f1e 0x1d2c1de81fd0bd6) (w 0x1944151875f074e 0x1dcc18382ff0542 0x14643b085110ec6 0x14ca0fec1410eba)))) (q (q (q (w 0x1ed428185c508e6 0x1bd412a82d905b6 0x1e142f885b103fa 0x13942eb85d90bc2) (w 0x14443b0876309c2 0xef40a0875d0a32 0x1d7c34683a70e96 0xa84151829f0ca2)) (q (w 0x1ca438286270ee6 0x27f20a0c3770dba 0x43410741fd8942 0xb661b0806303e2) (w 0x15c10981a90ba1 0x17421bbc49b0482 0x15c1bb83a780c2 0xb1433686a90dea))) (q (q (w 0x50436182d1059e 0xddc28c876086ef 0x7f422043778ea6 0x19b435480570ba2) (w 0xb1416882cf0dea 0x1d840a086c3099e 0x11841bb45038a32 0x140c346851d0ebe)) (q (w 0xd340308a5486ef 0x15c31483e70ba2 0x19b405983328a07 0xb3c16886f50d52) (w 0xcce0a086c3058a 0x7aa313c10b00c5 0x1aa2346c051054e 0xb3436146dd917e))))) (q (q (q (q (w 0x283433686dd0282 0x1c161e389d48dbb 0x3a64d380e90fc5 0x5641b0872b12f1) (w 0x1aa2394c62914e6 0xb1437a8729059e 0x1b743b081410d86 0x1b0c36e87611116)) (q (w 0x66c4f246dd8282 0xddc36e87748ea7 0x32416b89848dbb 0x166c2f883a51316) (w 0x14543af475d87e6 0x15c1d346dd8dba 0x1bd439486a8874f 0xb4416282cf0cda))) (q (q (w 0x1b743b081410d86 0x1ca628186a88dbb 0x1dce41c88f1106d 0xb3c33687290de9) (w 0x1b0c3b082d1058a 0x1b5a394c6dd0282 0x124c118820b0336 0xd7c1a6833708f2)) (q (w 0x1bd435483a70e52 0xb4416282cf0cda 0x50436186290ec2 0x1d0219bc6dd06ee) (w 0xfa433681430f42 0x16c4286876307a2 0x1d7c1de84e10bc2 0xcde36e83370a2a)))) (q (q (q (w 0xd32394ca790db9 0xb0c35486f5146a 0x1b0c3948103059a 0x1ca636e83e50282) (w 0x1b5a281c5030db9 0xd7c1a6849306ee 0x1bd416786a90a06 0x1b74168866d058a)) (q (w 0x50436187290ec2 0xd340fb820b0336 0x1fa42e8850306be 0x1aa402b83a7029a) (w 0xb3c199866d0dea 0x1ca43b082d1058a 0x1b740a086c30c52 0x269a199c3370ca2))) (q (q (w 0x29d219bc7df1026 0x1b0c199874b0a36 0x23dc14241418282 0x26e04d868e8667) (w 0xdde3c288470c3d 0x155c05480cb01f5 0xb8c2bc85770a4e 0x25543068613004a)) (q (w 0xcc00380030b82 0x1d403e885f0062 0xc445c40cb80f6 0x12a42d440fb8066) (w 0x183407d894e874f 0x179c1d7861e81f7 0x146c00380030a07 0x2dc16885ca8a4f))))))) (q (q (q (q (q (q (w 0xc018815f01de 0x18d41d5802f000e 0x2742293c6090a4e 0x149c2abc0bd0542) (w 0x1c00183b70756 0xede00380030a06 0x140e168850d0c69 0x149e05b815501dd)) (q (w 0x172a2bbc02f0062 0x1c00185770a06 0x176c2d445038c12 0x1d400183e510a6) (w 0x13ec24a83a68aef 0xb340bb86050aee 0x159400380030fda 0x3ec1db84e10bc6))) (q (q (w 0xc1c07743a78206 0x18d41d380a513a2 0x217c017803105a2 0x13842eb85f10f6a) (w 0x1d403e80fb076e 0x149c2e5457780f6 0x140c31b83f30aee 0x179c01780310c12)) (q (w 0x140e30f80070006 0x116431489210c59 0xcc41d8625088e 0x155c2814527806a) (w 0x38420183a48a07 0x175c2cd80fb01a2 0x13222abc5e30a6e 0x1704288850b087e)))) (q (q (q (w 0xc15c83a507e6 0x132601a8033000e 0x166c00380030bce 0x1ec1fe82d70c3e) (w 0x5ac05487828aef 0xd34299860908de 0xe84302835d0a4e 0xf5c1e984eb0592)) (q (w 0x17042868635023a 0x40412a84cb04f6 0x39400685770f86 0x1864012813b02c2) (w 0x175c3c280750c26 0xf442ec85e30a6e 0x187c2ab80a501a2 0x138403d80030bce))) (q (q (w 0x1c2818a39076e 0x4642e5416b81f6 0x170428686350596 0xc3e181010996) (w 0xd7607d807b000e 0xd7416b859b0991 0x29403d83fd02d6 0xf4430f80d10aae)) (q (w 0xedc27085d70f0a 0x179c07d85031472 0x1a20b5c0070006 0xd761b185a9092a) (w 0x42a681090161 0x96420180e5001a 0x211c48a85a704ae 0x3ec0688613004a))))) (q (q (q (q (w 0x1c00185e70c3e 0x179c30f855702d6 0x175c2cd87850006 0x28e427085e30a6e) (w 0x61db80070a06 0xb2c42f82eb10e5 0x1f403d80750206 0x10fc1938140801b)) (q (w 0xa7c0d788090c2a 0x9a413687790a4e 0xd401980070006 0xedc27085d70b36) (w 0x115430140b181f6 0x26340a08269053e 0xf9c2d480350066 0x18d400685cb0162))) (q (q (w 0x28e400185e70a1a 0x18da006c0070a06 0xc2f3800d12d2 0xedc27085d70b36) (w 0x140c51c80fb01a2 0x3443d1400d800e 0xedc27085d70163 0xcc221416b81f6)) (q (w 0xc7c1d04257806a 0x172c24183e70c4a 0x143431a82d109f2 0x26342ec87890b52) (w 0x130c31680350066 0x17041db84e104ae 0x4006860902d6 0xc2f385031472)))) (q (q (q (w 0x51c2074259800e 0xb14273886f06d2 0xfd41f7850d0c6a 0x130c3168259074a) (w 0x184c30c802504ae 0x8542f085b10b36 0x169c068824d04f6 0xedc27085d70f0a)) (q (w 0x18240b585c101f6 0x140c51c8001001a 0x600380030bce 0x189412bc0af11f5) (w 0xfbc30a80cb13a6 0x1de41d2832707ea 0x8542cd8035005e 0x93413d81bb0b4e))) (q (q (w 0xb1407d80d10f0a 0x504534850d0c6a 0x18240b585c10002 0x175c00185e7001a) (w 0x13842f185370aca 0x140c51c80fb076e 0x187a000c61f000e 0xc2f3863702d6)) (q (w 0x3600385031472 0x21bc28482b30145 0x8540b28087001e 0x169c13d80e301c2) (w 0x13f430f80d1019a 0x182412687ed001a 0x1e140018619004a 0x178c29b85650bae)))))) (q (q (q (q (q (w 0x1c2818a3909c2 0x3605280fb076e 0xc48380c30b95 0x187c05280fb000e) (w 0x14dc00185e7001a 0x140c51c84e10bc6 0x600083b7000e 0x1822006c14713e5)) (q (w 0x18b413d824d0676 0x113452584330c06 0xcc003800308aa 0x1de43c2842f01f6) (w 0x13842eb859b01a2 0x179c07d83b71472 0x10fa043c0070006 0x28e31480350066))) (q (q (w 0xa7c4214087810e 0x8540dc802c8197 0x336068884704f6 0x187a0b2c1a7135d) (w 0x5ae2bf8087810e 0x16a212cc3e70b51 0x96612c811f00ca 0x1884153846b0c05)) (q (w 0xb442e580b702aa 0xc137807b005e 0x21c1e38615000e 0x3ec0b586090002) (w 0x24d41ae879e8567 0x1d4001815507d2 0xfcc1c088c88677 0x217c1d381070b5e)))) (q (q (q (w 0x1d419d85cb0586 0xc2f3807d00f6 0x187c1e38615000e 0x17842d88001010e) (w 0xedc0b5860909c2 0x1382000c2b30c6a 0x1484316407b876e 0x21e301846700fb)) (q (w 0x5ae0af82a10485 0x175c2cd83b70749 0x5ac51c80d100f6 0x3ec003802f0002) (w 0x115409e42438c3e 0x184c012883b014a 0x175c2cd8785076e 0x28e403d85e30a6e))) (q (q (w 0x3ec003800102d6 0xcc3e586030c3e 0x112c09e42b3805e 0x1e141db8613004a) (w 0x178c29b85d70b36 0x120c03e413d81f6 0x189409e810909f2 0x18143e582b30c06)) (q (w 0x28e430f803305a6 0x17643c4802f02d6 0x1c2e5800100f6 0x15f42d5407d8006) (w 0x4a410a831305c6 0x13941e6884704f6 0x172c165807d09b6 0x175c3c284010006))))) (q (q (q (q (w 0x5ac51c80d100f6 0x3ec003802f0002 0x21a03dc2430c3e 0x403d8843053e) (w 0x1f628d863480f7 0x55a03dc00100f6 0x1f2018c02f0062 0x1ec3048001058a)) (q (w 0x21e00380030f86 0xc2084c87704b1 0x38a018c3c3016e 0x186401280e10296) (w 0x940528108804b 0x14dc200861f01a2 0xb7416f81030bc6 0x181416b85130c6e))) (q (q (w 0xddc0ad8003059e 0x175c00380311472 0x146c31a83b709c2 0x18241268001010e) (w 0x1f2012c0fb00f6 0xc01285cb05a2 0x1ec3048001000e 0xbc15487be8003)) (q (w 0x9600086310066 0xcc22b843f0c51 0x147c3184031806a 0x1df40a040338002) (w 0x1f621784cc80f7 0x1dd2043c4c30281 0x10e40a040fb885e 0x4a621f81408213)))) (q (q (q (w 0x50209ec43b0281 0x10bc0e8414b887a 0x5ae0e3814082af 0x5020e3c4c10281) (w 0x13140a041d1898e 0x7260e48140842b 0x5020e0c1c10281 0x10bc38b41c5838a)) (q (w 0x96644081408487 0x502159c8e50281 0x23b40a042e38ffe 0xcee45a81408627) (w 0x5021aec7d50281 0x228c0a04377905a 0xe9e1e581408703 0x5021dbc9050281))) (q (q (w 0x21240a041df83be 0xf3621786d68797 0x5021f7c97b0281 0x20fc0a0440f933e) (w 0x10e643d81408867 0x5020e5c1cb0281 0x10bc4dd408f811e 0x10f621788ea8877)) (q (w 0x50221fc9e70281 0x283c0a0444392da 0x130e41481408983 0x502262ca210281) (w 0x10bc0e741418ace 0x96012862c839f 0x16da000c0010c61 0xc600180070062)))))))) (q (q (q (q (q (q (q (w 0xd4017851d0671 0xc42d983c500ea 0x1c00180330002 0xbc4018000805f) (w 0x422785b28003 0xc01780250146 0xe0048001800e 0x102a003c51d0701)) (q (w 0x1b7a004c3f70ab2 0x24a012c65f00be 0x814041402f8642 0x1c8c109877f03e2) (w 0x18407e810f0fd2 0xc6000835906be 0x1b12019c35f11b1 0x824136803585a2))) (q (q (w 0x11e43b3822303fe 0x17e00287b70cde 0x1d9c02f80c50069 0xb4c355405f8cde) (w 0x24e3b381f300eb 0x19bc049805f0bd9 0x1643d2808280bf 0x1b12049c0010182)) (q (w 0x1aac45e80a3859e 0xd7c04985ed00ae 0x1d9c02f80fd11b2 0x20a02fc00108f2) (w 0x439540838002 0x7fe000872e8127 0x1cca102c0010465 0x439b42238002)))) (q (q (q (w 0xc86000873a8467 0x1f5a19cc0010fbd 0x411843598002 0xfde00087e88463) (w 0x2402171c00105c5 0x41b0442f8002 0x131e000877a86c3 0x207a264c0010be9)) (q (w 0x42a344cd8002 0x1fe000807e89cf 0xfba275c0011299 0x44d343ef8002) (w 0x142600087f28a07 0x27b2293c0010f71 0x44f145478002 0x130600084c08a9b))) (q (q (w 0x29722abc00111fd 0x403145598002 0x159e000879480c7 0x1e422bbc00114ad) (w 0x452a457d8002 0x16a60008a708b4f 0x189a16cc00105b1 0x407445ab8002)) (q (w 0x6000833681d3 0x144c03c805f0575 0x17e37b82eb0a1a 0x12b219bc2d10ecd) (w 0x28541368a010412 0x82600283370d8a 0x19ba2d7c4a711b1 0x2fc05142098412))))) (q (q (q (q (w 0xd840f886ab095a 0x1d9c46c8363023e 0x82401980c108f2 0xf9446c420988f2) (w 0x176e23c88d88ba3 0x14543b284470279 0x12a424e88f710ba 0x82423c80050bb6)) (q (w 0x1b1416686aa8413 0x84062866f0416 0x1a3a2edc0c10036 0x9e435581b310fe) (w 0x175c3c282cd0bfa 0x2c39687070b9e 0x188213cc24d010a 0x1b1413c86530082))) (q (q (w 0x176c02c82690cde 0x24c17483030602 0x1b7c15c82d705fe 0x14543b288cb02f6) (w 0x21a432940418ba2 0x69425642798eca 0x1450a826d1402 0x30401980588bb7)) (q (w 0x1b1404983370cde 0x82402082b90bb6 0x10606081328067 0x1d0a02cc0590aed) (w 0x1d9c4c982d71316 0x1d3427c85e90be2 0x4cc02c83d107c6 0x1d9c020876909ca)))) (q (q (q (w 0x30402c404188fe 0xcc020813307d2 0x65c3c740338412 0x1aac25682cf0d8a) (w 0x1d9c2f6813300ae 0x1e6c3a1404188f2 0x166465817b0dbe 0x141c10b845f01a9)) (q (w 0x1e142cd85f10bfa 0x1f441d783f30bae 0x1b12104c4470e86 0x194c13c82090afe) (w 0x10424e88cb00b2 0x264c2bb82d7010a 0x1da423c817b0dbe 0x29441a866e8083))) (q (q (w 0x12bc3f682cd06c6 0x106c2468203030e 0x1663e885e30aca 0x5ec14b80010665) (w 0x1d0c02c86df05ca 0x1d94465857f0d8a 0x289202cc5d10a2a 0xb942bd817b121a)) (q (w 0x1d0c1f988830dbe 0x173c2eb859b077a 0x14543b288cb0ca6 0x10424e8059093e) (w 0x17c3b486f70066 0x14c10184ac80b3 0x1aaa029c2671402 0xb44167866f00ae)))))) (q (q (q (q (q (w 0x14c36285ed030f 0x4ca029c7670066 0x1d9a104c1f300ae 0x12b20c3c5ed030e) (w 0xcce3fc826d1402 0x82a03ac0750ecd 0x1b642558363060a 0x98c337807503e6)) (q (w 0x61c36283330186 0xcc02985ed0082 0xce02f86f700b2 0x26a020c23910b5) (w 0x1b12029c2a30242 0xb14496405f858a 0x486499826680eb 0x1b1402984490ea9))) (q (q (w 0x1b7a029c71905a2 0xab414e865301a2 0x138a029c053078a 0x14c1d341878552) (w 0x1b12029c7430cde 0x14c1b3807580ea 0x1b7c40086f7125a 0xaa4064874301a2)) (q (w 0x14e0c383c90ca6 0x1fa0c3c0d70105 0xa2c03f426381fa 0x24c15d428b8602) (w 0xa2401b88b0853b 0x286201bc16b00f6 0xcac094407b80ae 0x261c3cf8a348513)))) (q (q (q (w 0x19a416186f11022 0x27a156c8110f3e 0xab43a843338826 0xcde05b8834855b) (w 0x140c0ae82ed0445 0x12c190822285db 0x12ae24887c0891b 0x1d2424882cd145d)) (q (w 0x12b628c874d08b2 0x1a222bbc4671195 0x11643a745d188ce 0xc7c25184228bb7) (w 0x12b41a685db0e92 0x248c3a8874f1196 0x257a156c2ad0d4a 0x89c256c5e71382))) (q (q (w 0xab615686bf053e 0x176e21489cd0849 0x26da24bc4970849 0x15dc3a845f58ff2) (w 0x1d3a156c2ad0d12 0x1a92156c2ad1246 0x159c3d7457785a6 0x1fd439e82688c07)) (q (w 0xb4c42186688c13 0x1824352460d855a 0x16a2304c2a30c1a 0x8c41fb820701fa) (w 0x18360d981288b53 0x10ca309c32d0e09 0x5ac14a82490642 0x1a9416782ac8493))))) (q (q (q (q (w 0x18560ae82e28867 0x281a30cc9830699 0x17443a7461f82ba 0x26f435f45d18c12) (w 0x63c42846218866 0x63c0e084d08c4b 0x15de2bb82ac89a3 0x10cc35f86210f1d)) (q (w 0x1d3a310c5770cd2 0x10cc35f86091126 0x189425646098c42 0x19a40618609053e) (w 0x10ce21986bf0aee 0x842148c29104d5 0x10ca108c1f70926 0xb141564577948a))) (q (q (w 0x182411e86be8c13 0x7f416c423d8866 0x7f421946218866 0x82c0fb8a3e83fb) (w 0x179c0cd80611436 0x189621980570472 0x18c08687530bcd 0x1894219805706c2)) (q (w 0xab2031c23d0de2 0x8f6031866905a2 0x8f435f829f0959 0xb443f786be847b) (w 0x6340f987eb0122 0xab411e80050082 0x18c33484330472 0x1416586f0800b)))) (q (q (q (w 0x160318669055a 0x10611d822f0105 0x53c1b083f71329 0x8be118820a80c7) (w 0x18a05cc2a10171 0x156408f85770352 0x8ee21980571432 0x124c21782310419)) (q (w 0x10cc11d8a3f03ee 0x8c422e87488463 0xb4433480050d12 0x8c615682c50de2) (w 0x8ee50d897906c1 0x8c435f80050ba1 0x30c16586688463 0x1ec378423d8d7e))) (q (q (w 0xab416882c50cd2 0x1154344407b8866 0x8c448d874f000a 0x8c40fe874c800b) (w 0xab4304823c83fb 0x1cf40fe87fc847b 0x10cc120807b0d7e 0x8f437882310e9a)) (q (w 0x7f62fa86be80f7 0xf2c51f8a1b0bcd 0x19a437880570c42 0x90400282d1058a) (w 0xab421982310e9a 0x16219807b03fa 0x4241c084770845 0xbe01781b080f7))))))) (q (q (q (q (q (q (w 0x1c8201fc03f1089 0x147c39841fd8746 0x8f606883a88463 0x1ce2156c51f0009) (w 0x1e642fb88c50a1e 0xe4c39087130746 0x8c428a836d06d6 0x10ce4cc864909be)) (q (w 0x152439083b10479 0x1ce436989570bf2 0x145439a850f0532 0xdbc1b58231000a) (w 0x266432484df06da 0xecc39042318866 0xd76195835c847b 0x13842eb859b03f9))) (q (q (w 0x1cc40fec36d06d6 0x8c4398823d0462 0xc5e2518316847b 0x121b5c3c10009) (w 0x56c002436d8a36 0xdbe289800482b7 0x121e0c5170009 0xf0c00243e187c2)) (q (w 0x10ce29080048787 0x121f1c3e30009 0x57c00243df87be 0x16208800482bf) (w 0xff21fdc40107f5 0x10041c743fd8802 0x5862008160871f 0x284a200c4010a45)))) (q (q (q (w 0xa9c30f4411878e 0x4be0978928895b 0x1c0a003c50f000d 0x1872289c6830afa) (w 0x11642894517875e 0x8f4398870d08ce 0x1c4037806d0462 0x8f61a0833f067a)) (q (w 0x1cb2289c15f01e1 0x7f211ec433047a 0x1c4037806d0a2e 0x8f41a0833f067a) (w 0x1b4118873080db 0x1be1968a2c80db 0x1a02038c103018d 0x1b429540c788ca))) (q (q (w 0x8c6036858e83fb 0x1ca11ec06d0a79 0x1b429f407380da 0xcfe0368530867b) (w 0x16021a0c06d0b25 0x1b4296451780da 0x147e03687b28a37 0x21ba290c06d11a5)) (q (w 0x1b40da452380da 0x14ae0368610836b 0x522013c06d004d 0x1b42a1414980da) (w 0x14c603686ea8a5b 0x171229ec06d1141 0xb0c31c406d80da 0x150e26787708a7f))))) (q (q (q (q (w 0x1d6a2bbc01501c5 0x159c135458188c2 0x271c38f458f817a 0x1604233846b0ed2) (w 0x164e0b885568b03 0x2674412848b08fa 0xcac084448b838e 0x174604982b88b8b)) (q (w 0x24f22f3c16b06ed 0xedc3e245f5853e 0x17e61f38972876f 0xd84173823b0b81) (w 0x8ee2fc8057113a 0x7c41ad809d0105 0x8439180170426 0x19408d80fd0b82))) (q (q (w 0x8ec2d5897300ae 0x4f200bc5f90b52 0x11dc0fd81cd08a2 0x1a542d3848f0ed2) (w 0x184117817b0336 0x15c00b85c103ee 0x10ac11f801e802f 0x7dc2498211041a)) (q (w 0x60405787ec803f 0x1bf400b8674813b 0x13cc16282d10e4e 0xa540b58962802f) (w 0x1acc421865e8303 0x172c0d2895e839b 0xfcc04541fb8fea 0x23604684088117)))) (q (q (q (w 0x6cc19284370295 0x206425a82770746 0x1e142cd85f10a0e 0x1f42108c3f3075e) (w 0x99a108c2110bae 0x8ee349822f92a6 0x3142ee82270c75 0xf1c07b4277817a)) (q (w 0x1464362435b80a2 0x1ae438286c0886f 0x13aa2d5c63f0cf2 0x170614f82690fb6) (w 0xe6c1ca89770815 0xcc44884fb07a2 0x296415385190576 0x1a3a1cac3f3075e))) (q (q (w 0x113424283950a32 0xebc27085e10b62 0x9bc10882db05ae 0x136421a88ee872b) (w 0x166c1f983a3086b 0x9cc1d244858be2 0xe5622a839484e7 0xebc1ca80d1137d)) (q (w 0x218c2e7439587e6 0xfcc1d785f981a2 0x10241ec81488c13 0xdf41b483d986a2) (w 0x14643f34369896e 0x11844668425096f 0x205c52c461188ce 0x18440be84fb11ae)))))) (q (q (q (q (q (w 0x1846233846102ee 0x6cc13a890f0295 0x11cc20c85868c3b 0xe8c2e6832902d2) (w 0x13fc30e81db0b36 0x178c2ad8395096a 0x8442eb859b04e6 0x224045846b08c2)) (q (w 0x13842f085b107e6 0xf443084169875e 0x161c28b837f0812 0xe8c13a832903b6) (w 0x23bc27784ed074a 0xfcc045808902d2 0x17c430483950422 0x17842d885e30ab6))) (q (q (w 0x13842eb859b12b2 0x11ac06a846b075e 0xebc27085d70b36 0xe5410882dd07e6) (w 0x41e08387ec82d3 0x175a046c08d0815 0x9d61d783f30676 0x9d218ec1a30639)) (q (w 0x1384108839509fe 0xcc41ec4275875e 0x13ea198c02d0a7a 0x119419dc3d1093a) (w 0xdfe1d7808d08be 0xd544b884210675 0x161c28b835106a6 0xcc4046837f0652)))) (q (q (q (w 0x136427784ed0746 0x25644dc827511de 0x17c42dd85b10a8a 0x17642f085df0b36) (w 0xfcc1d784e10bae 0xe5410882dd05be 0xa7c31d42758c12 0xcee13383318542)) (q (w 0x116432387c50c9d 0x5dc28c865308ca 0x1a043e2868a86a7 0x1464347846508b2) (w 0x5dc2ed435582ee 0x3243e6437f84ea 0x6cc0e287810a06 0x5dc38a805103ce))) (q (q (w 0x119422c837f0d82 0xd4c1aa82a70f0a 0x18240b481770676 0x9d41d784e10bae) (w 0x34c2de437f872a 0x11b43c0818502f2 0x1a3453381b30f92 0x5dc38c805103ce)) (q (w 0x252c02c842481a7 0xdfc21b80d3065e 0xa9c4dc87850a32 0x5dc19d835306aa) (w 0x2564304816905b6 0xebc27085d70b36 0xfcc108839504ea 0x5e62ce87a081a7))))) (q (q (q (q (w 0x18fa0c2c35f0699 0x166c32e8909149e 0x13842f585d707b6 0x1b241d787c108fe) (w 0x4920f3c31901a6 0xebc0f387c107a2 0x1002092c0d30d92 0x79e153830b048e)) (q (w 0x23424184870b31 0x52213aca650bd6 0xca42068a6101a2 0x16542c584bd070e) (w 0x8f419f837d0a3e 0x294c484423d87e6 0x187413d80d10c7e 0x12d4139846f097a))) (q (q (w 0x116435b82dd068a 0xf4c1eb865d088e 0x23bc13a83d107b6 0x166c2f887890b62) (w 0x175c2ec85e10f0a 0xb7c1f983af09c2 0x1b04272821105ba 0x34c364832f024a)) (q (w 0x147a092c6b70c0e 0x414238837b079e 0x1e340a285eb0812 0x13941f983af07b6) (w 0x2344418148820b 0xb7c1f983af0816 0x9ea0a2c21105ba 0x147c06884bd0c3a)))) (q (q (q (w 0x1adc16e82df0292 0x9d625a82730c0e 0xcee0f3846b0cf1 0x4ec13a81470c7e) (w 0x1e1416b84fd09be 0x5141eb83d307e6 0xb7c16e85d9020a 0x13942f888ef0422)) (q (w 0x175c2cd85e10b62 0x49435c83af09c2 0x34c36486b70c0e 0x137c0aa833a84eb) (w 0x18fc06880a08677 0x147c2a584730676 0x9d420683830a42 0x14dc16b83f309fa))) (q (q (w 0xf5c1e9865d0bc6 0xb742ec8105028a 0x17c4477821105be 0x166c2f085b109ca) (w 0x1ae41d784e10bae 0x1b2435b8607024a 0x220c32b40a181a6 0x9d626f8400824b)) (q (w 0x9d219dc4fd01a6 0xa8420b427589fa 0xd142fc8656868b 0x19cc15d80fd03fe) (w 0xfcc1d789570df6 0x84416d80d305ae 0xd56421865886a7 0x17da1bdc2470615)))))))))) (q (q (q (w 0x17321bfc3af0a6a 0xf4c1eb845313f2 0x16c427f82dd028a 0x9cc4dc89590bc2) (w 0x84427085d70b36 0x4940a2c3af07e6 0xdfc1a984cf01a6 0x175c2cd82a10676)) (q (w 0xcee1d783f309c2 0x210a1a9c46b0cb1 0x208c133437f8676 0xdfc23583530707) (w 0xb4c0cc433b8676 0x74c11d837f84ce 0x26e408289568477 0x166c2f885b112b2))) (q (q (w 0x4162eb85d90bc2 0xdfe19d846b06fd 0xdfc1c3c46b0d25 0x8ee19d80d30476) (w 0xebc1f9810509c1 0x3440a18988820b 0xa8414f86570d26 0x13842f18537020a)) (w 0x84416e82df075e 0x41611d833b01a6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,102816619536537),(1,1327236),(2,8191345279406278180960),(3,136904902754406),(4,945892580172179104599559045151),(6,871594416043372474616028250129),(11,139646433468469),(12,8449581673792694190232),(15,8671001141774105477276),(18,100063074762780),(19,163424709797464981081071755273),(22,3763460089245669244944),(23,39216850780089671264076974348221784204),(24,66800715541046731430125701),(25,131957301051450),(26,1080962875004944413),(27,5679530306271775001094041767190548),(29,84628386437713650757320721),(31,46528334626506629496075075208148549636),(32,97318390276254),(33,586845542563540610300838510725),(38,65289410679056260041703569),(39,7416419876731041923217),(41,1121528259952902167),(42,900803498022609028),(43,102815948365981),(44,1139542663025786938),(47,1080962875004944443),(49,6899861496473666691212),(54,263409273149520001425987293320215844521810597800779782),(55,9187509983534218674279),(56,810731505810702365),(57,1823983139865886726),(58,1121528260691099707),(60,17114292394),(61,9372026979262391681126),(62,1144045712696524903),(63,11879653534),(64,12282405017),(65,11678236816),(67,140203907735654),(68,12986944728738331500553),(69,106390158035979637805686801),(70,12986944728738600517649),(71,891812793053126758),(73,12819325072),(75,136901748514982),(77,1080973873006903399),(78,11363442076524398977029),(79,1860056471669530677),(80,54406347900641922152587316),(81,1080962875004944429),(88,124826276785102732720005145),(92,99517413400709),(95,125906229371013),(99,900812292571930664),(101,12148088989),(102,51509349584585833890109376881471201296),(105,9334624524976672923703),(106,6936836652629889282319551539036176),(108,10604445847),(109,12215107735),(111,16711630906),(116,977381735796056217),(121,7969822202239789465736),(125,131956697145447),(130,54708579355545579446411319),(131,7140170780869507293366392530960413),(132,15973531750),(144,1080965077786763376),(146,846827154806204526113457889335),(148,13288915046),(150,10805772439),(151,101167351996575),(153,12550750364),(155,101167352037535),(156,67102393593621030745907350),(158,15973269606),(160,140203907137638),(162,21104030033901339466776247991871660060),(164,13903864545800483934175238),(165,130855172620390),(166,6899798442230055862412),(169,8892235962171398496401),(171,100067035111527),(173,10805813344),(175,10805780576),(176,5940563246247708852321),(177,132506520494249),(178,1058471819668267181),(180,76469244108608904590975017),(181,100616656707686),(182,562195986046418829164042496053483441258531),(185,855786745819848854),(186,1117018063994421300),(188,103670074941848921185714201),(189,12550856874),(192,102816619503718),(194,15906717917),(195,824254399589310608),(196,119989614136321549866778630),(204,99516875636776),(214,71335072776791382484623522),(218,163424709428498568361369796612),(222,1117024664285413488),(224,92919941062758),(226,96218610196582),(227,132507192090726),(228,100616522457190),(229,842273747377504358),(230,828762390618603548),(231,7010605022307300057191),(232,140203773485158),(234,1072082673599152034199323746312),(239,842268249416818790),(243,628949711434049738695370809441),(246,52175768967025015422452630625523744794),(247,131403183644839),(252,819754649326493750),(253,828761848849596444),(254,1783450743219552262),(255,16174686366),(256,51989713908682455394680964),(258,132503030833310),(260,12550774947),(264,4686017983609290866743),(266,132507191599206),(270,16711737528),(271,100067035119783),(272,1396185707433091110),(273,855784545856987280),(275,12148088995),(276,71938096872088344611627174),(277,132506520723629),(279,1135008273315209340),(280,1783483732595408962),(281,17114325136),(286,144821575973204953350488802351979254139686906674988993438894129158),(289,109962438058087),(292,1085478023397187686),(293,131956697792553),(296,14647012061241271173124),(297,11363649242107258019859),(299,11363649242107861999621),(300,71938096822548198619160678),(305,842270448440025243),(313,103366625961301252025802803),(314,1135039056016515169),(315,99515801862168),(316,1080929888783286296),(324,13423132774),(325,6789226075175045611673),(328,824258248953856148),(334,12550619280),(338,75264487523410498869764208),(342,2039904),(345,130854165962854),(346,102816619503773),(364,8707705472689861042333),(369,100615582777446),(374,100616656658585),(379,63473212966840620113051787593081520194),(390,1459208065542299652),(393,891812793053102182),(394,112713432015001),(395,139103590523081),(397,990910678767403141),(398,125907571646597),(400,12819292304),(404,179227241021511),(405,1638599),(406,1630311),(408,101716972601368),(409,15237582618668392996917),(410,936859236700561541),(411,120956816400524),(412,842273747243368601),(414,1765436344710070278),(415,1841997538375368710),(416,1837526928123854914),(418,855783446815154329),(419,132507057823868),(421,99516809453721),(422,1917132),(424,12986944728738331992096),(425,756690507425980444),(426,828761848513101852),(427,1080978822957408400),(428,842268799239692432),(429,7416419872882147139732),(430,140203907416166),(432,11678261405),(434,63477776662525350198251488616657911895),(435,12282405021),(436,263409273015714166778943459465018987717154213774622726),(437,14564270176),(438,2072672),(439,2089056),(440,104465886945446),(441,855779048298881177),(442,17047478430),(443,132506923090022),(445,1085471976150343840),(446,2576145827663652890332513010057222),(448,1144046262452535398),(449,6789217063576870912028),(451,1134999473396588617),(453,206718655995932),(454,9150314730021503279224),(455,1080978823225868385),(456,900818889104744500),(457,16711753912),(462,21103989449270557288210440603054620678),(467,136901479964774),(475,1031434826929193062),(480,16980516960),(481,14563876960),(485,1085496715363328102),(486,131956697530471),(495,14832738400),(496,16980353120),(497,14832345184),(503,824251650810118246),(507,11879686302),(508,13503521126143666995246),(509,17047478369),(510,14966571105),(511,1144046262788374702),(512,1144052860462170209),(519,108863933407334),(520,120959769190533),(531,1085493417432424617),(535,15369347237),(537,1974368),(538,115457101710117002365558855),(540,828762947690102886),(541,7010605022307299950695),(542,136352864460841),(543,108862993883238),(544,8707642418445713186928),(545,108863933456486),(578,124826276812130378469539927),(581,132506923606118),(582,100616656593033),(587,139104396026020),(588,132506856497357),(590,139104126632036),(591,139104127131760),(597,139103993372873),(598,972870438513442961),(601,824258248953847960),(603,139103522725929),(605,12148121769),(607,100617059377288),(608,1062975419429871718),(609,132506923352166),(610,8449586175741980377190),(611,12148088997),(612,824256049930616985),(613,1396185707433091094),(614,855785096082735261),(616,1085467027341336678),(622,188574432247858),(627,584363315882702822325299183773),(628,1711436585126076507),(629,12148031637),(641,11678261401),(644,101167217844372),(649,7969822186296669536352),(651,1769972933713297474),(653,1806001730732261442),(655,262470491963644309505084358662),(656,14462819345579271913478),(657,38083487868848175575072774),(658,14499438098204019703812),(659,15369412756),(660,1135037413594202224),(661,1022658160791780352323805003826),(662,19042721724462630468452358),(663,855784546326782105),(664,30529029805961730265759748),(665,229256362475570),(667,3547417),(668,2576106208444534865832577618616342),(669,3350793),(670,314473947251642101741538902022),(671,702645108713365528),(672,210564664803378),(673,1026920778719698998),(674,3481969),(675,15369576629),(676,3514711),(678,972881985667440797),(680,84931208228988104170799129),(681,3514649),(682,100617461006376),(683,13221798050),(684,102815948316813),(685,3547433),(686,3252517),(687,3219773),(688,3219755),(690,3547445),(691,15369412773),(692,3449143),(694,3547447),(695,3547451),(696,3219805),(699,84628054310743134770888709),(701,12550856858),(702,15369576617),(703,1482905),(704,139646433435689),(705,3252549),(708,3252551),(710,1058441031329284259),(711,125906430894233),(712,125907840114851),(713,13221847205),(716,263409273004556988532299159350387844598478189591920646),(717,3383639),(720,13355991172),(722,4605276767211846636697727248446603419751333892),(723,8707921651519288746124),(724,990894734238392477),(725,59848469349190228232175640),(727,8855504637150501380208),(728,3514721),(729,109962035494984),(731,92369849450536),(733,3416421),(735,104466155413667),(736,1482921),(738,15973548134),(740,125355198283876),(741,89070911914012),(742,227057339220018),(743,206716306989081),(744,12550750352),(745,10872717398),(746,100066430844982),(750,89070643478552),(754,138549337817212),(755,1085496715094859878),(757,4686036011203349413976),(758,131952268050544),(760,3383679),(761,1085464278830760076),(762,139650124816510),(766,1396149973036736550),(767,1396149973036736534),(769,15369707701),(770,94568872706092),(772,4686017983609290809369),(774,13288390695),(777,1031434826929086567),(778,100616119722086),(779,11474446824332237398038),(780,132506856497353),(781,8412471988114417819676),(782,6937173374738647910424313466380327),(805,139103926198300),(818,128656551936028),(834,128657692524572),(838,905320293467455641),(848,1117014211945234460),(861,1067479014090604588),(874,1121496923670249530),(876,15906676909),(882,99517413482653),(886,74960190010652588237586476),(892,12483231802),(895,102262634881069),(898,1031434828875374745),(903,118761014403205),(914,170436516528135),(942,1022593786451247188785205280855),(952,1080989267109290038),(953,2292152473388247436163924824924185),(955,83571004678233),(956,12618009843414642122777),(960,1396146124611698710),(962,3383607),(963,20871848024),(964,3416445),(965,132506520559789),(967,12148048029),(969,109961364316249),(971,1139547061073256568),(972,3449175),(973,4685909891718998056985),(974,572008833682432038),(975,16980476061),(976,106390158035981836828803097),(979,129757741351045),(980,12349513881),(981,125905692557461),(982,16711614617),(984,60453080143750191348121732),(986,1720444882952609847),(989,3137889),(990,98964368982068),(992,15839568073),(994,15369576612),(995,98966919217204),(996,97318121373740),(999,136350314561656),(1000,206716306989143),(1001,136902688047257),(1004,17114292378),(1005,101167217844387),(1006,15705350341),(1008,1144046262788399291),(1009,100617059377302),(1010,828762948092846230),(1011,131956697145385),(1014,1387138925356941332),(1016,101167217877161),(1018,101167217877155),(1019,139103590260905),(1020,99517413482644),(1021,8892362069009352695944),(1022,8707705475438841536675),(1024,102816686727318),(1025,16711753897),(1026,828759099802149000),(1027,138550948053045),(1028,1031445275444060308),(1029,7416311779893550694536),(1030,14093884496543493054526),(1031,1031425481885687956),(1033,102816619552941),(1034,761192459732680849),(1037,15237406969484752117785),(1038,106390158108042179981795401),(1040,15369314437),(1043,129757741392035),(1045,1026915284315185189),(1047,8707786537483153735837),(1048,16980459741),(1049,9335043405925735178388),(1051,84628386370166254490329113),(1053,125906229502100),(1054,15369412777),(1056,14966800539),(1057,12349513885),(1059,11437373172956055093273),(1061,11363649243207575085076),(1062,140200283398314),(1063,1085493417432490157),(1064,99517145055380),(1066,1720444885033271358),(1067,12618009845614873600070),(1068,1396146123604959251),(1069,6899875012220888047756),(1072,62870636635070971071570060),(1074,1139547061072363564),(1075,131954818097193),(1077,1117023015085121656),(1078,614075690177405898767266480280),(1080,828759099801927719),(1082,102265051390005),(1083,129205368479917),(1084,828761847439261720),(1086,3137913),(1090,8707723493135684427916),(1091,1720444884831944751),(1092,104466155348131),(1094,855779048298905753),(1095,125357748330537),(1096,12215083159),(1098,16711590036),(1099,1121528261026644020),(1100,125907236135076),(1101,56523960545025250742829084),(1103,14093884491596093177915),(1106,136903694672053),(1107,4685909891718796730393),(1108,28413003779731519931858964),(1109,1080966173271302202),(1110,125355600781385),(1111,101167352037528),(1113,128656552132660),(1115,139103993372892),(1117,38387896287281850746650674),(1119,139103590645933),(1120,128656552034344),(1121,1860125193092489266),(1123,139100301541428),(1124,16979574896),(1127,12282405012),(1128,12282405028),(1130,139104127590512),(1132,131957100478576),(1133,139104396026052),(1134,138554170245244),(1135,125906229436460),(1136,125906430894124),(1137,1720444884026351671),(1139,837725059920863261),(1140,1860053723763269682),(1143,14093884496544365551703),(1144,2892057),(1145,16980459693),(1146,8449437547606414893080),(1147,128654404575399),(1148,9298014799894762520700),(1150,72846488485888830138253452),(1153,136901480063124),(1155,84628386433217747979804692),(1157,1022658462838767802048319635460),(1158,10403119255),(1160,15839568089),(1161,7416419876731041906841),(1163,1720444884026638427),(1164,129757741424809),(1165,16711024736),(1166,16711139440),(1167,106389641527148872540430368),(1170,1711436585126035507),(1171,56826565858344053000761761258908336144),(1173,106390084249006641569308697),(1174,16711123056),(1175,1116978477884440629),(1176,16175112356),(1177,1080963427713982576),(1179,973114565064546966433114931204),(1180,16980418761),(1181,9408839381174296338594),(1183,125907571744937),(1184,16980345005),(1185,98967590248507),(1186,138550008307765),(1187,138550546104379),(1188,8117346603139205382289),(1189,131956697792633),(1192,815240603197677592),(1195,1720444885033402462),(1196,1540300898059354179),(1197,13023824702788266934294),(1198,1026922973514604573),(1199,101167217803397),(1200,842274297670394025),(1201,102816686727334),(1202,900820542533476504),(1203,756674562896945192),(1205,1116981778567045240),(1207,1117018613012013176),(1210,65288783480757152201777297),(1214,136355146989688),(1215,128656552181818),(1216,128656552067116),(1221,14093884498192760496190),(1223,16711590052),(1224,14094172729670302965847),(1225,130307900031163),(1227,129205166956698),(1228,2039961),(1229,7969822190145161535621),(1230,132506923606180),(1232,1117025214645706872),(1233,1117023015084687404),(1234,1117025214644813868),(1236,129757741424773),(1237,102262970974261),(1238,614084756788930541569180901496),(1240,8892402629993502482569),(1241,1116992224464142376),(1242,1117018613817319544),(1249,1080973873812135988),(1250,12618144970096973111318),(1251,16175112393),(1252,1080973873275265068),(1253,1080973872201523228),(1255,1116981778298609784),(1257,1031443075414147208),(1259,125906229436456),(1261,12148121733),(1262,7527113816783312306220),(1263,1139505823681314840),(1264,16979959965),(1266,6899870508621260685452),(1268,1080973873946353718),(1269,1135044007644069960),(1271,1720444883154198590),(1272,139102986543277),(1274,139103590523037),(1275,1067479017849200692),(1277,129757741490339),(1279,729669461498568728),(1281,1116985074618523721),(1282,1116992225001382008),(1284,101167216820264),(1285,74961518225767689847283832),(1286,139103590645917),(1288,1031445275443667077),(1290,1080963427244089456),(1291,815240603466113052),(1293,990887036516016261),(1294,1134975279509479447),(1295,109962437992551),(1297,1116992224263053432),(1299,139103590645964),(1300,16980418717),(1301,125907571892405),(1302,9187509983536232071320),(1304,1116993874805760120),(1305,124830741032296902432661566),(1307,58492846981491014088465040423315046416),(1309,125906229297192),(1310,1139547061072363620),(1312,1116958684795838489),(1313,129207985610916),(1315,104465887043750),(1316,855785096552423587),(1318,139099764621356),(1319,103367843486943064868970521),(1320,12618144956902162227225),(1324,139098422378520),(1325,815241702708314136),(1327,990891434562527372),(1328,103367843486943064869093398),(1329,6899816456628497383448),(1330,1711436585059000412),(1332,84628386433217749590450201),(1333,1135043458022932600),(1334,855786744947392668),(1335,1135007165279805469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438361,get4 s2438361 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438361 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7416f84310059 0x23408283a30477 0x175c2cd85e10b62 0xebc1f980a109c2) (w 0x15fc32b433b8422 0x50c19d895706ff 0x17c406983f30816 0x13842f085b10bae)) (q (w 0x195a19dc0a1075e 0xe5605280bd120e 0x34422a800d124d 0xa8414f86570d26) (w 0xcec1ed839504d2 0x17842cd85370b62 0xebc27085d70bc6 0x84416e82df07e6))) (q (q (w 0xcee050810501a6 0x341d482730199 0x1e142cd85370b62 0x175c2f185e101a2) (w 0xa8434984e10cae 0xebc33988430196 0x3411d83a8819b 0xe562cd83f301a2)) (q (w 0x11cc19485890461 0xf4c2998435079f 0x41411d808d07ae 0x16c42ec84e50142) (w 0x166c13989590bc2 0x175c2f889570422 0xf661f983af09c2 0x2fe05f81970bb9)))) (q (q (q (w 0x296c05f84610c9d 0xe5419882a10c72 0x17c429b85b112ae 0x13842eb85e30bc2) (w 0x41419d80cd075e 0x84416f80d30142 0x166c53040bf87e6 0x3442e783d90bae)) (q (w 0x33405f87a910f2 0x84416f83f3075e 0xcec050810501a6 0x34c1f98124817f) (w 0xebc27085d70b36 0x18e453189fe819b 0xb3c05881058c86 0x13842eb821105b6))) (q (q (w 0x2fc1d780cd05a2 0x215c1a8823c8163 0xb7c1f9823b0292 0x18a092c59b05ba) (w 0x177419a8a1b00c2 0xde4167863d00ae 0x86c0e2886c80c7 0x4ec08c80fd0106)) (q (w 0x96c0a58063081a 0xc941d14063896a 0xb5c26f80628437 0x190c31c80850436) (w 0x49404683d105b6 0x17c4066895705a2 0x230c13787850e4a 0x16c4108824d01a6))))) (q (q (q (q (w 0x2c430486470bc2 0x2fc27085d70b36 0x14ca031c3af07e6 0x9342ec8063090a) (w 0x33427085d709ca 0x512031c0bf075e 0xfcc4ab806308ca 0xb4427085d70be2)) (q (w 0x18e05f83af019a 0x13fc2e68485079d 0x336153837a8163 0x113422a87670d26) (w 0x13b428b414585ae 0x2c419488ef0b0e 0x133c20040b18be2 0x1d9c06683868437))) (q (q (w 0x524205423b8436 0x247c1fc423d811a 0x14f41a188ef01aa 0x15c42e1835107ba) (w 0x8f429080730292 0x3561f982df05ba 0xc5420888f900d1 0x13f426f823a8293)) (q (w 0x35404281490e3a 0x230c2f8859b05ae 0x47c16d80d30df6 0x374081823d07a2) (w 0x9342eb87850e4a 0x13842f085b104de 0x84416f82dd017e 0x18c05b83af07e6)))) (q (q (q (w 0x8440a2806281ab 0x1aec212414581a6 0x1a4c0c1817d0eb2 0x86c0bb8767019a) (w 0x51406a8673020e 0xb5c1f984fd09be 0x17842d885e30aca 0x18c05f83af09c2)) (q (w 0x23ba06ac0d30422 0xfcc1c283690a7a 0xa9c0e281e2828b 0x1aec26b4149846e) (w 0x1a4c0c1817d0eb2 0x8dc0bb82150292 0x114c38e41498ece 0x115434982a71226))) (q (q (w 0x5143b382370292 0xf541bc810702ee 0x102c1a8840d0ce6 0xfcc09d81550a06) (w 0x230c2f882dd05be 0x17842d885e30aca 0x13842eb87850e4a 0x2fc137824d075e)) (q (w 0x34c108806301ba 0x16a437b40d581aa 0x20aa083c66f0d56 0x15640bb80bf1262) (w 0x1bcc24d84248293 0xb6c34d867d0306 0x2fc06a8211059e 0x52408f417d82ee)))))) (q (q (q (q (q (w 0xf4413a817d016e 0x1e14392823d03ce 0xb742f085b104de 0x37406a82d105be) (w 0x2fc12684e10bae 0x34c03183af07e6 0x137c27e821105ae 0x186c11586628293)) (q (w 0x52432d835302fb 0x137c27e81e704ea 0x3541688063059e 0x84416b80d3017e) (w 0x22c30e81da8293 0x49422a80898112 0x166c10883530cb2 0x178c2ad80d31186))) (q (q (w 0x1e1439285e10b62 0x18c06e826f049a 0x3544ab84b505a2 0x13842eb85f107e6) (w 0x842045c3af017e 0x178c2ad859b0112 0x255c25a85e10b62 0x175c2f883f301aa)) (q (w 0x22622a83af09c2 0x1c94044846b0249 0x17842d8826f0f0a 0x17c44ab82d10422) (w 0x34c461806301ba 0xfcc2eb80d5049a 0x22605f83af09c2 0x19f402b8a1b0b6d)))) (q (q (q (w 0x52404580890cee 0xb5c27e84df03ce 0x34c16783d105b6 0x37406a82d1047a) (w 0x175c3c2872500c6 0x17842d8826f049a 0xb7c16e80bf09c2 0x2261d783f30422)) (q (w 0x111c33187050cd5 0xb5c12c832d08a6 0x5143378237096a 0x140c0f8813b081a) (w 0xf5c1e982cf0cb6 0x9bc3c28725047a 0xb7c16e85e10b62 0x230c06e85f112ae))) (q (q (w 0x93406984e10bae 0x2240aa866107e6 0xb4410882db00c6 0x49605f83af01aa) (w 0x4941a9817d0115 0x5140aa865b0cde 0xb3c044813b081a 0xb4411e83d707a6)) (q (w 0x1c9403180dd01aa 0x1e142f888c30b62 0x93427085d70bc2 0xb7c16e80d3017e) (w 0x9bc1d783f30422 0x22e233866e8113 0x128c33240d5938e 0x516230866a824b))))) (q (q (q (q (w 0x3540a4c46b0cc5 0x2241b640d5828a 0x17f40258870828b 0x8e444682d70126) (w 0x57c15382cf0cb6 0xe2c2eb88750f0a 0x35432c81450ce6 0x15fc32e40d58112)) (q (w 0x7ec32d40d581aa 0x60e0b8813282fb 0x118432c829f0705 0x19642a38148838b) (w 0x7160e2866b107a 0x198a045c4330115 0x1134232866b076e 0x6cc219866f08b2))) (q (q (w 0x197404586590f02 0x7141c585d70f0a 0x22406a863901a2 0x35604484328117) (w 0x195a0e2c01d0f1d 0x1d0a0edc63f058a 0x20ca0f3c4e10766 0x1f120fdc34d07d6)) (q (w 0xf8427d42118322 0x3bc14b80da8437 0xd5c03b809501ee 0xb1437940958742) (w 0xfbc02582e281b7 0xc8402581ea81df 0x3a6074829b0616 0x3a412283010445)))) (q (q (q (w 0x132424681e081d3 0x61c07841e18536 0x61e281829b095a 0x61c0df80bb0005) (w 0x2ee0f081c301d2 0xa0a074c44f13d5 0xa6c0ee804b0642 0x1f944e741dd8176)) (q (w 0x1f8c28181dd01da 0x77407a83c90536 0x3d614d87e30a06 0x1f3a0eec29b0f59) (w 0x35c03f81dd100a 0xa6c07b802101ea 0xf2424682ed0176 0x77628c876a81eb))) (q (q (w 0x3bc4b784490ead 0x2ea077c0f50176 0x3b207ac2e51112 0x78614d87e30a06) (w 0x841e38961030d 0x2ec14d80f50f9e 0xd6a07ac0ef0e36 0x3bc38d829b05da)) (q (w 0x63416086ac81df 0x26cc36380ef139e 0x3d437c81d30176 0x146438e40ef9332) (w 0x61e161866e81eb 0xa6c0b7828b1009 0xa0418541eb8176 0x78406b807f03d2))))))) (q (q (q (q (q (q (w 0x2ec14d80030042 0x12340f584bf0a06 0x6940c980028177 0x7a6077869083c3) (w 0x7a414a816b115d 0x1fc02741eb8d22 0x13e14a82ef0642 0x4da111ca230521)) (q (w 0xb3c3b54137852a 0x91c2278764846f 0x1be211dc1eb0d22 0x4dc03f423d8592) (w 0xc743e741378d22 0x4dc0df84450eae 0x7ac34882470eca 0x12ca09bc23b0e36))) (q (q (w 0x1a44111869103d2 0x227c3b641bf9366 0x26aa111c2d705e2 0x1b1c348837105ca) (w 0xb9437f423b837e 0xfa40ac894884eb 0x3e40c681ec8503 0x17408f828112d6)) (q (w 0xb0c33886a102b2 0x17ec2b782750d5a 0xb5c3b587650446 0xbc43b684f10642) (w 0x1b1c17286f9049e 0xdc43b5851901f3 0x1a4409b81eb0476 0xb9437c418d837e)))) (q (q (q (w 0x1b1a0f6c2c50616 0x133449742239356 0x1b1c14a822305ca 0x8ee227871a8447) (w 0xc2c096c12d050d 0xa5411180f904eb 0x7ac09b818d0386 0x7b207cc69103d2)) (q (w 0x1dac168867106c2 0x1b1c0e182950a32 0x1a4409b818d01f2 0xb5c18540f9837e) (w 0x6365118850826f 0x1a4414f87db1366 0x7a61e18512837f 0x1ab20f5c0bb0c79))) (q (q (w 0x266435641ed8a3a 0xab435642238c7a 0xa0e06286048503 0x196a143c1b90f01) (w 0xb2c34d428b9086 0x11dc0d684248523 0x1c2218109081e 0xa6421d8299043a)) (q (w 0x1ab4168865b056a 0x1abc4a186f905ca 0x1a9a0d6ca4d0d2e 0x19dc0d6829b88ba) (w 0x196c4a186f9056a 0x293434b86af05a2 0x1b520d6c1ed0d56 0xa0c32d816f0596))))) (q (q (q (q (w 0xa4c13389031086 0x293435786ad035a 0xcac26284e2835b 0x6b40f686ad1392) (w 0xa4e356839303a6 0xa4c0f6829b0d55 0xbb61c986ac8527 0x8744e4843f0c09)) (q (w 0xc0635681ed1042 0x1a7c180845b0d4d 0x19dc0f686ab05da 0x114435542938526) (w 0x1092176c67703da 0x4241c0808f08ee 0x1aac14d86768603 0x2a40da429b83da))) (q (q (w 0x1fb401d827b066b 0x159429b856d013a 0x29843e285a302ee 0xa6c18083250656) (w 0xec4068879b05be 0x7b4140869d0d46 0x1a641118697049a 0x1ab428786b1035a)) (q (w 0xa4c15482ed0cee 0xb4432d41ed8d5a 0x3441f985388527 0xf6c0a186a30762) (w 0x293414086af0446 0xa2c0d686990d62 0x6b60f686ad0546 0x6b20f6c5670f1d)))) (q (q (q (w 0x24ea0d6c6ad0a1e 0xae407e817107fa 0x164c15c42238576 0x7ac33b42818742) (w 0xa2e275826c83d7 0x19da14dc4991301 0x14344a342ed8302 0x96c4a1433b84b6)) (q (w 0xd0c28686ae8687 0xa3414b890c8687 0x15ec42688f7050a 0xd0c34d834905e2) (w 0x1dc09a829c851b 0x11ec285836f07fa 0xcec34d82f100f2 0xdc2146c28d1302))) (q (q (w 0x113433b833b82d6 0x1a6a1a1c1ad08ce 0x122c14d4351858a 0x118422382ec8537) (w 0x115414d42ed835a 0x1aac0d682b50cee 0xd4414982ed0d4e 0xcac26042938686)) (q (w 0x1abc28c86aa8537 0x13a149c3430526 0xb14357404f82d6 0x1134176c6ab0a32) (w 0xb9434d81ad009e 0xd4640686a28687 0xd0c33b846705d9 0xbb6172869b035a)))))) (q (q (q (q (q (w 0xb9434d84f106a1 0x175c2f8836d05ae 0x1ac4172869b128a 0x11ac1df81ea8687) (w 0x1a7c1a181ad09c2 0x7ae146829305da 0xd9c32d82e50521 0x10e2146c1eb0d2e)) (q (w 0x1abc28c86ab089a 0x1ea44678283051a 0x7ac34b81ad051e 0x23440b78282851b) (w 0x291c0f58697119e 0x5be0f58697051a 0x6b428880d50d61 0x1a8c0b7c16f0d32))) (q (q (w 0x7ac23286aa83d7 0x1e1c2ff41eb835a 0x3b407b80c90756 0x7ae0f5869e81db) (w 0x39a141c57d0d4d 0x4618680150022 0x1584292818902d9 0x17f4093833d03fa)) (q (w 0x563c2824d0f02 0x9ea093c47511d1 0x5b63c2859b04e6 0x119c22c82830ced) (w 0x6b4351816f0d56 0x74c0cc885082df 0x5be0b781ea8313 0x1620d6c0f90dc1)))) (q (q (q (w 0xac428c879f08b6 0xb0422f86f883d7 0x28343ab41eb83d6 0x146402c846507d2) (w 0x5bc0f582c10f3e 0xfa451340598a2a 0x1b7c0b4874283d7 0x1b143b2868f06ce)) (q (w 0x146446486c50196 0x7f605086bc82d3 0x1464065894b0d8d 0x11643ad4273865e) (w 0x5a413988ac8507 0x16602c836d1452 0x1620b4c4770211 0x7f435940598a2a))) (q (q (w 0x1044026806884e7 0x1c6c19b83c7062a 0x13605b83e900b2 0x714146c30714bd) (w 0xae437c41c587d2 0x1e6417f85f70f6a 0x1e3c0d78171074a 0x19541d880d1038a)) (q (w 0x1d141f988430542 0x32c1b6876d0dc2 0x1b1c28683671452 0x111451e41c58a2a) (w 0xa463cf85190eca 0x24408c88911015 0xc54208829700d2 0x2dc026833702aa))))) (q (q (q (q (w 0x145402c871b07d2 0xae416b879a809b 0x12bc23c817b0dc2 0x14343b6836d0f3e) (w 0xb943cd86e080d3 0x23dc09e409185ae 0x244149c2b90fc2 0x1be4034879f0692)) (q (w 0x14643b687450582 0x5bc32a836d0a1a 0x145402682911452 0x22ac379404d838a) (w 0xb94486817280d3 0x1cfc52785430af6 0xcc22c864f0eb6 0x143416080690f3e))) (q (q (w 0x116436240698eee 0x175c2cd80690d82 0x30c060800309c2 0x402034c5190eee) (w 0xc0c1b1811d0526 0x1a40fd879f029e 0xc541a483e9062e 0x5bc28c836d0a1a)) (q (w 0x231c05086b280d3 0x27d407d40918d7a 0x21f447740a18a32 0x1340508068823b) (w 0x2861b3877080d3 0x1cfa031c0630c99 0x5ce141808908b2 0x5cc46480890e85)))) (q (q (q (w 0x28a428685190142 0xa0c46440a1809a 0x5ca0e2c50d0112 0x7143a1804d0a1a) (w 0x1a40f5804d0a32 0x716019879e82e7 0x7ee16084590de5 0x7ee0fd84590d81)) (q (w 0x11e40fd817b0a85 0xb0436241fb8f3e 0x1e7c25781fb0066 0x5bc28c817303d6) (w 0xdb40508069009a 0x146422c871880d3 0x1640348a290e2a 0x159c212404d809a))) (q (q (w 0x1a61f8891680b3 0x3fa050c5190eb1 0x15ec15a830b0256 0x3fe11c829505ca) (w 0x3e40c0851901f5 0x270a07dc1d30a2a 0x1f044e58519059a 0x3fc0b788f70922)) (q (w 0x5ec15a828501f6 0xb940c08519039e 0xb0c4ae40fb852a 0x22e045866681ff) (w 0xb240b7412b8cbe 0x73e0e9838282e7 0x138a0f5c21d0251 0xe4c35c41fb8532)))))))) (q (q (q (q (q (q (q (w 0xaa422e86788507 0x1ef2148c2830d8a 0x87c15c429389be 0x17dc47784b5027a) (w 0x34437c83a90f32 0x1af445383f30762 0xc0415682ff064a 0x13f427282910d82)) (q (w 0x18fc0fd86b309be 0xa4c14182a90556 0xa4428786ca8523 0xaa422886788523) (w 0xa0e36282910506 0xa4604688870b31 0x17ca141c51d0505 0xf141414205840a))) (q (q (w 0x9040b742838d72 0xbb64ad891e8527 0xb7c29081b5126d 0xd0e2348282866f) (w 0x143c03d845b0d81 0x138c1cb84cf0506 0x270c154832506a3 0xa0c19783430cf2)) (q (w 0xf4c1be4343899e 0x17dc40e88ef07ae 0x166c3cc81470b5a 0xfcc53082df05da) (w 0x181c1a186bd0f36 0x139414183bb0d6e 0x137c3de850f0d96 0xcac14c835085db)))) (q (q (q (w 0xa0e141832f0722 0xbb635e80d105d9 0xa0e17682830d65 0xab414189990c7d) (w 0xa0c28e86c48507 0x221c046833c8507 0x136c05883a285db 0x166c47780690a0e)) (q (w 0x1ae2058c3f30be2 0x19e219ec6c108be 0x48c20643438afa 0x4e4041412387ea) (w 0xd460ce816e8273 0x14021a9c4131175 0x12d42698069073a 0x17dc3c081b3027a))) (q (q (w 0x167c3cc856d0a8a 0x108c1d4847f0b46 0x28b418c8325065a 0x11743ac435787e6) (w 0x18cc151828306ae 0x34438e80dd0e16 0x1a4c496822d0762 0xab43cd82dd05be)) (q (w 0x1c741e284e30e8e 0x8b40fd86e2845b 0x5ba0fdc71d078a 0x143c3ab422d8a9a) (w 0x143c0a0876486af 0x6e40d9835708ba 0x15b4492884686af 0x101c20283a90b46))))) (q (q (q (q (w 0x3943e0847f09a6 0x206c2a785c70bd2 0xdbc28683b10ed6 0x4a419281d903ae) (w 0x34438d813d096a 0x5043b284690e8a 0x3960d983570372 0xb1436381a702e5)) (q (w 0x148c28687c50ed6 0x168c29b81d50076 0x13f40ec81b70056 0x39413880d10e36) (w 0x1d9423487450762 0x6cc1ab81b90282 0x1d1409483250ef2 0x3961b781b30372))) (q (q (w 0x28ac33882d10d8d 0x25f418b876b062a 0x39432a81d10252 0x5043b284690e36) (w 0x6e40d98357027a 0x198c234866e81cb 0xec057833482e7 0x392057c1d901c6)) (q (w 0x61440440e38a1e 0x6160ca816e81cb 0x1dac0cac2cf02dd 0x1b1c0d3c79710d6) (w 0x1c6c2a387c1036f 0xddc3ee41d588d2 0x7543b289a10846 0x1f020eac1b90366)))) (q (q (q (w 0xb3c0ee41d78f2e 0x7543ab845d0eca 0x1d9416981dc83b3 0x9c60ea875708ba) (w 0x10cc27c8a330bd1 0x12241e8831589ca 0x12d430e43178eae 0x1d141f983b111de)) (q (w 0x7fc1a283358caa 0x166c2f882bb01fa 0x1be421984f90bd2 0x122418b82d705b6) (w 0x1db41e8875709ca 0x6e4138867103ba 0x1d5c22e876501c6 0x7760ec86c703aa))) (q (q (w 0xae400e81710f9d 0x30c3c78307023e 0x10cc3cd82d71086 0x8f433887450eda) (w 0x1dac2bf865504e2 0x76436381dd0a32 0x1d5c22e876501c6 0x28141a5417183aa)) (q (w 0x19c43a288a70caa 0x238a0ecc6f90866 0x76436341dd8a82 0x5bc37c82cb058a) (w 0x1d9428c876b02e2 0x1db40ea875708ba 0x135411441d981c6 0x7fe16c83610606)))))) (q (q (q (q (q (w 0xf441ed86711416 0x14643b584330482 0x7fe12081fe8453 0x8f61e584a112f9) (w 0x8447e8031022d 0x19402b87cf0aae 0x8f44be8241105e 0x1f3a0ffc3cb03fe)) (q (w 0x28143fe82130036 0x17c415083348037 0xc542f481370b36 0x1394219847f09f2) (w 0x9b209bc5190ed6 0x90409b8a050036 0x19c416886c70452 0x5c40b781d903fe))) (q (q (w 0x6cc0dc84630e36 0x11743b285190ed6 0x38c3b681d50eae 0x6c1838a308037) (w 0x7fc33882d10d8e 0x6cc28c876b03b2 0x5bc231871b0372 0x1d5c22e876502e2)) (q (w 0x4de28e801b83aa 0xb3c162810501c9 0x28ac32b828305a2 0x28b41e284770a2a) (w 0x193c323813d0f82 0x2664329845d08d2 0x4dc0dc81b303a6 0x6e430640e58036)))) (q (q (q (w 0x1c0426e8778826f 0x2ba0b8c311027b 0x298416f85a30a6e 0x2be06883b10f36) (w 0x5c4057854d0ccd 0x139416882c50df2 0x93415683c501ca 0xa8c1418137064a)) (q (w 0x5bc00d839305fe 0x1c2c057874682e3 0x2bc1678170815f 0xc94156851501ca) (w 0xe4c1518283026e 0x5c3b740af8036 0xa8c14180af01c6 0x6e00d83930a2a))) (q (q (w 0x2be0dc81b30511 0xddc30c401b8036 0x11ac0d987430e22 0x1cfc0dc801b08ce) (w 0x236a071c01b08c2 0x8ac0b740e58fba 0x5160a288c8826f 0x271c3b388d50f81)) (q (w 0x3920b8c01b08ce 0x1c74195814b038e 0x11ac0d9817110ce 0x2ba072c1b90036) (w 0xb1401940af938e 0x1f042a386c502e3 0x119c07280af10ce 0x6cc0a040af8036))))) (q (q (q (q (w 0x6c05787e70372 0x39406a875a81cb 0x118407180af0fce 0x7c42e8401b8036) (w 0x1a32057c15906c2 0x34445440d5833a 0x126c0b740e387e6 0x110c1db832a81cb)) (q (w 0x5940b7414182d6 0x6e63fa816e82cb 0x13aa0eac4990699 0x5ba0ecc83b0b7e) (w 0x21dc47941ff93c2 0x2962115c16f0453 0x9dc467423d88b2 0x7d42ee424183a6))) (q (q (w 0x22fc3d3820d1062 0x6760ce84a50472 0x193c0ce804d0a7d 0x190c120863f047a) (w 0x23d4467419d81f6 0x8f616189de83eb 0x233c14787f512a1 0x18ec23586468483)) (q (w 0x8a6172822884e3 0x18fc114823d0c85 0x118431d42298482 0xa3c0fa419d833a) (w 0x7d4166863e83eb 0x8a4026863902de 0x19520cec19d0c9e 0x18e20cec19d0a2a)))) (q (q (q (w 0x2243a341ed83da 0x4e60f8813883eb 0x5ba114c2a10b1d 0x124c2d7423d9132) (w 0x10ac11489f68483 0x82c0b742778632 0xa2616188e68417 0x1d0a0f8c1f102dd)) (q (w 0xb444964145828a 0xaa43ed82a485b3 0x22440228200854b 0x12b407880f7111a) (w 0x9e405b83c905ae 0x194c07781550552 0xa9403a40ef89be 0x2854499885080eb))) (q (q (w 0x262c15642a5844e 0xb6c3a185690bee 0xb6c13c892d108e 0x247412a874309be) (w 0x29840a1817884f3 0x24b448e82ad07b6 0xed402983a7064e 0x1d0c15483930e32)) (q (w 0x19ba029c0bb0ca6 0x9e436f805300ea 0xad4029866e80eb 0x14e26f80750df2) (w 0x1b1407782d90cdd 0xc2a077c2a90242 0xb3c0b787c9015e 0xb4416b866f02f3))))))) (q (q (q (q (q (q (w 0x247415680ef0f36 0x1b7c09086c5125a 0x1d0c03a86f900a6 0x1d9a029c2a909be) (w 0xd6c4a54075859e 0x106c029876502aa 0xc2c131820081df 0x132c16b86f706e6)) (q (w 0x2ec36f81550bfe 0x1e142eb81e68243 0x1d941b787690242 0x4c403f412180a6) (w 0xb5c1b9830b0402 0x13842eb87850bfe 0x3240aa81210772 0x14c3b280bb0dbe))) (q (q (w 0x3dc0288719008a 0x1160aa84ad01e2 0x1d54022880f0d89 0x24cc1a5404581de) (w 0x7a203fc0a300a3 0x3ac02582330802 0x5bc1b982d701da 0x13cc02886c500fe)) (q (w 0x55402280530eca 0x1d0a022c0bb0dbe 0x2ec025c6df01a6 0x14343b480530eca) (w 0x1d9c1b680450ece 0x11615380b7008a 0x1e3a028c0cb0d89 0xb143b3407f9266)))) (q (q (q (w 0x51437b829f0d8a 0xa5436f80530eca 0x15c22085ec8147 0xa7c36281950197) (w 0xac4019879f0ece 0xcc06540a38146 0xb1437b40cb8562 0x1d9c03f805e81a7)) (q (w 0x5e4362405f8a1a 0x17c37b884305d6 0x17e051850d0ece 0xb3c0b780cb01a5) (w 0x47c02e832080ff 0x32e0b787c90616 0xd8407080c90fc5 0x127c27340d38276))) (q (q (w 0x28c0bb825f01a6 0x1f240b78537077a 0x178c03f87670582 0x194c02987650b9e) (w 0xc0c09640d3808a 0x98405283e90196 0x1d9c05182c101a6 0x173c2f1856500fe)) (q (w 0x11432980530eca 0x1fc3b3804b049e 0x14c3b2805f0ed2 0xdb403f8767038a) (w 0x116028807f0ece 0xb0c0b787f10d89 0x1bdc022866f058e 0x1140c3404b853e))))) (q (q (q (q (w 0x12c36240518dee 0xd4337404b80a2 0x1d9201ac2a5008a 0x3ec36f8053028a) (w 0xd601a87670096 0xec0da833704f9 0x12e172843a808b 0x5ba028c23f02dd)) (q (w 0x6940b740538352 0x1fe0c9816e80bf 0x5ba051c19b02dd 0x123c0b740cb8942) (w 0x3ae109816e81a7 0x5ba076c20d02dd 0x129c0b740ef8952 0x196032816e81e3))) (q (q (w 0x6ba07bc20f02dd 0x8e40b741218406 0x4c60f9816e825b 0x12c2030c06102dd) (w 0x124c0b741458406 0x61e24a816e82f3 0x5ba0c9c1f702dd 0x16c0b74195840e)) (q (w 0x17602e816e80b7 0x5ba0cdc7fb02dd 0x204c0b741a58ff2 0x6be417816e8353) (w 0x5ba0dac87702dd 0xce40b741c590b6 0x7a6442816e83cf 0x5ba0f9c3f702dd)))) (q (q (q (w 0x213c0b741f7911a 0x81e217816e8403 0x5ba106c59102dd 0x17cc0b7420f8b7e) (w 0x8ce372816e8427 0x5ba11cc6d902dd 0x58c0b7405780ae 0x54e0a9816e82c7)) (q (w 0x5ba11fc7f702dd 0x26b40b7424f940a 0x7be10181ee84bf 0x5ba130c42702dd) (w 0x27940b742639486 0x9f62c6816e84f3 0x5ba152c94102dd 0xc40b742b18b4e))) (q (q (w 0xad63c5816e8063 0x5ba163c3cb02dd 0x77c0b740018002 0xb663d5816e83bf) (w 0x5ba18ac91902dd 0x8240b740418082 0xc5e4ed816e8413 0x5ba05cc0b902dd)) (q (w 0x7c0b743279352 0xcd64f8816e803f 0x251a19cc4bb02dd 0x80c02643458406) (w 0x80e1018222809b 0x5ba111c9f702dd 0x7840b74205840a 0xd2e505816e83c3)))))) (q (q (q (q (q (w 0x5ba057c0af02dd 0x7640b740d581aa 0x4e609c816e83b3 0x5ba120c24102dd) (w 0x17c136416f84ee 0xa13bc1a50006 0x1be21abc3170412 0x78414543698596)) (q (w 0xc275831a8517 0xdc605e89508637 0xd32119c2330515 0x6940014187830e) (w 0x9dc1cd82a4834b 0x1e8447889068517 0x7844c743738286 0xdf628a871c86ef))) (q (q (w 0x1a4a1c0c0350d1d 0xddc14143838592 0x26aa1c2c2c50592 0x6d41a6438789be) (w 0x108c0e387dc8717 0xe46169876e838f 0x17d41cac5810d29 0x91c14a80368737)) (q (w 0xe7600b86ca806f 0x47a11ec1850479 0x118433843a980ca 0xece22e866f0a3a) (w 0xed628e84510cdd 0x1a021dbc61503cd 0x15c12f43bf88b6 0xd3406982b084bf)))) (q (q (q (w 0x1f3c03081170062 0x55402b825f071a 0x97e28e86550df2 0x5440f882e714d9) (w 0x54643a82cf0a06 0x94288808b002d 0x133c43a815103ce 0xb44167851d0ce2)) (q (w 0x34c0658664802f 0xbb20a8c2cf05a2 0x17c400485170b4a 0x173c2f085b10bae) (w 0x79e1188251077a 0x170c00a81bb07f1 0x23403985250a5a 0xfc4034821905da))) (q (q (w 0xef400481e713de 0x154407340158be2 0x68c2e540698776 0x5a421240738322) (w 0xe4c4e5408d800e 0x1cc28e821d011a 0x116c33540738552 0x147433783930cc6)) (q (w 0x1962039c2a900e6 0x1474337807308ba 0x61402985a082d3 0x19ac18087c5059e) (w 0x147428a867302d2 0xa64151828300e6 0x6ee195830082d3 0x196428e816902e5))))) (q (q (q (q (w 0x1cc32c83b500e6 0xcac04741698a1e 0x8741cb807a82e7 0x138c28e850f00f7) (w 0x14744e541e782d2 0x8660f3807300de 0x5a428e87d31395 0x19aa0b4c1e70432)) (q (w 0x1474337816908ba 0x1ea039c0730cb2 0x234203dc4e30a3a 0x22c33a41698ace) (w 0x8540f882588117 0x35609680d483cf 0x75205ec0bd04ed 0x6ac2e541d58916))) (q (q (w 0x5e433241ab832e 0x237c16c421581e2 0x65c3e281488433 0x19640398671142e) (w 0x6ac1364149907a 0x526167865d0292 0x8f42e58215064d 0x172a0d5c1490632)) (q (w 0x8560a48053030a 0x3b2118c3270b95 0x94609885d100a2 0x21d410a81490462) (w 0x197414f817c8463 0x11ac0a4865910ea 0x6ac33180730ce2 0x7c07886648357)))) (q (q (q (w 0x7e10a81490356 0x8c432e8a1704d9 0x8540a4801f04a2 0x1194338401f8356) (w 0x12ac339414980e6 0x146433741ab803e 0x19cc0d586630292 0x14643394149803e)) (q (w 0x192c09284fa8357 0x7e0a4801f0ce6 0x4aa092c29f039d 0x1974164817d051e) (w 0x19d40398671058a 0x22a0a4c1ab0a22 0x22e03986710a22 0x233c52480210241))) (q (q (w 0x197c172828f11a2 0xb3c32e81250116 0x6ac0a48661003e 0x7c1d9866a8243) (w 0x1984172812a82fb 0x19c428886750292 0x54426b412b80e6 0x70c0b0807d0132)) (q (w 0x6d41bd8963025e 0x10cc0c082950176 0x1974095808b0cbe 0x19840be8659024a) (w 0xa4c28881ab0292 0x1164337408b8242 0x19c400f866b0116 0x21c1c0401f80e6))))))))) (q (q (q (q (q (q (q (q (w 0xdda039c44708b2 0x22543b6408785a6 0xe42045c01f0186 0x22c3b683770a2a) (w 0x266119801e8117 0x22a090c15b003d 0x30c00f408b8736 0x4ae045839c824b)) (q (w 0x7a097c5150ede 0x5ac0f5414987c6 0x1dbc22c88c882a3 0x13400f415b8256) (w 0x8fc3b7404d859a 0x1340ad875b0256 0x4ac3b7808b0d96 0x4ae02b801e8117))) (q (q (w 0xe520adc1ff003d 0x3bc0c3408b8116 0x22c097876c82c3 0x4be05b801e8117) (w 0xa0b5c3870505 0x224415f417d80ae 0x6ae227871c830f 0xe0a0e1c3190479)) (q (w 0x137c37c83770a2a 0x3140c185b6839f 0x73c134884304ce 0x80c13641838546) (w 0x30c164867d05d6 0x1a4c169801f0d26 0x16dc01883a88187 0x40c1b0889b1182)))) (q (q (q (w 0x7c409881930fb2 0x1cc345403180f2 0x24ac1f6850b03b2 0xef41758031003e) (w 0x18ec2e785e10b62 0x492018c1830d22 0xc433e82770596 0x1a1a018c6930186)) (q (w 0x1ce147867b017e 0x22a03cc0930579 0x1a4412d803100e6 0x14741c040318306) (w 0x9e2061c69100e7 0x28c10541cf8146 0x8d418541d98082 0xa0c36341eb854e))) (q (q (w 0x1d642be871c83ff 0x119c22c84650d26 0x856096830a8407 0x1e4a118c0c50ba5) (w 0x5e44a5423381ba 0xd340c982b1040a 0x16cc3878061029a 0x7c3748057016e)) (q (w 0xeac35c82d1058a 0x1ae416782330c8e 0xa5c4cd82e280af 0x219c1e0871c816f) (w 0x4743e8414d88d6 0x22439f411d89ca 0x1722119c6db040b 0x2de1e38155016e))))) (q (q (q (q (w 0x4fc0918597146d 0x34194802d0b12 0xb82006c3f314c2 0xd62016c579058a) (w 0x72c04283fb0272 0xb14379852d015e 0xb3c00680c9019e 0x1c5404580b70c9e)) (q (w 0xb5c36d873f0c46 0x16c4159898b110e 0x7c2cd85f10a6e 0x175c2f185e1096a) (w 0x1f4408e82d10db6 0x1cfc1d7808907e6 0x11ac25b875909ca 0x22c230846708aa))) (q (q (w 0x1b6c3ae85d6810b 0x1cfc1d780bf0fa2 0x22c23080850c9e 0x118423387550142) (w 0x24ac25b8758816f 0xd9c00f873f07e6 0x2140ba84610466 0x16c41de84df03a6)) (q (w 0x22c05b85cf0bc2 0x2142198754810b 0xc82042c46708c2 0x2de149852f02a6) (w 0x2fe3a380890dc5 0x219c22a81d50109 0x1b141678240819f 0x33c3e08547138e)))) (q (q (q (w 0x14a2067c467010a 0x4e63e0811d893a 0x33c09c80f510cd 0x11ac2308467010a) (w 0x115c50f8718810b 0x118c3ab40cf83a6 0x3d6125851d0e36 0x21407a851d1341)) (q (w 0x4fe10f847c8273 0x1be20a9c1c70b89 0x5d600f82c50696 0x4e40a941c785a2) (w 0x21407a851d087a 0x1c6c23487648273 0x1ec14c81ba82a7 0x4e4067815303a6))) (q (q (w 0x1f1203dc08501ea 0x8b437c4139840e 0xf1416888a7003e 0x1d6436d873f059e) (w 0x7ec32b41bb8c9e 0x6ec09c82cf0397 0xa8c28a82ff03fe 0x74c22e82ad0532)) (q (w 0x266419780850116 0x320ddc07b0726 0x15ac2a985490b62 0x1e6c06882dd0f02) (w 0xcbc04587430762 0x147436f89990ca6 0x75403783cc83ab 0x225c14c86df0036)))))) (q (q (q (q (q (w 0x74c1c981bb1236 0x1be4cc807b0a3a 0x17a44c985f11321 0xf441af84f912fa) (w 0x7fa0ddc47f09ca 0x264c16782ff1086 0x71c05786f883ab 0x2be00f81ff058a)) (q (w 0x16d43c285370089 0x2ac05382df0b5a 0x3441b9879b1256 0x29e1ed83f30762) (w 0x1d9422e81d70ead 0x1bc03d80850a32 0x71e16781fe8157 0x1dac4d187c50ace))) (q (q (w 0x11743ab87c10156 0x1bc042807b0eca 0x87e4d087c083af 0x4ca116c367003d) (w 0x210a099c47903aa 0x4cc0a28363051a 0x7c16486f90376 0x71c3b589a505a6)) (q (w 0x75c10f8745134a 0x2ac3b5808b00f6 0x15da099c06f010a 0x9ec0228421004e) (w 0xd042b6841510b2 0x13a419f85a307ae 0x17a401d800d09f2 0x5b42a785ad0b72)))) (q (q (q (w 0x1e6c06882dd05be 0x71c1b386e10036 0x12240bf82d3003e 0x13943178709065e) (w 0x75c10f8757099e 0xfcc055876b00f6 0x2143a283b10116 0x11bc28f400d80de)) (q (w 0x25f40a383d307ae 0xe2420684090246 0x23bc25a84d706f2 0x16b42fb8505110e) (w 0x18bc384859b0f32 0x9e1d883f309ca 0xd9c032802f035d 0x2c42d6892b003e))) (q (q (w 0xd3c1c484d7096a 0x1b84261840f12fa 0xe941d180d1064a 0xfcc10f8709065e) (w 0x3414980270762 0x1ec04581d30e8a 0x19540eb80ab0ed6 0x36099806f010a)) (q (w 0x1e74168825f003d 0xa5c0ff86e10036 0x22c042806f0542 0x6c3ce402781ba) (w 0x22c05b86e104be 0x374042806f00f6 0x1d141f9800d002e 0x2ac3b581d70116))))) (q (q (q (q (w 0xa00bc06f010a 0x5c0ff80b90372 0x75c055876b004e 0x2143a283f3001a) (w 0x71a00bc08b00de 0x1dac00b800d0afe 0x3603780850156 0x1d5c3e08229036d)) (q (w 0x21403d876508ba 0x5e006843300de 0x1f0400c8a2b036d 0x10cc3b2845d0eae) (w 0x1ec006836b03a6 0x360378085002e 0x1d9200bc23703fd 0x112c2288757043e))) (q (q (w 0x21403d806f001a 0x9e08f801e801b 0xbe3e7804701e5 0x1722022c19f10a1) (w 0x64c23e4047831e 0x16c05180ea80df 0x182a020c0770082 0xa6014802b0f02)) (q (w 0x1f12015c3490931 0xd7202dc153136a 0x16c10f8077887a 0x1dc006405b801a) (w 0x69c3e0400d938e 0x16c0ff800d02a6 0x16e1f28334801b 0x1de384851d0e0d)))) (q (q (q (w 0x1ee32a851d0ca5 0x21600f80c102f9 0x28e317851d0c55 0x2ae38d851d0e31) (w 0x6f2058c88f01e9 0xddc12740b7806a 0x3ce19e81fe8173 0x269207ac41b0239)) (q (w 0x2ec4b2411d8a3a 0x26e01a809a823f 0x942083c293020d 0x2440ff4123830a) (w 0x4ce00482ec8123 0x22a0a2c50f0115 0x144404541538a1a 0x63e17c808a82fb))) (q (q (w 0x22a0d3c2f10115 0xbcc04541af85d6 0x6ee17a808a836f 0x22a0dec2fd0115) (w 0x74404541d585f6 0x75e1b7808a83a3 0xdd2045c50b0115 0x13f41ff421f89fa)) (q (w 0x1f627e807c8453 0x7a11ac4fd0801 0x3f400f410d821a 0x44e089801e81fb) (w 0x7a088c111003d 0xfac00f410f821e 0x9061f3801e847b 0x7a032c065003d))))))) (q (q (q (q (q (q (w 0xfa400f40b5816a 0x5560aa801e8497 0x7a0acc159003d 0x30400f410b8216) (w 0x2ce059801e8183 0x7a030c061003d 0x17400f4115822a 0x53e0a7801e80bb)) (q (w 0x7a08cc119003d 0x45c00f411b8236 0x19e0818066803f 0x894114847713f5) (w 0x147409481090626 0x45e03280ea8207 0x22a094c59b14a1 0x494134408b831e))) (q (q (w 0xe82114c2d3044b 0xaf2127c12f0292 0x9a08dc11b032a 0x40400f419580ba) (w 0x6ec0db80828203 0x6ee22a8692836f 0xd32128c24b09f5 0x22437742598326)) (q (w 0x3244e2425f8d9a 0x4ac03085e484db 0xae2146c02704f7 0x11dc00342b183e2) (w 0x20436442bf8212 0x26643b540818582 0x574028830a85c3 0x1460d3829705c6)))) (q (q (q (w 0x4fe0e8813f0295 0x2dc3ab845b0e35 0x1184349414b9296 0x80618c820083a3) (w 0x17842d880090521 0x1b12004c5d70be2 0xc9c3e342918866 0x5bc0c282e78446)) (q (w 0x3b400e806682df 0xb2c35a401d81ee 0xaee07e82ba80cf 0x17240c9806101ed) (w 0x1842e442eb869a 0x75415842ed804e 0x6f60de82ba83ab 0x17e02f807f0b91))) (q (q (w 0x112023c19f008d 0x21c3ac4045818a 0x1fe15182250a2a 0x99a043c1590105) (w 0x20a02fc2d300be 0x8920cfc29d01fa 0x1f9c345405f80be 0x9040328026853b)) (q (w 0x1a2c21987e680cb 0x1fc3ab805f053e 0x17c14786db040a 0x1f9c0be807f0eae) (w 0x1d5c02f829f0d16 0x11c14e405f80fe 0x2240a9404784ce 0x241c39f42058e7e))))) (q (q (q (q (w 0x1d5c14f829c8563 0x1fc3ab804700fe 0x11c02f80a0808f 0x17e0778116808f) (w 0x14543ab820506d9 0x193c05d829c80ff 0x1b6c28a87570a32 0x8401340a180fe)) (q (w 0x1740ac823d00be 0x67c0f985c9069a 0x6a407e812b0326 0x1fc36d857b02f6) (w 0x1d5c28c894a8043 0x227c027405f8a2a 0x12dc3ab404f85ae 0x13c13a40ef8a2a))) (q (q (w 0x1a2c096829500be 0x17c401086f301de 0x28406e85cf0bae 0x14643aa836d02a6) (w 0x1fc36d85150eae 0x8602386c1009a 0x54c1b680010465 0x1bca027c5150eae)) (q (w 0x11c360804f0586 0xac2027c64f0042 0x17e02386c1015a 0x17c36d825902f5) (w 0x14dc16186f300b6 0x11c36085cf0bc6 0x8402785150eae 0x1b0401082cd06da)))) (q (q (q (w 0x8242e44021808e 0x17e013804f8182 0x82403fc0610005 0x17402f40a1804e) (w 0x3be07e811a80bf 0x1b0406d805f0125 0x843ac8121008e 0x3042e4405f8292)) (q (w 0x83c08dc2ed022f 0x17e02f81490242 0x81609682950615 0x11c360805f01b5) (w 0x20a02fc0210eb2 0x5640a7823383aa 0x1940d7838a847b 0x36c0d7820f022e))) (q (q (w 0x843ac80470d82 0x20c0ea80da84b3 0x1d6412c8159029e 0x96602386c10042) (w 0x17c16b879b0e7d 0x4a42d6427584b2 0x266413a864e853b 0x1941a681930572)) (q (w 0x64c0bd86db022e 0x4ac08d8241069a 0x34c10482ea822f 0x13c0328293069a) (w 0x17c0108117046a 0xa7436d404f84b2 0x1c541f98801123e 0x8d41e2873f01b2)))))) (q (q (q (q (q (w 0xa0410983ab0eaa 0x43c086810b0416 0x193c04181f1057a 0xc0c1848159029e) (w 0x13c09d8155060e 0x36c12c805f0042 0x843ac80470d82 0x17e0c781b4809f)) (q (w 0x1d6402382cf0d81 0xd32027c04f0042 0xa12065c0d30196 0xb4402740d9831e) (w 0x843ac80470d82 0x11e0a187728043 0x8405883bf0701 0x2c604c81fe809f))) (q (q (w 0x36e12e84f50a65 0x2d605a82a104c9 0x195208bc1bd0465 0x1b8205ec377017a) (w 0x7fa08dc1cd0546 0xa2435a413b85a2 0x63e168867882f7 0x25d20dec2c10df5)) (q (w 0x7045114233854e 0x8422c80b68383 0xb340ff40b789be 0x1b8428e86de84b3) (w 0x996032897c84bb 0x1f3a13ac0610f9d 0x49428440b38166 0xa76097835a850b)))) (q (q (q (w 0x57411942a182aa 0x54c11b42338176 0x1b12158c1ff028a 0xb3c38e42bb82fa) (w 0xbae23286b88583 0x7fa0c1c1830d21 0x51434842ed809a 0xa1614f828485e3)) (q (w 0xd5208dc25b0235 0x111c01042f38062 0xa9c155869085eb 0xff40f7808a85f3) (w 0x7be0be80b68117 0x9140cf42b18562 0x1ad40d781eb0616 0x53c043419f8592))) (q (q (w 0x67e0aa819e810f 0xac20f5c0d10d79 0xa7c1174245850a 0x91415882d3045f) (w 0x15fc158424582a6 0xc4169835485f7 0x54c122869305f6 0x1d9a122c2b103ae)) (q (w 0x1d92158c76b0a3a 0x914230817d028a 0x54c3b542fb8042 0x117412242fd828a) (w 0x82122c2fb0042 0x17408042fb88ba 0xbfe0f782fc8203 0x6bc0fb81d50a05))))) (q (q (q (q (w 0xaa432a417b82f6 0x21820eac2f90c76 0x1941c781b700ba 0x554097829d0616) (w 0x5f43488655025a 0x9140f781d5028a 0x8f418541b783ae 0xb4431f429d835e)) (q (w 0x5ec16582fe85f3 0x91401082d10cf2 0xbfc0db82f905fe 0x6de0be876482f7) (w 0x7cc07e8275003d 0x8422e81b681fb 0x7fc16882fe836f 0x5ec15581b685f3))) (q (q (w 0xaae0a28654836f 0x2cc07e41b7836e 0x1be40d7812b0616 0x9140a28155058a) (w 0xaac0ff82f905fe 0x5ec0108461036e 0x5ee0d789aa8167 0x3e20dbc2c505fd)) (q (w 0x10c02042ab8532 0x1740c987cf12fa 0x4b415481170572 0x8f417882450256) (w 0xbfc0bd81b70df2 0x4b43484041848a 0x6bc11e830b028a 0xbfc02082c50df2)))) (q (q (q (w 0x3040324041848a 0x45c4be81590f9e 0x51409582af00be 0xbfc12282c50df2) (w 0x2cc02081d301ba 0x10e06087ce8083 0xa74095830901fa 0x1040a282c50df2)) (q (w 0xaf2020c24505fe 0x7bc020405f821a 0x2ce154867a8083 0x10617f82d10081) (w 0x7fc01084590575 0x66405a40418082 0x3f60928188816b 0x10205ac0b50c76))) (q (q (w 0x10208bc2450132 0x1f6c1b8417b8afe 0x9140bd863b0312 0x2f423080410662) (w 0x5ee12280410042 0xc20ccc377037d 0x75c5048031853e 0x91402082ff09e6)) (q (w 0xda20bdc17b01ba 0x3440b641b7835e 0xb2c10786f882db 0x6dc13b83771446) (w 0x91402082ff022e 0x2e605c88d08083 0x840bd84610081 0x45e28c87648083)))))))) (q (q (q (q (q (q (q (w 0x45a0bdc0c10bd9 0x7fc16782b1125a 0x7be28c8692836f 0x1d1a11ec1f50049) (w 0x9160208089009a 0xa764b0808706f5 0xa541a286fb05ca 0x91401285190d26)) (q (w 0xe0421981b70702 0xbc62308020848b 0x91616781b7048a 0xbe636285190d91) (w 0x91413942ff848a 0x21a180c1b70082 0xa5414e430992c2 0x1b1433c830105ca))) (q (q (w 0x91417f82c90d6a 0x6de0db802108c2 0x84223824901e5 0x6dc122829081e7) (w 0xb4c17c82cd036f 0x9162bf81b7836e 0x6fa124c5190561 0x1e6a148c1b70a3a)) (q (w 0x1d141d883f302da 0x1d1200dc0410036 0x17a42cd8a41149e 0xe42bb416d8082) (w 0x161420a8421061a 0xb7c01d833f0a3e 0xec43cd80d105ba 0x6c2a785b90e8a)))) (q (q (q (w 0x840bf804108c6 0x5b427c84e907ae 0xa4409288cf04ba 0x1ec0518077036e) (w 0x84244851d048a 0xb4c020824909ca 0xa8c112401b8492 0x6dc00d87650073)) (q (w 0x1d9428a82b082db 0x6e0b682d30036 0x146409288cf0479 0x5b6020801b036e) (w 0x15fc0bfc0630c81 0x10400d8125119e 0x4940db4225836e 0x8f60db829f04d2))) (q (q (w 0x37411e846105e5 0x6dc0b684f3044a 0x8ba0b6c01b0042 0x7ba0dbc1b70a32) (w 0x6c01081b708c2 0xe020b6c16d05a6 0x6c0b6802108c2 0x1d920b6c4330037)) (q (w 0x2dc0b6801b055a 0xaac059401b82da 0x75415086548167 0x1343b5416d8d22) (w 0x145434941b783fe 0x7be0db83930552 0x7bc0e985150395 0x10419781b71332))))) (q (q (q (q (w 0x25f41b18026836f 0x1be41348993060e 0x19543cd88a705ae 0x1a843a2857f09f6) (w 0x494467811b0ed6 0x49444a8041036e 0xe40ff411b836e 0xdb4156876a8073)) (q (w 0x71a08dc11b036f 0x8422e811b037e 0xb3c01c41cb8036 0x96401cc11b0396) (w 0x112c010411b837e 0x8422e811a8397 0xa8c12c411b8036 0xe608d80390726))) (q (q (w 0x207208dc52110a9 0x52a0f7c80d0f76 0x52e00d8039099e 0xe4010845b06f9) (w 0x71c01cc01b0296 0x89c02285b2838f 0x52c1518228808b 0x2da01cc039038e)) (q (w 0x6c01c814b899e 0x7e44af85d48037 0x1a0201cc29f044e 0x185c13f4045808a) (w 0x20c0f882bc838f 0x896219838083f3 0xd5a113c1950125 0x6d446042298036)))) (q (q (q (w 0x8f60a58224845f 0x4ac0218275004d 0x52409086f9055a 0x6c0ff82d1058a) (w 0x91600d823d0332 0x4ac124c0c10bc9 0x97600d82a484b3 0x1daa134c0650699)) (q (w 0x8f40db427586da 0x4ec3b5423d848a 0x84230823c848b 0x9fe03288d8847b) (w 0xdc2148c01b0131 0x18fc467828f0372 0xb2c1ab86428373 0x6de11e81b6853b))) (q (q (w 0x8242f642a185a2 0x8243e742dd8182 0xa8411481fe85bf 0x6dc11e8369047a) (w 0x1be404280a08453 0x6c0a481b7058a 0x8a414881ff0242 0x15fc09d4085847a)) (q (w 0x9c03082de8277 0x3be07781f2836f 0x195a099c3f10265 0x2664057422985c2) (w 0xb1c4be423d8036 0x8f44cc82410eca 0xb1437c82fb00f6 0x8a400d80bd03fe)))))) (q (q (q (q (q (w 0x1b844cc8640847b 0x25f416382348523 0x4bc03289dc8543 0x146a16fc01b02aa) (w 0x121c2ba855f0266 0x842f58a6505aa 0x10427280850036 0x8f6178823c8267)) (q (w 0x26aa113c2270615 0x71c06488150126 0x1041d686ed0366 0x266438d824d010a) (w 0x5540fb82d7025a 0x1a443a2801b025e 0x754114899902da 0x32600d80b503fe))) (q (q (w 0x1ec1c9845b0c8d 0xa440ea80c90caa 0x8d2064c23d0042 0xb7c403416d899e) (w 0x22426f8235099e 0x22435e8041010a 0x6c05a80850082 0x2d40b68024816b)) (q (w 0x137c020823d010a 0x24c0f340b58192 0x71e0a781590106 0x190402080630109) (w 0x972031c0c9016a 0x18e03180b58496 0xc2c19082ef0201 0xedc4cc82350526)))) (q (q (q (w 0x1040aa8297025e 0x20a064c01b010a 0x9a40a781590352 0xb1432182e5036a) (w 0x40600d88cf0c7e 0x40409281db0209 0x324080c6570036 0x6c2031c0b500c6)) (q (w 0x824076821300c2 0x1be44be811d0326 0x11443b282c50526 0x4bc032899903a6) (w 0x4160ff801b02aa 0x17408e81e9003d 0x26ac09781550126 0x41434881f7046a))) (q (q (w 0x10405e822903fe 0x26640aa801b010a 0x41603182f500c6 0x93432683f306a5) (w 0x6c05e81ff00f6 0x21402084e50042 0x41432b8641088e 0x18e05a80630042)) (q (w 0x2d403181050201 0x90415086f880c7 0x10400d80af058a 0x28203dc25b010a) (w 0xec19b40af8036 0x14dc2b6809d04a6 0x34447785fb0aca 0x139401083b10f36))))) (q (q (q (q (w 0x12d43a180850082 0xee28e801b00de 0x1be28e801b04fd 0x20c0f8805f01ed) (w 0x53c0ac81f30126 0xb7401d806e80bf 0xb1437c803300be 0x147417d80250146)) (q (w 0x2c4031801b00f6 0x1d1a01dc1cb0036 0x64c15c82d70f36 0x214020828d0d0a) (w 0x6c12c407b8036 0x118c1e2871c813b 0x82c15e810f0502 0x7cc049808303e2))) (q (q (w 0x27403d814f02b2 0x1dac01086f904f6 0x1d1a03dc6e30036 0x1b8c03d809d914e) (w 0x18c01d8041010a 0x1ee0e780028077 0x21426782350081 0x1a1c40187108147)) (q (w 0x13e42f4845b0252 0x10427280af07a2 0x842418063010a 0x82c0c988c0815f) (w 0x5dc27183050552 0x13e42f785650fda 0xf44120839f022a 0x120c02084e50036)))) (q (q (q (w 0x16da058c0a50042 0x3bc18582a90412 0x214020879b05ae 0x77c2e940ef8036) (w 0x30405880ef0d0e 0x2be031801b015e 0x1ea058c4cf009d 0xa041e280b103be)) (q (w 0x42c086810f0416 0x24c04181f1057a 0x2bc0a7815903e6 0x7fc05183870036) (w 0x1ee00d803b0332 0x77c02181c704c9 0x30c4d58293058e 0x7fc03d80730702))) (q (q (w 0x1ee00d803b0332 0x1e2051c4450041 0x64c07b805d0226 0xa4c0db826501a6) (w 0x1e408e805e80f3 0x1e64d5812b0086 0x1ec05180730702 0x6c01d819903fe)) (q (w 0xe4c22d86d080f7 0x9437080b30042 0xa03dc03b00f6 0x7c17482b703b2) (w 0x4b40e282a90616 0x73c2f2401f8036 0x7c0a781590106 0x4b413d81c50492))))))) (q (q (q (w 0x27406f401f8036 0x1b8c3b58693003e 0x214020803b00f6 0x694157401f80c6) (w 0x9e013822700c2 0x9c02f80cb0065 0x9044604027820e 0x9e1c082c7004e)) (q (w 0x17ac53284870029 0x175c27283bd0036 0x17842d885d90f12 0x10404285cf058a) (w 0x2a43f640158042 0xef42f58015083e 0x178c2b2824d04ae 0x8402080850b9e))) (w 0x2b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,102816619372588),(1,1327236),(2,8191345279406278180960),(3,136904902754406),(4,34438048593005913104278377149184980470786064662534),(6,136354810757161),(8,802269773511268712308472545305),(10,37885533480685901661070908144971096070),(11,1135043457619787821),(12,8449581673792694190232),(13,1867821),(14,71334150421572197374328861),(15,9298185933928266219548),(16,1867876),(18,100063074762780),(19,2765546966071598856819855589819005959477198876),(20,170436516552711),(21,16175112397),(22,119688268111623182579253278),(23,5030572432557897206616118776725624),(24,9297992278596681211944),(25,131957301051450),(26,16107511920),(27,693319266532714230747005919252),(28,100067706216502),(31,46528334626506629496075075208148549636),(32,1867902),(33,1116981778029936668),(34,109963310071848),(35,279803768724151298359854080025),(37,842274297670336615),(38,16978976813),(39,131956697792680),(40,824242852904878124),(41,125905155432492),(42,900803498022609028),(43,7379508346144344973384),(44,15839568053),(45,16980221996),(46,79724055724060),(47,1062952327201521692),(49,15301050392),(50,923325894473646108),(51,837768495126446109),(52,279803768724151286813908172808),(54,263409273149520001425987293320215844521810597800779782),(55,75264266374145848099340316),(56,810731505810702365),(57,16711024680),(58,1135039055009325101),(59,8053981251),(60,74962292709766464511770652),(62,1076488965479981159),(63,89069904560156),(64,9297983256002384322605),(66,1867872),(67,11678261276),(68,572023679639806007),(69,463044889358518253313327898669),(70,1121522214585532518),(71,891812793053126758),(72,1139510773363253300),(73,12819325072),(74,594277717746996138682736648340),(75,136901748514982),(76,12147064860),(77,131954818023527),(79,1860056471669530677),(80,8117409653533383688220),(83,21104029974472660134309260254442102790),(85,109959216758856),(90,16980410396),(91,16107995257),(92,100617461628972),(93,12282306713),(94,99513855737880),(95,9297978738109106298977),(99,900812292571930664),(100,9298185934480236920860),(101,16175177772),(102,1085471975143637145),(103,131954817949737),(106,1031434826929086508),(108,842274297670320254),(109,15385147561309498679333),(111,16711630906),(113,314466089676631044961043947540),(114,132507057823788),(116,9298280510620221448295),(117,1062946280089681964),(118,1062946280492531756),(120,130307497500716),(121,72846193171336718529273908),(122,130307496837232),(123,1062946280492335148),(124,136351723749416),(125,139100771770537),(126,99517144072220),(127,125356808249373),(129,616563357873022722258257305702),(132,15973531750),(134,88521089064988),(136,85222151528476),(139,139104864895088),(140,990879889287708700),(141,970660447901547328963482877958),(142,132507056930860),(143,109963445133481),(144,10805313564),(145,1062975418691510316),(146,12147925020),(147,227056601096242),(148,15237582615368918556697),(149,102815276302364),(150,11879653420),(151,10268876828),(152,102815814148140),(153,34897589212018486148671903580888906430959788982278),(155,132506520723500),(156,15369576492),(157,84121029115933),(158,302086991847196984601066487833),(159,71335294218790557849731174),(160,125906363687014),(162,2039934),(164,14831845404),(165,15301812337),(166,900788103315980329),(167,10805829660),(168,1121497474567315558),(169,2072702),(170,10805780508),(171,100067035111527),(172,10805714972),(173,16978903068),(175,10805780576),(176,16980484140),(177,132506520461356),(178,1058471819668267052),(180,15369429173),(181,136901681381501),(182,1135043454062960737),(183,8449514108250390691884),(184,1080994211086336053),(185,900819992307867750),(186,614084756309148540469307080732),(188,130307900350508),(189,1080952981010907164),(190,1974398),(191,6715299459800746434584),(192,102816619503718),(193,99517077585960),(194,125905155678252),(195,102816552403095),(196,99517144924204),(198,9150400305012231389304),(199,810740300292358173),(201,129205167022124),(202,8117288049746173591580),(205,8892362069009083990060),(206,139100503080984),(207,3732409076568811244832171690926108),(211,12819292286),(213,1135017065582567527),(214,136347495350312),(215,12819325054),(218,129205368479788),(220,824242298182533144),(221,1134999473396588647),(222,1135009369000681517),(223,136351589531688),(224,74960079298661847936204902),(225,125907571597356),(228,100616522457190),(230,828762390618603548),(232,1134999473396588645),(234,101712878960664),(235,1032288),(238,38387896273768300467904562),(239,842266049990410284),(240,12148056108),(245,810678172986318871),(246,1031423830670934040),(247,314473646385385896419793641534),(250,9297731038480131956791),(252,7010605008011702435884),(253,623997041630780703308922593305),(254,6641399890215078125620),(255,12080578612),(256,1085493417768034348),(257,138546787590257),(258,855784545857044524),(259,15369281580),(260,12550692908),(262,125907840032812),(263,104466155331628),(264,125907571646627),(266,855785095612858412),(268,125906229305388),(269,16980476000),(270,16711737528),(271,14966571135),(272,1396185707433091110),(273,1067479017848209452),(274,7516979240),(276,138546787581976),(277,139100973129772),(278,12282404892),(279,7527127368818309300264),(280,99516675170390),(281,118758598451345),(282,1135043461646377057),(283,1135043453592707117),(284,15906676780),(285,1117002666804650087),(287,139103590228012),(288,14832738332),(289,109962438058087),(290,1135043457619787805),(293,16980353052),(295,972885281919991836),(296,16980475932),(299,11363649242107861999621),(303,6863008520379243962426),(304,1085493417432391724),(305,129207985537068),(306,74962034612990817195098140),(310,12618253059788175581271),(312,900812294652370968),(313,6715425560590312808500),(314,136347764326496),(315,12147916844),(316,6899870506421901688876),(318,1058437182904361004),(321,16711581748),(322,12148088860),(323,11437445226701668032534),(324,102261359812637),(325,16980025388),(329,16174686252),(333,1062975419564089446),(334,6678405970548647763992),(338,16980344876),(341,101717107474472),(342,2039904),(344,138546787582064),(345,130854165962854),(346,132506520559660),(349,98964503134260),(351,136905104080998),(352,1135017062092415021),(355,1085496715362746412),(364,125905088454700),(369,100615582777446),(371,1031423281586405420),(373,900818889641697332),(374,139100301492269),(376,15301812265),(377,76169005113764627656015900),(378,15301812327),(379,63473212966840620113051787593081520194),(381,15301746729),(382,8456732792),(388,6899911046515465134108),(390,1459208065542299652),(393,891812793053102182),(394,129757741391916),(395,12147793964),(397,990910678767673506),(398,125907571646597),(400,12819292304),(403,129757741097004),(405,1638599),(406,1630311),(409,15237582618668392996917),(412,12148088876),(413,104465886945382),(417,1031434827666456616),(419,132507057823868),(422,1917132),(424,125905424130092),(434,63477776662525350198251488616657911895),(436,102262970974237),(437,14564270176),(438,2072672),(443,16711589932),(447,138550612819992),(448,16107044904),(450,16711131195),(451,136901680930869),(457,16711753912),(467,136901479964774),(475,842273745900716076),(481,14563876960),(495,14832738400),(537,1974368),(581,132506923606118),(587,139104396026020),(608,1062975419429871718),(609,132506923352166),(611,12148088997),(616,1085467027341336678),(653,1806001730732261442),(659,15369412756),(661,1022658160791780352323805003826),(664,30529029805961730265759748),(667,3547417),(669,3350793),(675,15369576629),(682,100617461006376),(686,3252517),(687,3219773),(690,3547445),(691,15369412773),(694,3547447),(703,1482905),(705,3252549),(717,3383639),(720,13355991172),(725,59848469349190228232175640),(728,3514721),(731,92369849450536),(733,3416421),(736,1482921),(742,227057339220018),(743,206716306989081),(750,89070643478552),(754,138549337817212),(755,1085496715094859878),(760,3383679),(766,1396149973036736550),(769,15369707701),(777,1031434826929086567),(892,12483231802),(962,3383607),(964,3416445),(971,1139547061073256568),(973,4685909891718998056985),(976,106390158035981836828803097),(984,60453080143750191348121732),(986,1720444882952609847),(992,15839568073),(994,15369576612),(995,98966919217204),(999,136350314561656),(1000,206716306989143),(1005,101167217844387),(1006,15705350341),(1014,1387138925356941332),(1024,102816686727318),(1028,1031445275444060308),(1034,761192459732680849),(1040,15369314437),(1043,129757741392035),(1051,84628386370166254490329113),(1056,14966800539),(1061,11363649243207575085076),(1066,1720444885033271358),(1074,1139547061072363564),(1075,131954818097193),(1091,1720444884831944751),(1106,136903694672053),(1107,4685909891718796730393),(1113,128656552132660),(1115,139103993372892),(1128,12282405028),(1133,139104396026052),(1134,138554170245244),(1136,125906430894124),(1137,1720444884026351671),(1139,837725059920863261),(1143,14093884496544365551703),(1157,1022658462838767802048319635460),(1160,15839568089),(1176,16175112356),(1180,16980418761),(1183,125907571744937),(1195,1720444885033402462),(1201,102816686727334),(1203,756674562896945192),(1207,1117018613012013176),(1214,136355146989688),(1215,128656552181818),(1227,129205166956698),(1228,2039961),(1229,7969822190145161535621),(1230,132506923606180),(1233,1117023015084687404),(1237,102262970974261),(1240,8892402629993502482569),(1251,16175112393),(1255,1116981778298609784),(1257,1031443075414147208),(1259,125906229436456),(1268,1080973873946353718),(1281,1116985074618523721),(1288,1031445275443667077),(1294,1134975279509479447),(1297,1116992224263053432),(1302,9187509983536232071320),(1309,125906229297192),(1330,1711436585059000412),(1332,84628386433217749590450201),(1333,1135043458022932600),(1335,1135007165279805469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438361 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2a4298890b0a55 0x93412b85d70fda 0x2142e785e30aca 0x173201dc0210082) (w 0x175c272803b083a 0x10404285cf049a 0x541e983d70042 0x9200ac0850296)) (q (w 0x1e14014801508b2 0x21401085cf0bae 0x85c036401580c6 0xef447182210f6a) (w 0x16c42eb85f10f0a 0x10404285cf0bc2 0xef453281330053 0x17643c485d70be2))) (q (q (w 0x842e785e10b62 0x49c014403b810a 0x175c2f8825511c6 0xa602080850b9e) (w 0x3e007801301cd 0x10840c581670b99 0x4e010801b061a 0x1040a384030235)) (q (w 0x3c2104061810a 0x105400980610022 0x157c2c1855d0a36 0x6c16a85730aea) (w 0x175c2f884e5077a 0x17642dd85e30a6e 0xa41eb80410b9e 0x52c042803b07a6)))) (q (q (q (w 0x22ca007c02108be 0x17c01380650312 0x19f2008c381058e 0x4600886b50312) (w 0x29409281eb01c1 0x120417b84030022 0xf5c014800f08fe 0x37400d803b07a6)) (q (w 0x17c427283bd09be 0x173c2f185370bae 0x52c02080850042 0xbd403182f1002a) (w 0x180407e8606801f 0x19ec14f86b28023 0x440078013839a 0x3e00d82f1002a))) (q (q (w 0x1b8c02081f50109 0x812007c01f001e 0x4614a82e50612 0x137c33c80f30469) (w 0x6c2aa8041010a 0x2940ca4015801e 0xcec01b83210606 0xef426f801b046a)) (q (w 0x2142e785e30a6e 0x259c020401f8082 0x2c2db4027810a 0xb4035803e8017) (w 0xa62c285830a76 0xa418680db0841 0x12d420a82b30016 0x255c42a888705ee))))) (q (q (q (q (w 0x116422f84f7004e 0x17c427283bd04de 0x16ec2f185370bae 0x173c1eb83d30bb2) (w 0x84020808500c6 0x5400783d1003e 0x9044bf400b80c6 0x6c008801f0bce)) (q (w 0x10401380088053 0x121c014845f010a 0x52c27c8a650702 0x8400782c50016) (w 0x17643c484e5077a 0x21403180150b9e 0xb1430740098082 0x6c00486010022))) (q (q (w 0x842238015001e 0x7a004c02108c2 0x1bec2eb83d10666 0x2142e786930022) (w 0x3c11686c90082 0x18c01080090036 0x2c1b287468017 0xa5400886fb09e2)) (q (w 0x17c41de8693025a 0x173c2f085b10bae 0x18c004801b001e 0x842308041010a) (w 0x14740a8804e8013 0x3e4155800b8726 0x1114004800f002b 0x2400780f900e6)))) (q (q (q (w 0x44407b401f8042 0xa4c0218131057a 0x9e02f876504ca 0x25c03781c902f5) (w 0x6d402f80270a3a 0xca013c01b05ca 0x1be400d8027023a 0x2e40ff82c508ba)) (q (w 0x84004800f0036 0x8400f844b003e 0xe4c0d583a6803f 0x117434940278532) (w 0x7c3b582b1004e 0x26010800f0012 0x3e02082730109 0x1c02004c0b50011))) (q (q (w 0x1b3c02080850112 0x118433f401f8012 0x175c04f86e70302 0x10406486450b9e) (w 0x1adc0108311010a 0x111c004801f045a 0x4f200fc0b50042 0xc44187870b09ca)) (q (w 0x9343228041010a 0x6c1bb82830d9e 0x2e14c800a804f 0x266428a8027088a) (w 0x2400f870900ee 0x1f6c11840098042 0x1a1c00d829f0312 0x9e01c867a803f)))))) (q (q (q (q (q (w 0x2140138089003d 0x84230800f0082 0xf6c3d086bc801f 0x50c00d85550d92) (w 0x173c2f085b10012 0x3c1788041010a 0x7e00d800f0372 0x7c013c519016d)) (q (w 0x3841688a1c803f 0xef42e785e30a6e 0x2405680850286 0x5fc00482d10dc6) (w 0x7c01380850082 0x8422381808053 0x2416882c30df6 0x8400482d103a2))) (q (q (w 0xb9407d822e805b 0xb400d800901fe 0x6c016805b05e2 0x1d1a00fc01f0052) (w 0x214044800905a2 0x9c0048a6f0082 0x155433c400f801e 0x6c01080bb08c2)) (q (w 0x6c0008288804f 0x7c01380210012 0x29c3a24001801e 0x6fc04280090c5e) (w 0x6c00080bd06ee 0x64c4be400f8082 0x1be416b82b900b6 0x1dac3a288a70f36)))) (q (q (q (w 0x2f40208085001e 0x400d83770dc2 0x7e1688008801f 0x2b43a283b101c5) (w 0x7fc04280090286 0x9e0208001001e 0x64c0c388150039 0x19544e7886512fa)) (q (w 0x4b40ef805b004e 0x7c00486910ed6 0x400d800f03fe 0x29a4094854e803b) (w 0x10400480850e8e 0x266428a86570053 0x3c0ff801f003a 0x8400482890002))) (q (q (w 0x76000800f03fe 0x45a016c9cf005d 0x400f876b05f6 0x400e800f03fe) (w 0x158c0948746805f 0x8432b80ad1096 0x1044cc8009010a 0x7c00e802f0a2a)) (q (w 0x76007800103fe 0x1b84004851514dd 0x3c0ff801d0002 0xb443b5401d8002) (w 0x3c0ff8009005f 0x83c01640338002 0xf1c00d82330126 0x13c40ee402d8002))))) (q (q (q (q (w 0x104c004802d11ce 0x7fc348824d0042 0xcc08b84b9001e 0x195402081d5003a) (w 0x45c11d8001004e 0x112c00e80010066 0xa200ec021003a 0x8a2013c00905a2)) (q (w 0x4004802705a2 0x3c0ff801d0a2a 0x1454370401d8002 0x7fc00e8a6f0002) (w 0x3e0008009001e 0x1ca00ac0010029 0x5428a82d101d2 0x7fc00480f90556))) (q (q (w 0x56000801b0172 0x7600d82e50455 0x2e40ff82890011 0x3c01080010036) (w 0xb443b5801d0043 0x6c05c81ff0012 0x2c004c001001e 0x12c010400b801e)) (q (w 0xa64005801503a6 0x1c2a004c00f0012 0x6c1bb8283003e 0x145400480010e12) (w 0x600080090e12 0xad433c40098836 0x2e00080e5062a 0x1af2007c2f30cf1)))) (q (q (q (w 0x374044800f050a 0x4c0be83810866 0xe0400582d30702 0x684268818c8017) (w 0xe0400581ff0d22 0x151c111400b8002 0xd0a007c0010f82 0x4e17580010a8e)) (q (w 0x400981251475 0xce406340158016 0x4c16980010a8e 0x1ec2005c00b002a) (w 0xa7c3e2826b0382 0x7fc34888210342 0x2e00080dd0016 0x1acc0be81fd0865))) (q (q (w 0x5623386c48027 0x149c00040138026 0xa00ec1250037 0x200fc3270246) (w 0x7416982770432 0x9da005c00b0026 0x65c16c401385a6 0x4c16980011446)) (q (w 0x2e00581ff003a 0x2fc2a3814d0d25 0x1d9a009c0010b82 0x1a4c009817d08ce) (w 0x2c3b586c90b82 0x4e0fe81fe8017 0x28442080950009 0xf0c09781490232))))))) (q (q (q (q (q (q (w 0x7c000402182be 0x41118067003f 0x3e00784330042 0x3a013c2070001) (w 0x1b12007c6b30026 0x58c014c6b908ca 0xb600081ff01aa 0xce00082230f81)) (q (w 0x4111813f0699 0x4bc0aa80650656 0x83c17340338066 0xcc16586b5035e) (w 0x2016c02d0002 0x3c0164033884a 0x87c09a8996801f 0x25416480050d6a))) (q (q (w 0x41e1880902be 0xc7c459832b0986 0x93c4048a110006 0x41e1812f0292) (w 0x3c359801305a6 0xb4c153819e800b 0x19e40be80148027 0x3c00281ff0026)) (q (w 0x262002c00b0c7e 0x2007c57f053a 0x3c2bf82d303da 0x1b22002c0050016) (w 0x16005800506fe 0x1ae2005c1410001 0x271c000400f88d6 0x19e40ff800f0027)))) (q (q (q (w 0x19e40ff80150016 0x39414d400f8016 0x1200ac001026e 0x275c000400f801e) (w 0x8b201bc8d1005b 0x414788e105a6 0xee18c80008073 0x201fc42d0001)) (q (w 0xc8c00040418846 0x13e25180008087 0x202dc0f10001 0x644000405f8346) (w 0x18e214800080c3 0x2033c4910001 0x66c000406b82f2 0x1be410800080db))) (q (q (w 0x203bc8b70001 0x1e5c000407b91b6 0x21610680008107 0x204ac3470001) (w 0x24e400040978f82 0x2763ee80008133 0x204fc9d30001 0x28b400040a1933a)) (q (w 0x6600c80008147 0x2052c93f0001 0x98c00040a984c2 0x2c64888000815f) (w 0x2059c5670001 0x202400040b58982 0x2f63e28000816f 0x2060c8270001))))) (q (q (q (q (w 0x184c00040c3892e 0x34e18e80008193 0x206ac6030001 0x242d540db8916) (w 0x38649880008013 0x202cc0590001 0x25bc00040e38422 0x39e0b2800081cb)) (q (w 0x2074c1850001 0xc9c00040ef8472 0x3ce4d1800081e3 0x207bc23f0001) (w 0x14c00040fb86a2 0x3f60e1800080a7 0x2046c08d0001 0x48c00040ff82d2))) (q (q (w 0x41609c80008203 0x2006c00d0001 0x40c00040f581ea 0xae01580008207) (w 0x2083c16f0001 0xe400740018402 0x25404b4039800a 0x254235871c812b)) (q (w 0x80c3b34037806e 0xe43b58037012b 0x99a002c005001e 0x9f41a6400f805a) (w 0x2342638102805b 0xde151821d028a 0xde01b80d51149 0x18a002c0050506)))) (q (q (q (w 0xa01cc0af013a 0x219c06340af8086 0x3560138038818f 0x40607881010f9d) (w 0x352081c0950ed5 0x1daa06ac005059e 0x354371843303ea 0x15a081c0d50206)) (q (w 0x31c1c040578772 0x2dc01040c790ce 0x861e1812f0292 0x3ec01c410b85a2) (w 0x43e035834c8073 0x3a407d85a1011d 0x13cc06a408f80a6 0x17e02f800281ab))) (q (q (w 0xa92088c2cf0009 0x44e0b0803f0732 0x92c0a180ad00d1 0x2b4125406987a2) (w 0x56a056c7ed054a 0x2b433d86d1106e 0x173c2f185650a6e 0x58404b80f704e6)) (q (w 0x58404b80f704e2 0x86c08981e102ee 0x1a408b40ad82c2 0x1c6c0ff82a5007a) (w 0x2b432a82750d22 0x3dc04b811303c2 0x27201ec0d502c2 0x40c031803300ce)))))) (q (q (q (q (q (w 0x131c03787c680d3 0x1aca030c04d00c2 0x184034406f809a 0x31a030c103007a) (w 0x18405e81030186 0x22402686bc80c3 0x40c01e806980de 0xd3201ec0610166)) (q (w 0xf41b6406180ce 0x20c04b403d8206 0x1be041803280cf 0x1ba006c00d0d21) (w 0xf4081800d01ca 0x1be10180f4807b 0xf4041c17d0129 0x13c030409581aa))) (q (q (w 0xf40a9809480c3 0x25401e82fc812b 0xb3c037403d81aa 0x412037c105012e) (w 0xcac05a4095859e 0x3bc002806f007a 0x2b607485e4813b 0x16e02d806b11b9)) (q (w 0x1d9c01580db0699 0xb3c349871d08d2 0x1bc01e800b013a 0x3a4016402b800a) (w 0x26aa016c0850392 0xac3b58005003e 0x1dac167802b01e6 0xa015c0050056)))) (q (q (q (w 0x9c01f406f81e2 0x9e15281610732 0x25c07f85190051 0x1340158061007a) (w 0x11a013c02b004e 0xa9413a825107a2 0x1d9402684f302c2 0x3fc28c871b03fe)) (q (w 0x67401381ad00ce 0x9e01e826f0056 0xa014c06100b1 0xae07780f1005a) (w 0x232016c04f0699 0xf607d82a9043a 0xfe021805300c5 0xf410485a10625))) (q (q (w 0x11a4349403f807e 0xf40b582b10e3a 0x41401f84df006e 0x304001403d804e) (w 0x5cc01980410046 0xafa01fc0970066 0x7ea023c2a9043a 0x137c158869308d2)) (q (w 0xf401f82cf008e 0x51401380370506 0x11dc058403d804e 0x8742718109000e) (w 0x3a42ee40078532 0xcc0118007007a 0xa0c16780270082 0xdc003803d0cae))))) (q (q (q (q (w 0xb3c0774023804e 0x1c01e86570046 0x1e01380370506 0x1e0038515004d) (w 0x5400282350215 0x141678103000e 0xb0c11a80208047 0x8c1db80150df6)) (q (w 0x560818005000e 0x1bec2cd826d1001 0xa5c3e880810bae 0x6f2010c0070e8e) (w 0x266c2f281c912c6 0x57400a80210786 0xa5c002802305c6 0x1daa00ac0070206))) (q (q (w 0x2f200ac0150046 0x43c0374021811e 0x4bc0aa80650256 0x4fc4bf4023800e) (w 0x4bc0aa80650072 0x1ac4bf4027800e 0xdc1958026806f 0x4bc0aa80650046)) (q (w 0x8400382c505a2 0xca010c005002a 0x8402d80f1015a 0x5404181110043) (w 0x8c088876a8047 0x14400340218042 0xae2011c021002a 0x36440080d70116)))) (q (q (q (w 0x9e0d38007052e 0x9c0de81110045 0x5401080050046 0x86a002c01503ae) (w 0x5614581610122 0x97a00fc161003d 0x94410d801f0586 0x5600a815302c2)) (q (w 0x1400a81610201 0xb6c0f78744803f 0x1c6c00f86f909e2 0xf4400a86e10eca) (w 0x14640a982a50436 0xac0028161012e 0x15fc034836c802b 0x7e0028015000e))) (q (q (w 0x54a010c0990009 0xb200fc005003e 0x8e00284fb00ee 0x8c1cc807b018d) (w 0x8400f800b000a 0x7e01480048017 0x2c00a82ed0009 0x160038999003e)) (q (w 0x5640a7809303f1 0x38c02f80bc800f 0x1422a86788017 0x2c08282cf002b) (w 0x7c04a81fe803f 0x7c0dd876a803f 0x7400fc0050016 0x8606481ba803b)))))))) (q (q (q (q (q (q (w 0x852011c44d0009 0x12400140278552 0xf14051809f01c6 0x1400e8003865a) (w 0x7a00ec01d1332 0xb4c0004029814a 0x1422a83808003 0x600e80010046)) (q (w 0xb4c18b820f0f9d 0x1c240538369035e 0xb4c05c402b8c5e 0x1954348802b0dc2) (w 0x7c00e80010e8a 0xa40dd40018052 0x14000801f8ed6 0xcbc16880088003))) (q (q (w 0x74002832d01ba 0xb4400a40098002 0x15fc00e800903a6 0x400e813b0002) (w 0x1dac01080008013 0x12000c0050012 0x44cc80010006 0x25c169806a8003)) (q (w 0xb4c07e40039166 0x39c22a897c8013 0x34c0c74015800a 0x861b580b700e2) (w 0x841ef82d10005 0x62001c001003a 0x41b5800303a6 0x16da001c005065a)))) (q (q (q (w 0x7400d80c50012 0xc6a00cc003014a 0xdac001801d0012 0xb4c00a40098002) (w 0xec00e800907be 0xe00c80010006 0x7416982d1020d 0x7c001857f0006)) (q (w 0x600082ad000a 0x1d0c36f80890ec9 0x8c22886908007 0x14009800b0006) (w 0xe0422a87648007 0x142268009800a 0x5622880048017 0xc004800b01f2))) (q (q (w 0x146401a40038026 0x400181528013 0xc1b680008007 0xc28a80008007) (w 0x55c02a81e48003 0x3ac02180ed00ba 0x406580a901f6 0x7fa001c005048e)) (q (w 0x114c002400b84e6 0xd400182cf0e3a 0x2c00182370002 0x3ec0194003806a) (w 0xd400182cd0196 0x43413c40038016 0x1e07d8087000e 0x3ea001c16d0005))))) (q (q (q (q (w 0x17f40d981e3059e 0xb5c27085d70f0a 0x401280cd00ae 0xd41238155054e) (w 0x3940704013817e 0xc00580350026 0xb4405f400382da 0xe001800b005e)) (q (w 0x14005c0010485 0xb3c03c87648027 0x5b4009876b03fe 0x6400982448033) (w 0x22001c0030027 0x6e00180198046 0x6c38d844f0011 0xe00280030002))) (q (q (w 0xc00680050016 0x422986b88007 0x1f44d84009800a 0x32c050804300aa) (w 0x1407d80a900da 0x2c22982c08017 0xa5401a8247023e 0x3e400080bb0012)) (q (w 0x5b4002800303a6 0x2607480328007 0x90a001c0030025 0x1400180010032) (w 0x1c6c22781168017 0x1400180010016 0x2e28c87188007 0x5c400480af0081)))) (q (q (q (w 0xc15d817d0ece 0x36001817c8013 0x1d2009c0030575 0x260048013001a) (w 0x1134004800302a5 0x1fc0754009800a 0x3cc107812d01f6 0x29ac0048003035e)) (q (w 0x280c00480170012 0x7fc000871b05a2 0x54c00280090ed6 0xe0421980038006) (w 0x1422a8005089a 0xb3c0a481748013 0x2400181ff05a2 0x341688120801b))) (q (q (w 0x9d400481ff0006 0x9a001c0090006 0x15b41438681000e 0x23bc16b80df0bf6) (w 0x1c443cd80d1114e 0xc14180010c8e 0x139422780050972 0x26c4f4815b0356)) (q (w 0x1400080030a3a 0x2628a81aa800f 0x26c141800705a2 0x1400080030a3a) (w 0xa0c1678008800f 0x4001851d0136 0x1ca003c005000e 0x4001851d019e)))))) (q (q (q (w 0x441c34009800a 0x37a006c0030506 0xb4400683850096 0xa6428a80090356) (w 0xc1418001000e 0x1340d54007800a 0x40038009059e 0xab400280030506)) (q (w 0x51400189990006 0x402240038006 0x115405540078006 0x11440028001000e) (w 0xa003c005000e 0xc2798031001e 0x242bf80028013 0x1e002800708ae))) (q (q (w 0x892004c44f0009 0x17040014007800e 0x340048680801b 0x60a003c0070002) (w 0x115400340098b82 0x115c055400d800a 0x140038001001a 0x1e002800708a2)) (q (w 0x114c000800b0e39 0x26a005c005000e 0x400582b10a32 0x1134000c005000e) (w 0x240014005800a 0x8015000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h30 h52 h58 h59 h64 h73 h96 h105 h107 h109 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2438361 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1075 u69 69),Z2435,Z3899⟩,⟨(R u71 Z332 71),Z1384,Z2758,Z3987⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R u128 (R u96 Z1641 96) 128),(R (R Z3232 u59 59) u64 64),(R Z4087 u107 107)⟩,⟨Z878,Z2028,Z3620,Z878⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1169 71),(R Z2566 u58 58),Z3926⟩,⟨(R u1 Z395 1),(R u96 Z1432 96),Z2795,Z4007⟩,⟨Z705,(R u106 Z1756 106),(R u128 (R u96 Z3310 96) 128),(R Z4116 u107 107)⟩,⟨Z905,(R (R u106 Z2169 106) u122 122),Z3722,Z905⟩⟩,⟨⟨Z178,(R u96 Z1223 96),(R (R Z2645 u116 116) u123 123),Z3943⟩,⟨(R u106 Z484 106),(R u30 Z1505 30),Z2833,Z4028⟩,⟨Z769,(R u37 Z1880 37),Z3385,(R Z4142 u107 107)⟩,⟨Z947,(R u106 Z2260 106),Z3823,Z947⟩⟩,⟨⟨Z290,(R (R Z1312 u28 28) u58 58),(R u52 Z2662 52),Z3964⟩,⟨(R Z569 u28 28),(R Z1574 u32 32),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z4047⟩,⟨Z806,(R u101 Z1940 101),Z3519,Z4160⟩,⟨Z1017,(R u106 Z2367 106),Z3863,Z1017⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1109,(R Z2456 u64 64),Z3904⟩,⟨(R u7 Z341 7),(R (R Z1391 u89 89) u123 123),Z2771,Z3992⟩,⟨(R u30 Z671 30),(R u128 (R u96 Z1652 96) 128),(R u128 Z3246 128),Z4097⟩,⟨Z884,Z2049,Z3645,Z884⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1177,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3930⟩,⟨Z443,(R u96 Z1438 96),Z2799,Z4012⟩,⟨(R u7 Z725 7),Z1788,Z3322,Z4122⟩,⟨Z909,(R Z2195 u59 59),Z3756,Z909⟩⟩,⟨⟨Z183,Z1227,(R u52 Z2650 52),Z3949⟩,⟨Z493,(R u30 Z1509 30),Z2855,Z4032⟩,⟨(R Z779 u32 32),(R u101 Z1892 101),Z3401,Z4147⟩,⟨Z958,(R u106 Z2265 106),Z3829,Z958⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1337 u89 89) u94 94) u122 122),(R u52 Z2666 52),Z3973⟩,⟨Z579,(R u96 Z1582 96),(R u57 Z3111 57),Z4053⟩,⟨(R u1 Z821 1),(R u37 (R u7 Z1962 7) 37),Z3575,Z4164⟩,⟨(R Z1021 u116 116),(R u106 Z2374 106),Z3873,(R Z1021 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1127 u94 94),Z2483,Z3908⟩,⟨(R u71 Z361 71),Z1422,Z2784,Z3996⟩,⟨Z683,(R u37 (R u1 Z1678 1) 37),(R u128 (R u96 Z3299 96) 128),(R Z4106 u107 107)⟩,⟨Z894,Z2060,Z3666,Z894⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1210 96),(R u52 Z2600 52),Z3934⟩,⟨(R Z465 u42 42),Z1447,Z2804,Z4016⟩,⟨(R u71 Z742 71),(R u52 Z1824 52),Z3328,Z4126⟩,⟨Z914,Z2230,Z3762,Z914⟩⟩,⟨⟨Z187,(R u57 Z1244 57),(R u52 Z2654 52),Z3955⟩,⟨Z503,(R u30 Z1519 30),Z2869,Z4038⟩,⟨(R u96 Z790 96),(R u37 Z1907 37),Z3434,Z4151⟩,⟨Z969,Z2329,Z3837,Z969⟩⟩,⟨⟨(R u7 Z316 7),Z1352,(R u37 Z2703 37),Z3977⟩,⟨Z595,(R u96 Z1586 96),(R u57 Z3118 57),Z4058⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1988 71) 101),Z3599,(R u65 Z843 65)⟩,⟨Z1051,Z2385,Z3880,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1149 7),Z2511,Z3919⟩,⟨(R u71 Z369 71),(R u96 Z1427 96),Z2791,Z4000⟩,⟨(R Z701 u94 94),(R u106 Z1752 106),(R u128 (R u96 Z3305 96) 128),Z4110⟩,⟨Z901,(R u106 (R u105 Z2148 105) 106),Z3696,Z901⟩⟩,⟨⟨Z155,(R u96 Z1219 96),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3939⟩,⟨Z480,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2811,Z4022⟩,⟨Z754,(R Z1869 u116 116),Z3341,Z4130⟩,⟨Z926,Z2240,Z3775,Z926⟩⟩,⟨⟨Z284,(R u57 Z1251 57),(R u52 Z2658 52),Z3960⟩,⟨(R (R Z541 u73 73) u107 107),Z1564,(R u57 Z2923 57),Z4043⟩,⟨(R u96 Z798 96),(R u101 Z1933 101),Z3469,Z4156⟩,⟨(R u52 Z980 52),Z2344,Z3859,(R u52 Z980 52)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1364 u28 28) u59 59),(R u101 Z2736 101),Z3981⟩,⟨Z599,Z1592,(R (R Z3179 u58 58) u64 64),Z4062⟩,⟨Z869,Z2011,Z3609,Z869⟩,⟨Z1060,Z2406,Z3885,Z1060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1076,Z2439,Z3900⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1388 u89 89),Z2764,Z3988⟩,⟨Z652,(R u128 (R u96 Z1642 96) 128),(R (R Z3233 u59 59) u64 64),Z4091⟩,⟨Z879,Z2029,Z3635,Z879⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1171 71),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3927⟩,⟨(R Z410 u41 41),(R u96 Z1433 96),Z2796,(R Z4009 u107 107)⟩,⟨(R u7 Z713 7),(R u106 Z1758 106),(R u128 Z3311 128),Z4119⟩,⟨Z906,(R (R Z2191 u41 41) u59 59),Z3724,Z906⟩⟩,⟨⟨Z179,Z1224,(R (R Z2646 u113 113) u123 123),Z3944⟩,⟨(R u106 Z485 106),(R u30 Z1506 30),Z2837,Z4029⟩,⟨Z771,(R u37 Z1885 37),Z3386,(R Z4143 u107 107)⟩,⟨Z948,(R u106 Z2262 106),Z3824,Z948⟩⟩,⟨⟨Z291,Z1328,(R u52 Z2663 52),Z3968⟩,⟨(R Z570 u28 28),(R Z1577 u32 32),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4048⟩,⟨Z811,(R u101 Z1941 101),Z3563,Z4161⟩,⟨(R Z1018 u116 116),(R u106 Z2368 106),Z3864,(R Z1018 u116 116)⟩⟩⟩,⟨⟨⟨Z35,(R Z1123 u94 94),(R Z2458 u64 64),Z3905⟩,⟨(R u7 Z342 7),(R Z1392 u123 123),Z2780,Z3993⟩,⟨Z679,(R u96 (R Z1653 u94 94) 96),(R (R Z3263 u123 123) u125 125),Z4099⟩,⟨Z885,Z2054,Z3651,Z885⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1182,(R (R Z2592 u113 113) u122 122),Z3931⟩,⟨Z451,(R u96 Z1439 96),Z2800,Z4013⟩,⟨(R u71 Z733 71),(R (R Z1813 u97 97) u107 107),Z3323,Z4123⟩,⟨Z910,Z2223,Z3757,Z910⟩⟩,⟨⟨Z184,(R u96 Z1228 96),(R u52 Z2651 52),Z3950⟩,⟨Z496,(R u30 Z1510 30),Z2856,Z4033⟩,⟨(R Z782 u32 32),(R u101 Z1896 101),Z3413,Z4148⟩,⟨Z961,Z2269,Z3830,Z961⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1338 u89 89) u122 122),(R u52 Z2667 52),Z3974⟩,⟨Z581,(R u96 Z1583 96),(R u57 Z3112 57),Z4054⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1971 7) 37),Z3578,Z4165⟩,⟨(R Z1022 u116 116),Z2375,Z3874,(R Z1022 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1128 u94 94),(R u57 Z2490 57),Z3913⟩,⟨(R u71 Z366 71),Z1424,Z2786,Z3997⟩,⟨Z687,(R Z1734 u42 42),(R u128 (R u96 Z3300 96) 128),Z4107⟩,⟨Z895,Z2061,Z3670,Z895⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1212,(R u52 Z2604 52),Z3935⟩,⟨Z477,(R u30 Z1450 30),Z2805,Z4017⟩,⟨(R u71 Z745 71),(R Z1865 u116 116),Z3331,Z4127⟩,⟨Z917,Z2231,Z3763,Z917⟩⟩,⟨⟨Z188,(R u57 Z1245 57),(R u52 Z2655 52),Z3956⟩,⟨Z509,(R u30 Z1520 30),(R Z2883 u64 64),Z4039⟩,⟨Z795,(R u37 Z1910 37),Z3437,Z4153⟩,⟨Z970,Z2332,Z3840,Z970⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1353,(R u37 Z2712 37),Z3978⟩,⟨Z596,(R u96 Z1588 96),Z3158,Z4059⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),Z3601,(R u65 Z849 65)⟩,⟨Z1054,Z2388,Z3881,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1161 71),Z2541,Z3920⟩,⟨(R u71 Z370 71),Z1428,Z2792,Z4001⟩,⟨(R Z702 u94 94),(R u106 Z1753 106),(R u128 (R u96 Z3306 96) 128),Z4111⟩,⟨Z902,(R u106 (R u105 Z2150 105) 106),Z3716,Z902⟩⟩,⟨⟨Z158,Z1220,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3940⟩,⟨(R u106 Z481 106),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2815,Z4024⟩,⟨Z758,(R Z1870 u116 116),Z3359,Z4131⟩,⟨Z932,Z2241,Z3776,Z932⟩⟩,⟨⟨Z285,Z1288,(R u52 Z2659 52),Z3961⟩,⟨(R (R Z545 u73 73) u107 107),Z1566,(R u57 Z2925 57),Z4044⟩,⟨(R u96 Z800 96),(R u101 Z1934 101),Z3477,Z4157⟩,⟨(R Z991 u28 28),Z2345,Z3860,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1365 u28 28) u59 59),(R u101 Z2742 101),Z3982⟩,⟨(R Z623 u5 5),Z1594,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4063⟩,⟨Z873,Z2022,Z3610,Z873⟩,⟨Z1064,(R (R Z2429 u107 107) u109 109),Z3886,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1103,Z2444,Z3902⟩,⟨Z334,(R (R Z1389 u89 89) u123 123),Z2768,Z3989⟩,⟨(R u30 Z655 30),(R u128 (R u96 Z1650 96) 128),(R (R Z3234 u59 59) u64 64),Z4093⟩,⟨Z881,Z2031,Z3641,Z881⟩⟩,⟨⟨Z88,(R u71 Z1174 71),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3928⟩,⟨Z440,Z1435,Z2797,Z4010⟩,⟨(R u7 Z714 7),Z1765,Z3319,Z4120⟩,⟨Z907,(R (R Z2193 u41 41) u59 59),Z3735,Z907⟩⟩,⟨⟨Z181,(R u96 Z1225 96),(R u52 Z2648 52),Z3946⟩,⟨(R u106 Z486 106),(R u30 Z1507 30),Z2839,Z4030⟩,⟨Z773,(R u37 (R Z1888 u5 5) 37),Z3388,(R Z4144 u107 107)⟩,⟨Z950,(R u106 Z2263 106),Z3825,Z950⟩⟩,⟨⟨Z293,(R (R Z1335 u89 89) u94 94),(R u52 Z2664 52),Z3970⟩,⟨(R Z571 u28 28),(R u96 Z1580 96),(R u57 Z3106 57),Z4049⟩,⟨(R u1 Z814 1),Z1957,Z3570,Z4162⟩,⟨(R Z1019 u116 116),(R u106 Z2372 106),Z3866,(R Z1019 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1124 u94 94),(R Z2460 u64 64),Z3906⟩,⟨(R u7 Z343 7),(R (R Z1393 u89 89) u123 123),Z2781,Z3994⟩,⟨Z680,(R u37 (R u1 Z1666 1) 37),(R u128 (R u96 Z3294 96) 128),Z4103⟩,⟨Z891,Z2056,Z3663,Z891⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1195,(R (R Z2593 u116 116) u122 122),Z3932⟩,⟨Z452,Z1440,Z2801,Z4014⟩,⟨(R u71 Z736 71),(R (R Z1817 u97 97) u107 107),Z3324,Z4124⟩,⟨Z911,Z2228,Z3758,Z911⟩⟩,⟨⟨Z185,(R u57 Z1239 57),(R u52 Z2652 52),(R Z3952 u107 107)⟩,⟨Z499,(R u30 Z1517 30),Z2858,Z4034⟩,⟨Z785,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3417,Z4149⟩,⟨Z964,(R u37 Z2290 37),Z3833,Z964⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1339 u89 89) u94 94) u122 122),(R u52 Z2670 52),Z3975⟩,⟨Z593,(R u96 Z1584 96),(R u57 Z3116 57),Z4055⟩,⟨Z833,(R u37 (R u7 Z1973 7) 37),Z3579,Z4166⟩,⟨Z1023,Z2382,Z3875,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1146 7),(R u57 Z2493 57),Z3916⟩,⟨(R u71 Z367 71),(R u96 Z1425 96),Z2788,Z3998⟩,⟨Z696,(R u106 Z1749 106),(R u128 (R u96 Z3303 96) 128),Z4108⟩,⟨Z897,(R u106 (R u105 Z2144 105) 106),Z3689,Z897⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1213 96),Z2606,Z3936⟩,⟨Z478,Z1473,Z2806,Z4018⟩,⟨(R u71 Z746 71),(R Z1867 u116 116),Z3333,Z4128⟩,⟨Z919,Z2232,Z3764,Z919⟩⟩,⟨⟨Z189,(R u57 Z1248 57),(R u52 Z2656 52),Z3957⟩,⟨Z512,(R (R u30 Z1521 30) u32 32),(R u128 Z2887 128),Z4040⟩,⟨(R u96 Z796 96),(R u37 Z1913 37),Z3439,Z4154⟩,⟨Z973,Z2333,Z3854,Z973⟩⟩,⟨⟨(R u71 Z319 71),Z1358,(R u37 Z2714 37),Z3979⟩,⟨Z597,(R u96 Z1589 96),(R u30 Z3168 30),Z4060⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1999 71) 101),Z3602,(R (R Z859 u89 89) u113 113)⟩,⟨Z1056,Z2389,Z3882,Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1163 71),(R u52 Z2545 52),(R Z3923 u107 107)⟩,⟨Z386,Z1429,Z2793,Z4003⟩,⟨(R Z703 u94 94),Z1754,(R u128 (R u96 Z3308 96) 128),Z4112⟩,⟨Z903,(R u106 (R u105 Z2152 105) 106),Z3719,Z903⟩⟩,⟨⟨Z161,Z1221,(R (R Z2643 u113 113) u116 116),Z3941⟩,⟨(R u106 Z482 106),(R (R Z1497 u94 94) u125 125),Z2817,(R Z4026 u107 107)⟩,⟨Z759,(R u37 Z1873 37),Z3382,(R Z4140 u107 107)⟩,⟨Z944,Z2242,Z3794,Z944⟩⟩,⟨⟨Z287,(R u30 Z1293 30),(R u52 Z2660 52),Z3962⟩,⟨Z546,Z1571,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4045⟩,⟨(R u96 Z801 96),(R u101 Z1938 101),Z3491,Z4158⟩,⟨Z999,(R Z2354 u42 42),Z3861,Z999⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1366 u28 28) u59 59),(R (R Z2748 u113 113) u125 125),Z3983⟩,⟨Z628,Z1595,Z3211,Z4064⟩,⟨Z875,Z2025,Z3612,Z875⟩,⟨Z1067,(R (R Z2430 u107 107) u109 109),Z3896,Z1067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1105,Z2450,Z3903⟩,⟨(R u7 Z339 7),(R (R Z1390 u89 89) u123 123),Z2770,(R Z3991 u107 107)⟩,⟨(R u30 Z664 30),(R u128 (R u96 Z1651 96) 128),(R (R Z3236 u59 59) u64 64),Z4095⟩,⟨Z882,Z2034,Z3644,Z882⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1175 71),(R (R Z2590 u113 113) u116 116),Z3929⟩,⟨Z441,(R u96 Z1437 96),Z2798,Z4011⟩,⟨(R u7 Z722 7),Z1773,Z3321,Z4121⟩,⟨Z908,(R (R Z2194 u41 41) u59 59),Z3743,Z908⟩⟩,⟨⟨Z182,(R u96 Z1226 96),(R u52 Z2649 52),Z3948⟩,⟨(R Z487 u73 73),(R u30 Z1508 30),Z2843,Z4031⟩,⟨Z776,(R u101 Z1889 101),Z3390,(R Z4145 u107 107)⟩,⟨Z952,(R u106 Z2264 106),Z3826,Z952⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1336 u89 89) u94 94) u122 122),(R u52 Z2665 52),(R Z3972 u107 107)⟩,⟨(R Z572 u28 28),(R u96 Z1581 96),(R u57 Z3110 57),Z4051⟩,⟨(R u1 Z819 1),Z1958,Z3572,Z4163⟩,⟨(R Z1020 u116 116),(R u106 Z2373 106),Z3868,(R Z1020 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1126 u94 94),(R Z2461 u64 64),Z3907⟩,⟨(R u7 Z344 7),(R u96 Z1421 96),Z2783,Z3995⟩,⟨Z682,(R u37 (R u1 Z1672 1) 37),(R u128 (R u96 Z3297 96) 128),Z4104⟩,⟨Z892,Z2058,Z3665,Z892⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1209,Z2594,Z3933⟩,⟨Z454,Z1444,Z2802,Z4015⟩,⟨(R u71 Z739 71),Z1818,Z3327,Z4125⟩,⟨Z913,Z2229,Z3760,Z913⟩⟩,⟨⟨Z186,(R u57 Z1242 57),(R u52 Z2653 52),Z3954⟩,⟨Z500,(R u30 Z1518 30),Z2859,Z4036⟩,⟨(R u96 Z787 96),Z1905,Z3432,Z4150⟩,⟨Z966,(R Z2299 u41 41),Z3835,Z966⟩⟩,⟨⟨(R u7 Z315 7),Z1341,Z2700,Z3976⟩,⟨Z594,(R u96 Z1585 96),(R u57 Z3117 57),(R Z4057 u107 107)⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1974 7) 37),Z3596,Z4167⟩,⟨(R Z1047 u5 5),Z2383,Z3879,(R Z1047 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1148 7),(R u57 Z2497 57),Z3918⟩,⟨(R u71 Z368 71),(R u96 Z1426 96),Z2790,Z3999⟩,⟨(R Z699 u94 94),Z1750,(R u128 Z3304 128),Z4109⟩,⟨Z899,(R u106 (R u105 Z2145 105) 106),Z3691,Z899⟩⟩,⟨⟨Z141,(R u96 Z1217 96),Z2613,Z3938⟩,⟨(R u106 Z479 106),Z1487,Z2808,Z4020⟩,⟨(R u71 Z748 71),(R Z1868 u116 116),Z3339,Z4129⟩,⟨Z922,Z2233,Z3767,Z922⟩⟩,⟨⟨Z191,(R u57 Z1250 57),(R u52 Z2657 52),Z3958⟩,⟨Z525,Z1553,(R Z2908 u116 116),(R Z4042 u107 107)⟩,⟨Z797,(R u101 Z1932 101),Z3443,Z4155⟩,⟨(R u52 Z977 52),Z2343,Z3858,(R u52 Z977 52)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1363 u28 28) u59 59),(R u101 Z2729 101),Z3980⟩,⟨Z598,Z1590,(R u30 Z3178 30),Z4061⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z3608,Z864⟩,⟨Z1058,Z2392,Z3883,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1167 71),(R u52 Z2554 52),(R Z3924 u107 107)⟩,⟨(R u1 Z389 1),(R u96 Z1431 96),Z2794,Z4005⟩,⟨(R Z704 u94 94),(R u106 Z1755 106),(R u128 (R u96 Z3309 96) 128),Z4113⟩,⟨Z904,(R u106 Z2156 106),Z3721,Z904⟩⟩,⟨⟨Z164,(R u96 Z1222 96),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3942⟩,⟨Z483,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2829,Z4027⟩,⟨Z765,(R u37 Z1879 37),Z3384,(R Z4141 u107 107)⟩,⟨Z945,Z2243,Z3820,Z945⟩⟩,⟨⟨Z288,(R u30 Z1305 30),(R u52 Z2661 52),Z3963⟩,⟨Z557,Z1572,Z3052,Z4046⟩,⟨(R u96 Z803 96),(R u101 Z1939 101),Z3515,Z4159⟩,⟨Z1001,(R u106 Z2366 106),Z3862,Z1001⟩⟩,⟨⟨(R u71 Z331 71),(R Z1367 u59 59),Z2753,Z3985⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u128 (R u96 Z1639 96) 128),Z3226,Z4082⟩,⟨Z877,Z2026,Z3613,Z877⟩,⟨(R Z1072 u69 69),(R (R Z2434 u107 107) u109 109),Z3898,(R Z1072 u69 69)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
