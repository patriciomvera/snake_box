import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s1862554 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 15033860148) (lf 15235063971) (lf 15235063971)) (lf 69823216705567) (lf 69825364418591)) (node (node (lf 95117487743109) (lf 3375425) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104447402121) (lf 15034024008) (lf 128104447402121) (lf 128104447402121)) (lf 8412670172896167502018) (lf 131407143297191)) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 11879702701) (lf 1712209) (lf 1941709)) (node (node (lf 33537051025429) (lf 116558433779736) (lf 33537051025429) (lf 33537051025429)) (lf 4362526761) (lf 66526426882133) (lf 8121147479))) (node (node (node (lf 4630683653) (lf 3227913) (lf 4630683653) (lf 4630683653)) (node (lf 55528357404677) (lf 126456051843126) (lf 55528357404677) (lf 55528357404677)) (lf 140200551833759) (lf 123710025179297)) (node (node (lf 1695903) (lf 3440973) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 16644694136) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614661) (lf 66527500509225)) (node (node (lf 47832447000599) (lf 3441023) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 5839151123) (lf 17114718383)) (node (node (lf 8117414157133615939732) (lf 116558702215196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11511056562061215858712) (lf 123709622509721) (lf 16712007896))) (node (node (node (lf 319495) (lf 3490077) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 13087801408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115624304800) (lf 6913024035)) (node (node (lf 7674638256168252833928) (lf 3539287) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 90673421238059478307602444) (lf 16644833400) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1679555) (lf 128108474212521)) (node (node (lf 13745439023113) (lf 12886007872) (lf 13745439023113) (lf 13745439023113)) (lf 6863008549520194945170) (lf 102762974726248130400518164) (lf 130857723101360)) (node (node (lf 14966841503) (lf 13892911144) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 9150562459341049888920) (lf 16846266557))) (node (node (node (lf 92918464454789) (lf 3375413) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059360931) (lf 14362001475) (lf 100617059360931) (lf 100617059360931)) (lf 55530236715013) (lf 130307766132901)) (node (node (lf 29139004497941) (lf 3408231) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 15906513101) (lf 16040943787)) (node (node (lf 972861642219094152) (lf 16643981319) (lf 972861642219094152) (lf 972861642219094152)) (lf 3691307031) (lf 103367511432038939215151126) (lf 111830139851395718072385586)) (node (node (lf 123705863938201) (lf 117659287601196) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138589) (lf 1567303803656044572) (lf 115457138711704186634747966)))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 139650057355316) (lf 15235113123) (lf 15235113123)) (lf 106115691405471) (lf 123710025195679)) (node (node (lf 918828892453707908) (lf 3178821) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 792726454291169416) (lf 139651399532616) (lf 792726454291169416) (lf 792726454291169416)) (lf 8412670172895966150788) (lf 1071984270166769830)) (node (node (lf 99516339626117) (lf 3408249) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 14027432137) (lf 15906676909)) (node (node (lf 51129237020685) (lf 126454038577176) (lf 51129237020685) (lf 51129237020685)) (lf 8120623145) (lf 66526426882073) (lf 8523800631))) (node (node (node (lf 10000343173) (lf 3211535) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130211) (lf 13087752250) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751483038) (lf 123709890896033)) (node (node (lf 3288473609) (lf 3342673) (lf 3288473609) (lf 3288473609)) (node (lf 1053944578930204834) (lf 15034122324) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128106595147913) (lf 128108608659625)) (node (node (lf 118207768879251) (lf 10200743943) (lf 118207768879251) (lf 118207768879251)) (lf 3959873587) (lf 14698602707) (lf 9372022478413690945710)) (node (node (lf 2214846491) (lf 126454307012636) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665754) (lf 123709622493385) (lf 8523833403))) (node (node (node (lf 1368199) (lf 3457315) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 116561118134336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 581699) (lf 15772475619)) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511117) (lf 139653278580836) (lf 103915728511117) (lf 103915728511117)) (lf 1925327) (lf 136904835670185)) (node (node (lf 88520954929301) (lf 1105999) (lf 88520954929301) (lf 88520954929301)) (lf 3557072917) (lf 121510330785941) (lf 1007733)) (node (node (lf 35736342749213) (lf 125355600674856) (lf 35736342749213) (lf 35736342749213)) (lf 33539064438813) (lf 104576584825608357357961242) (lf 16779149500))) (node (node (node (lf 92919001391241) (lf 3408183) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 15301640259) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926090784102505085681668) (lf 1044961022799544484)) (node (node (lf 29139004465157) (lf 3539303) (lf 29139004465157) (lf 29139004465157)) (lf 16040452267) (lf 15906611405) (lf 1941613)) (node (node (lf 32437673631771) (lf 85772107743256) (lf 32437673631771) (lf 32437673631771)) (lf 100617327796375) (lf 119311441748119) (lf 1859795)) (node (node (lf 106113677861009) (lf 136350985551916) (lf 106113677861009) (lf 106113677861009)) (lf 103915996946589) (lf 14832853149) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1335431) (lf 3457285) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 13087719478) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117039) (lf 140202699612375)) (node (node (lf 9961593105864873607174) (lf 3457353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1044931881915941000) (lf 14362992726) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 7896134315035445444742) (lf 57731273498697)) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460909) (lf 123709085524113) (lf 69826438291503)) (node (node (lf 85837127663780156267462668) (lf 94568469331996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 8120705077) (lf 66526426767385) (lf 2039929))) (node (node (node (lf 11074117765) (lf 3326223) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 116560715481146) (lf 95119098552453) (lf 95119098552453)) (lf 8657575997) (lf 1013431976714698912)) (node (node (lf 10805715085) (lf 3473749) (lf 10805715085) (lf 10805715085)) (node (lf 59926403964965) (lf 139652204838996) (lf 59926403964965) (lf 59926403964965)) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 100615985488019) (lf 11275395112) (lf 100615985488019) (lf 100615985488019)) (lf 12550840499) (lf 1744981) (lf 16040927441)) (node (node (lf 10805829783) (lf 98967321215016) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 119311307448473) (lf 2056427))) (node (node (node (lf 40133315338245) (lf 3309863) (lf 40133315338245) (lf 40133315338245)) (node (lf 56628003266595) (lf 126456722931776) (lf 56628003266595) (lf 56628003266595)) (lf 1630403) (lf 1876069)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 1053962173398220994) (lf 7315742763)) (node (node (lf 119307817394327) (lf 14362001415) (lf 119307817394327) (lf 119307817394327)) (lf 99517816152213) (lf 121510330671253) (lf 974947)) (node (node (lf 10625612834976808763408) (lf 98967589650476) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 106115557187765) (lf 16846151899) (lf 2089087))) (node (node (node (lf 6198790635083801870468) (lf 3277113) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782921) (lf 16643981379) (lf 2751782921) (lf 2751782921)) (lf 112713432342661) (lf 108203214782563847118798918)) (node (node (lf 86321931657363) (lf 3244399) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 663631) (lf 15906726117)) (node (node (lf 120409073901723) (lf 100065759117336) (lf 120409073901723) (lf 120409073901723)) (lf 104465887019158) (lf 122609976533143) (lf 8121131109)) (node (node (lf 7084274890716363292816) (lf 105565196386356) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084401006900703232156) (lf 15101305037) (lf 140204511707358)))) (node (node (node (node (lf 873787397950718084) (lf 3522821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 116560447045686) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866551) (lf 9371950412022486253726)) (node (node (lf 1695889) (lf 3244363) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 15302516836) (lf 58827831877675) (lf 58827831877675)) (lf 99135754527527676485877828) (lf 57731273269289)) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879653521) (lf 5839167571) (lf 17114718443)) (node (node (lf 103914654638229) (lf 105563585773596) (lf 103914654638229) (lf 103914654638229)) (lf 4362412057) (lf 136903762043093) (lf 16712007896))) (node (node (node (lf 13221798021) (lf 3227927) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130181) (lf 126456320278586) (lf 125905424130181) (lf 125905424130181)) (lf 106115691421873) (lf 6913040483)) (node (node (lf 14026940553) (lf 3408215) (lf 14026940553) (lf 14026940553)) (node (lf 59926403915789) (lf 136353804124246) (lf 59926403915789) (lf 59926403915789)) (lf 745551) (lf 15638241481)) (node (node (lf 7895918115861830975622) (lf 12214255623) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388643) (lf 102762089264516544363790356) (lf 15638077617)) (node (node (lf 12819095707) (lf 11274838056) (lf 12819095707) (lf 12819095707)) (lf 9224218816401005428890) (lf 136904298930329) (lf 17114816731))) (node (node (node (lf 40134926016521) (lf 3522857) (lf 40134926016521) (lf 40134926016521)) (node (lf 127004935774371) (lf 13423370312) (lf 127004935774371) (lf 127004935774371)) (lf 46734412161093) (lf 107598678058756990325784612)) (node (node (lf 15944596496403) (lf 3457381) (lf 15944596496403) (lf 15944596496403)) (lf 7449468971) (lf 7315497029) (lf 16040960235)) (node (node (lf 119307280490633) (lf 15301640199) (lf 119307280490633) (lf 119307280490633)) (lf 99517749035156) (lf 990909030104334484) (lf 1007699)) (node (node (lf 123705863954585) (lf 13087637548) (lf 123705863954585) (lf 123705863954585)) (lf 12685107381) (lf 9224371956933029675162) (lf 70927023726655))) (node (node (node (lf 24740957921293) (lf 3440955) (lf 24740957921293) (lf 24740957921293)) (node (lf 92919941079177) (lf 13422420040) (lf 92919941079177) (lf 92919941079177)) (lf 125908377247941) (lf 131407277777063)) (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605713) (lf 1712335) (lf 15906726061)) (node (node (lf 981886983952629915) (lf 13087473688) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362526773) (lf 999917878962077846) (lf 7852564533)) (node (node (lf 87650737709102135901454371) (lf 12080242740) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956087) (lf 14832738461) (lf 70927023808577))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 96114251527134608588390430) (lf 12913148743045081579550)) (node (node (lf 774704907479523460) (lf 3408193) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318121808009) (lf 125357748158536) (lf 97318121808009) (lf 97318121808009)) (lf 7822338331541218279556) (lf 1071984270166999238)) (node (node (lf 99516071190661) (lf 3506547) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 44535388905489) (lf 1941677)) (node (node (lf 51129237069845) (lf 117657945423896) (lf 51129237069845) (lf 51129237069845)) (lf 4362526745) (lf 48934106603545) (lf 8121147447))) (node (node (node (lf 4630814725) (lf 3293449) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 136351656640566) (lf 55528894275589) (lf 55528894275589)) (lf 7084410014100092207262) (lf 123710025113761)) (node (node (lf 1695919) (lf 3178833) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 17046683727) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595147973) (lf 15638257893)) (node (node (lf 84022336846697872777953286) (lf 3473791) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 14430150867) (lf 140203773485287)) (node (node (lf 8117414157133615939724) (lf 117658213859356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11511308763640348606488) (lf 136903762043081) (lf 2056315))) (node (node (node (lf 581639) (lf 3522845) (lf 581639) (lf 581639)) (node (lf 8412526040113757855906) (lf 109964048269376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 106115624206496) (lf 15504023779)) (node (node (lf 1204243) (lf 3227993) (lf 1204243) (lf 1204243)) (node (lf 103915728511147) (lf 17047486590) (lf 103915728511147) (lf 103915728511147)) (lf 1794253) (lf 16712016073)) (node (node (lf 1677910037) (lf 1597575) (lf 1677910037) (lf 1677910037)) (lf 1482805) (lf 121510599237843) (lf 130857454665904)) (node (node (lf 8191210140627843104918) (lf 116559507521576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026781) (lf 9150593986187708924056) (lf 16846135485))) (node (node (node (lf 92919001325701) (lf 3473717) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875298467) (lf 14362894422) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 128108474179749)) (node (node (lf 46731190542357) (lf 3424615) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 14832738501) (lf 15772442795)) (node (node (lf 972865490711134344) (lf 16644104312) (lf 972865490711134344) (lf 972865490711134344)) (lf 93696104730988573316399126) (lf 103367511405016791359471638) (lf 2056419)) (node (node (lf 106113677893777) (lf 15033794604) (lf 106113677893777) (lf 106113677893777)) (lf 12953559221) (lf 123709890978005) (lf 115457138711704186634616894)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 102266795671606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691372719) (lf 140202833862871)) (node (node (lf 647185) (lf 3375433) (lf 647185) (lf 647185)) (node (lf 1044931881915957412) (lf 14227767375) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 117108525670533) (lf 3424633) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 15101206733) (lf 15906480301)) (node (node (lf 85835946946058649289785356) (lf 136349643374616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 8120623129) (lf 66526426865737) (lf 7986798679))) (node (node (node (lf 11074084997) (lf 3244303) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 109963645616186) (lf 99517413499043) (lf 99517413499043)) (lf 9371806279240076607646) (lf 123709622460577)) (node (node (lf 5435957257) (lf 3375445) (lf 5435957257) (lf 5435957257)) (node (lf 1053944579064422562) (lf 125358553464916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560262142083443769540) (lf 16712016103)) (node (node (lf 100615985504407) (lf 10201653272) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 14430134419) (lf 16040960233)) (node (node (lf 4228112411) (lf 136349911810076) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550600218) (lf 136904298930389) (lf 8255266875))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (lf 680003) (lf 15504007331)) (node (node (lf 10403094675) (lf 3277149) (lf 10403094675) (lf 10403094675)) (node (lf 103915460010125) (lf 136354877866086) (lf 103915460010125) (lf 103915460010125)) (lf 1794243) (lf 9150634525732254580904)) (node (node (lf 84122774184073) (lf 1695879) (lf 84122774184073) (lf 84122774184073)) (lf 93091568025196665124454420) (lf 121510599237829) (lf 958563)) (node (node (lf 18143888220177) (lf 126455112319016) (lf 18143888220177) (lf 18143888220177)) (lf 35738221977629) (lf 14967087323) (lf 16779018428))) (node (node (node (lf 110511187435657) (lf 3424567) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 15302418532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97926681079912863791333380) (lf 1062975421309026468)) (node (node (lf 46731190509573) (lf 3441003) (lf 46731190509573) (lf 46731190509573)) (lf 12819226791) (lf 14832738445) (lf 59930565189677)) (node (node (lf 32437539397651) (lf 92369177608216) (lf 32437539397651) (lf 32437539397651)) (lf 105015642742935) (lf 122610110881991) (lf 1859763)) (node (node (lf 123705863905425) (lf 139649520484396) (lf 123705863905425) (lf 123705863905425)) (lf 12685058221) (lf 123709890928845) (lf 140204578824415)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 109963377180726) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117023) (lf 140202699579551)) (node (node (lf 1187975) (lf 3490121) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 1835087) (lf 1400875) (lf 1400875)) (lf 8486430125394151096454) (lf 57731273498665)) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686289) (lf 14027399313) (lf 13503516619794991923246)) (node (node (lf 85837127663781805736230924) (lf 98966515908636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 3557105689) (lf 12691900403601495359512) (lf 8658034793))) (node (node (node (lf 13221601413) (lf 3440913) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 117660227125306) (lf 125905692598437) (lf 125905692598437)) (lf 8657575985) (lf 1013431976446263456)) (node (node (lf 11879456909) (lf 3490133) (lf 11879456909) (lf 11879456909)) (node (lf 59926403964941) (lf 15034138710) (lf 59926403964941) (lf 59926403964941)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 118209782145171) (lf 11543830572) (lf 118209782145171) (lf 118209782145171)) (lf 12148170915) (lf 48933972369477) (lf 16040927409)) (node (node (lf 12819112095) (lf 100066832859176) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 136903762026649) (lf 2056411))) (node (node (node (lf 22541666164741) (lf 3326247) (lf 22541666164741) (lf 22541666164741)) (node (lf 88858040197222780681601030) (lf 136352327729216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1728707) (lf 107598678076773038304280644)) (node (node (lf 14161207443) (lf 3375461) (lf 14161207443) (lf 14161207443)) (lf 8707655931444491223180) (lf 1679437) (lf 7449960547)) (node (node (lf 119307280507017) (lf 14362402902) (lf 119307280507017) (lf 119307280507017)) (lf 103915996881045) (lf 990910679573217476) (lf 974931)) (node (node (lf 106113677910173) (lf 100067101294636) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 14967070875) (lf 70927023825007))) (node (node (node (lf 7379382255801213173892) (lf 3309881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288670217) (lf 16644595832) (lf 3288670217) (lf 3288670217)) (lf 125908377215173) (lf 108203214782563847118798886)) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 647239) (lf 1941739)) (node (node (lf 120409073868947) (lf 102264782405656) (lf 120409073868947) (lf 120409073868947)) (lf 100617260679318) (lf 999917878962176198) (lf 8121131093)) (node (node (lf 8264866511433774596240) (lf 12080144436) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 15101304989) (lf 140204511707326)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 117659958689846) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866543) (lf 123710025212121)) (node (node (lf 1302663) (lf 3260747) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 15435874383) (lf 96218878664867) (lf 96218878664867)) (lf 99135754527523827993837576) (lf 66527500738633)) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 6107603027) (lf 16040943791)) (node (node (lf 103914386137229) (lf 13087506460) (lf 103914386137229) (lf 103914386137229)) (lf 8120705065) (lf 119311441764505) (lf 2040040))) (node (node (node (lf 7231862348606289805445) (lf 3277079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 136351925076026) (lf 99517413499013) (lf 99517413499013)) (lf 106115691421857) (lf 7181475939)) (node (node (lf 11879587985) (lf 3424599) (lf 11879587985) (lf 11879587985)) (node (lf 90671650296583557193433100) (lf 139652339056726) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 876623) (lf 15638241449)) (node (node (lf 7896026205551489900678) (lf 12214919222) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282388627) (lf 102762974726248130400632852) (lf 130857723298000)) (node (node (lf 14966579355) (lf 13087604776) (lf 14966579355) (lf 14966579355)) (lf 9224227823600260169882) (lf 136903761928345) (lf 17114816699))) (node (node (node (lf 40134926082057) (lf 3440941) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 1597519) (lf 100617059377319) (lf 100617059377319)) (lf 55530505183301) (lf 107598678076771388835266596)) (node (node (lf 29139004465171) (lf 3506533) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 100344827939109294114897932) (lf 15906726115)) (node (node (lf 720660063086346376) (lf 15301927012) (lf 720660063086346376) (lf 720660063086346376)) (lf 846776247694688404) (lf 990910679573102740) (lf 811091)) (node (node (lf 123708011454623) (lf 109962706092076) (lf 123708011454623) (lf 123708011454623)) (lf 12685107373) (lf 1810525) (lf 69827243663455))) (node (node (node (lf 42333143965709) (lf 3522875) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104447402149) (lf 13893173320) (lf 128104447402149) (lf 128104447402149)) (lf 117111747289221) (lf 128108608413863)) (node (node (lf 117110136283283) (lf 3359091) (lf 117110136283283) (lf 117110136283283)) (lf 35737416572945) (lf 1695943) (lf 1941733)) (node (node (lf 981886983818403986) (lf 109961363914776) (lf 981886983818403986) (lf 981886983818403986)) (lf 3691421737) (lf 999917328870719638) (lf 7852433461)) (node (node (lf 11208532131) (lf 13893009460) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 8265136760400524181660) (lf 3162371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 126455917625396) (lf 15235080355) (lf 15235080355)) (lf 106115691405495) (lf 123710025195735)) (node (node (lf 918828891648401540) (lf 3522881) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128104984289445) (lf 126457259802696) (lf 128104984289445) (lf 128104984289445)) (lf 8412634141899923931268) (lf 1071984270166999206)) (node (node (lf 117108257235077) (lf 3252619) (lf 117108257235077) (lf 117108257235077)) (lf 11879702697) (lf 1513254010252525584) (lf 15906480301)) (node (node (lf 51129237069837) (lf 15033630744) (lf 51129237069837) (lf 51129237069837)) (lf 8120705079) (lf 66526426882121) (lf 8523800679))) (node (node (node (lf 78582687194285503361908741) (lf 3326217) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 95119098552483) (lf 139650191573046) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751548590) (lf 123709890961617)) (node (node (lf 927837191354318982) (lf 3211601) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 17047347326) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614601) (lf 136904835916005)) (node (node (lf 87421443301523) (lf 3506559) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 14698586323) (lf 140203773485231)) (node (node (lf 8117414157133615890572) (lf 15033663516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 34638576050203) (lf 119311441666201) (lf 8523833451))) (node (node (node (lf 1122439) (lf 3244321) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 12885549120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115489988768) (lf 15772459235)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 103915460059301) (lf 126459138850916) (lf 103915460059301) (lf 103915460059301)) (lf 1925325) (lf 16712016041)) (node (node (lf 1677910025) (lf 13422362631) (lf 1677910025) (lf 1677910025)) (lf 3557187621) (lf 119311307530389) (lf 129757943038128)) (node (node (lf 1318945) (lf 117659019165736) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 1794139) (lf 15906611389))) (node (node (node (lf 110511187370117) (lf 3506485) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875364007) (lf 1835075) (lf 127005875364007) (lf 127005875364007)) (lf 55530505150469) (lf 1062977070778040516)) (node (node (lf 46730922074117) (lf 3457383) (lf 46730922074117) (lf 46730922074117)) (lf 11745452199) (lf 15906480325) (lf 16846250155)) (node (node (lf 972865490711117960) (lf 17046683655) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015642841255) (lf 103367511432038939215052822) (lf 2056403)) (node (node (lf 123705863938193) (lf 125355869110316) (lf 123705863938193) (lf 123705863938193)) (lf 12953559213) (lf 15101305051) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1597573) (lf 3391749) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 123710025162911)) (node (node (lf 647199) (lf 3408201) (lf 647199) (lf 647199)) (node (lf 1044928033423917192) (lf 14228774996) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 56630687899719) (lf 1908841)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 11879686313) (lf 123709085556881) (lf 1957999)) (node (node (lf 85837127663781805736280084) (lf 139648178307096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362510377) (lf 48933972287513) (lf 7986798647))) (node (node (node (lf 13221568645) (lf 3260687) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 12482895930) (lf 125906229436579) (lf 125906229436579)) (lf 1581121) (lf 1013431976714764496)) (node (node (lf 5436219409) (lf 3391829) (lf 5436219409) (lf 5436219409)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (lf 7969930299079227113608) (lf 15638257865)) (node (node (lf 118208171548823) (lf 10470088732) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 14698569875) (lf 16040960209)) (node (node (lf 6375596055) (lf 139648446742556) (lf 6375596055) (lf 6375596055)) (lf 94905178115550791936065562) (lf 123709622493337) (lf 8255135803))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 15033958464) (lf 56627600613411) (lf 56627600613411)) (lf 811075) (lf 15772442787)) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 130304812884133) (lf 139653412798566) (lf 130304812884133) (lf 130304812884133)) (lf 1925315) (lf 1925227)) (node (node (lf 119307280507029) (lf 14227767303) (lf 119307280507029) (lf 119307280507029)) (lf 103915996995749) (lf 121510599237781) (lf 958547)) (node (node (lf 35736342732825) (lf 136350717116456) (lf 35736342732825) (lf 35736342732825)) (lf 35738221912093) (lf 14832853147) (lf 137454792966332))) (node (node (node (lf 110512261177481) (lf 3178809) (lf 110512261177481) (lf 110512261177481)) (node (lf 1384489) (lf 15435874371) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 15906480269) (lf 59930162339885)) (node (node (lf 50031738724379) (lf 94568200896536) (lf 50031738724379) (lf 50031738724379)) (lf 855784546461073558) (lf 122610110881943) (lf 1728691)) (node (node (lf 123708011454617) (lf 100067638165556) (lf 123708011454617) (lf 123708011454617)) (lf 12685058205) (lf 15101305045) (lf 140204578693311)))) (node (node (node (node (lf 1597587) (lf 3490053) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 12214460470) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 8265145767599913156766)) (node (node (lf 1302673) (lf 3162443) (lf 1302673) (lf 1302673)) (node (lf 32438747504683) (lf 1835215) (lf 32438747504683) (lf 32438747504683)) (lf 8486466157489704943750) (lf 66527500755017)) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751733905) (lf 15101206673) (lf 13503584176538449985582)) (node (node (lf 103914654638235) (lf 100066027552796) (lf 103914654638235) (lf 103914654638235)) (lf 8120606761) (lf 123709622509781) (lf 8658034777))) (node (node (node (lf 11074183301) (lf 3522835) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 15033909306) (lf 99517145063557) (lf 99517145063557)) (lf 8657575969) (lf 1013430876934635680)) (node (node (lf 10805715081) (lf 3539285) (lf 10805715081) (lf 10805715081)) (node (lf 59926672416805) (lf 125358687682646) (lf 59926672416805) (lf 59926672416805)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 118209782210711) (lf 12080021511) (lf 118209782210711) (lf 118209782210711)) (lf 12148170899) (lf 46734814781461) (lf 15906709681)) (node (node (lf 14966595743) (lf 102265856147496) (lf 14966595743) (lf 14966595743)) (lf 9224227824150620029098) (lf 136904298930377) (lf 2056379))) (node (node (node (lf 40133852209157) (lf 3375401) (lf 40133852209157) (lf 40133852209157)) (node (lf 96218610196643) (lf 139650862661696) (lf 96218610196643) (lf 96218610196643)) (lf 1859779) (lf 107598678076773038304280612)) (node (node (lf 7748434236364146507923) (lf 3391845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488486540) (lf 6241787981) (lf 7449960491)) (node (node (lf 88520954912905) (lf 1835015) (lf 88520954912905) (lf 88520954912905)) (lf 103366241173668) (lf 990910679573217428) (lf 974899)) (node (node (lf 123705863954589) (lf 102266124582956) (lf 123705863954589) (lf 123705863954589)) (lf 12953559227) (lf 14698569883) (lf 70927023824991))) (node (node (node (lf 7379454313395251101828) (lf 3359035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347790445215167578120) (lf 17046683715) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 117111478853765) (lf 108203214755541699262988326)) (node (node (lf 117108257235091) (lf 3309935) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605737) (lf 778319) (lf 15906726061)) (node (node (lf 837756402579759250) (lf 105563317338136) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 999917878962176150) (lf 8121131061)) (node (node (lf 1335331) (lf 13087703092) (lf 1335331) (lf 1335331)) (lf 35738356244535) (lf 14832804045) (lf 140204511576254)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 55528088969221) (lf 15033876534) (lf 55528088969221) (lf 55528088969221)) (lf 140200551866527) (lf 123710025212113)) (node (node (lf 1433735) (lf 3293515) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 15436734566) (lf 129205167038635) (lf 129205167038635)) (lf 99135754527527676485877768) (lf 66527500738601)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 7084346957107568115856) (lf 5704933395) (lf 17114718439)) (node (node (lf 121508719730837) (lf 109961632350236) (lf 121508719730837) (lf 121508719730837)) (lf 8120705049) (lf 123709622509769) (lf 2040024))) (node (node (node (lf 73735) (lf 3408153) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 139650460008506) (lf 125906229502117) (lf 125906229502117)) (lf 106115557105825) (lf 6778806307)) (node (node (lf 14027071633) (lf 3473751) (lf 14027071633) (lf 14027071633)) (node (lf 90673421238059478307651620) (lf 15302656100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175328519692063703106) (lf 136904835899593)) (node (node (lf 7896026205551422750854) (lf 12483354682) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550824099) (lf 102762974708232082422267924) (lf 130857723297968)) (node (node (lf 12819095703) (lf 109962437656616) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 9150593986187843240136) (lf 16846250171))) (node (node (node (lf 79790579942186610048679940) (lf 3457325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 1695939) (lf 127005338443943) (lf 127005338443943)) (lf 55531042054213) (lf 107598678076773038304034852)) (node (node (lf 46731190509587) (lf 3539301) (lf 46731190509587) (lf 46731190509587)) (lf 11879702699) (lf 14027432133) (lf 15906726059)) (node (node (lf 7969714099905612644488) (lf 15435874311) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241058964) (lf 1761367) (lf 811059)) (node (node (lf 88521223381137) (lf 13892943916) (lf 88521223381137) (lf 88521223381137)) (lf 12685107357) (lf 51133398294557) (lf 69826438225983))) (node (node (node (lf 24740957888517) (lf 3244351) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318121824393) (lf 116561655005256) (lf 97318121824393) (lf 97318121824393)) (lf 125907840311429) (lf 131407143526567)) (node (node (lf 86321931657349) (lf 3391859) (lf 86321931657349) (lf 86321931657349)) (lf 97318524526761) (lf 1827023) (lf 15906676941)) (node (node (lf 981886983952621714) (lf 10201194520) (lf 981886983952621714) (lf 981886983952621714)) (lf 3691421721) (lf 1777753) (lf 8523817079)) (node (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 1826911) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3293443) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 136351522422836) (lf 12013887651) (lf 12013887651)) (lf 106115691405487) (lf 140202833862875)) (node (node (lf 918828892453732493) (lf 3547567) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128104447385737) (lf 136352864600136) (lf 128104447385737) (lf 128104447385737)) (lf 8412670170696942895236) (lf 1044962122311188646)) (node (node (lf 117110136316053) (lf 3375481) (lf 117110136316053) (lf 117110136316053)) (lf 12953460911) (lf 123709085556937) (lf 15906676941)) (node (node (lf 51129505521685) (lf 125354526933016) (lf 51129505521685) (lf 51129505521685)) (lf 3691323417) (lf 48934106505241) (lf 8523800663))) (node (node (node (lf 9463472261) (lf 3162383) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063587) (lf 105565599039546) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588751548574) (lf 123709890961569)) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 117661971955796) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107668906183) (lf 128108608659657)) (node (node (lf 100615582834835) (lf 3539327) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 14295916691) (lf 140203773452463)) (node (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665770) (lf 136903762043033) (lf 8523833435))) (node (node (node (lf 1237127) (lf 3359011) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 13893107776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 565315) (lf 15369789603)) (node (node (lf 82814444134824463330082835) (lf 3391835) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915728511141) (lf 136354743648356) (lf 103915728511141) (lf 103915728511141)) (lf 1794255) (lf 15638012073)) (node (node (lf 84628054144109948558278664) (lf 13422878792) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3557187605) (lf 121510330785989) (lf 974965)) (node (node (lf 18144022470681) (lf 15033761832) (lf 18144022470681) (lf 18144022470681)) (lf 33539064504349) (lf 6376104027) (lf 16779149532))) (node (node (node (lf 110512261111941) (lf 3522869) (lf 110512261111941) (lf 110512261111941)) (node (lf 6715398561535624495238) (lf 1835203) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042021381) (lf 1062977070778040484)) (node (node (lf 46732801155093) (lf 3506535) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 13758931085) (lf 9224444023324234498218)) (node (node (lf 1269787) (lf 17046757502) (lf 1269787) (lf 1269787)) (lf 105015642841239) (lf 122610110882003) (lf 2056371)) (node (node (lf 123708011454621) (lf 126455380754476) (lf 123708011454621) (lf 123708011454621)) (lf 12953559197) (lf 14832853205) (lf 115457138711701987074490430)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 12214362166) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117047) (lf 140202833862815)) (node (node (lf 647215) (lf 3424585) (lf 647215) (lf 647215)) (node (lf 1044931881915957384) (lf 14362001487) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 127008023060679) (lf 66527500755045)) (node (node (lf 117110136283269) (lf 3473785) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 15101206729) (lf 69826438324327)) (node (node (lf 85837127663781805736280076) (lf 92369446043676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4362510361) (lf 66526426865689) (lf 7986667575))) (node (node (node (lf 10000375941) (lf 3293455) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 13893058618) (lf 99517413531813) (lf 99517413531813)) (lf 8657575999) (lf 1013431976714764448)) (node (node (lf 82209907429036952849055752) (lf 3424597) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 59926672416811) (lf 136353669906516) (lf 59926672416811) (lf 59926672416811)) (lf 8560226109437932765320) (lf 15638257833)) (node (node (lf 118209782161559) (lf 11274616839) (lf 118209782161559) (lf 118209782161559)) (lf 12282405043) (lf 8043744303020015894674) (lf 16040960177)) (node (node (lf 10805829787) (lf 94569274638376) (lf 10805829787) (lf 10805829787)) (lf 94905178124557991190806554) (lf 136903762026697) (lf 2089211))) (node (node (node (lf 22541129293829) (lf 3260711) (lf 22541129293829) (lf 22541129293829)) (node (lf 56628003282983) (lf 125357211287616) (lf 56628003282983) (lf 56628003282983)) (lf 1614019) (lf 8634112179769926238370)) (node (node (lf 14161191059) (lf 3342687) (lf 14161191059) (lf 14161191059)) (node (lf 6936768500368374268044) (lf 139654620758136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1925339) (lf 7449976939)) (node (node (lf 88520954929289) (lf 14228185172) (lf 88520954929289) (lf 88520954929289)) (lf 103915996995733) (lf 119311307415701) (lf 1007735)) (node (node (lf 35736342732817) (lf 139649252048936) (lf 35736342732817) (lf 35736342732817)) (lf 33538661785629) (lf 14967070931) (lf 15839494332))) (node (node (node (lf 110512261243017) (lf 3211577) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 15436636262) (lf 22542605918217) (lf 22542605918217)) (lf 125907840344261) (lf 1892455)) (node (node (lf 46732801122309) (lf 3162479) (lf 46732801122309) (lf 46732801122309)) (lf 16040583343) (lf 8707854109071898083468) (lf 1639370194860736556)) (node (node (lf 120409073885339) (lf 98966247473176) (lf 120409073885339) (lf 120409073885339)) (lf 104465887019174) (lf 118211661586583) (lf 137454121795762)) (node (node (lf 123708011454609) (lf 102266661453876) (lf 123708011454609) (lf 123708011454609)) (lf 12684992669) (lf 123709890928797) (lf 140203773386943)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 24741763391493) (lf 13893025846) (lf 24741763391493) (lf 24741763391493)) (lf 105015911309471) (lf 9371954918371161129118)) (node (node (lf 1433745) (lf 3195211) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 15301640271) (lf 32438613270563) (lf 32438613270563)) (lf 1646665) (lf 66527500754985)) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460905) (lf 1728595) (lf 16040943847)) (node (node (lf 121506572230805) (lf 102265050841116) (lf 121506572230805) (lf 121506572230805)) (lf 8120606745) (lf 119311441764553) (lf 113643749955258445950943320))) (node (node (node (lf 13221666949) (lf 3211543) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 125356808634426) (lf 125906229469349) (lf 125906229469349)) (lf 96718788228421268288176160) (lf 1859683)) (node (node (lf 11879456905) (lf 3359063) (lf 11879456905) (lf 11879456905)) (node (lf 59927477723173) (lf 126458199326806) (lf 59927477723173) (lf 59927477723173)) (lf 647245) (lf 16712016101)) (node (node (lf 6715326495144419672198) (lf 12080701492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550856883) (lf 102762974726248130400632900) (lf 15906513073)) (node (node (lf 10671579287) (lf 105564391079976) (lf 10671579287) (lf 10671579287)) (lf 9224227824150620029082) (lf 123709622395033) (lf 17114816747))) (node (node (node (lf 40134925950981) (lf 3457321) (lf 40134925950981) (lf 40134925950981)) (node (lf 100616656707747) (lf 13422362691) (lf 100616656707747) (lf 100616656707747)) (lf 1613893) (lf 107598382910851810972958756)) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 8707709976289488437388) (lf 6241755205) (lf 109412288176133265261609002)) (node (node (lf 119307817394325) (lf 1835143) (lf 119307817394325) (lf 119307817394325)) (lf 103366241173652) (lf 972894631594852500) (lf 1007715)) (node (node (lf 106113677910169) (lf 105564659515436) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 16846119067) (lf 70927023726687))) (node (node (node (lf 7379454317793767399558) (lf 3391803) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 17047249022) (lf 97318121824421) (lf 97318121824421)) (lf 125907571875973) (lf 108203214782563847118569510)) (node (node (lf 99516339626131) (lf 3342703) (lf 99516339626131) (lf 99516339626131)) (lf 26941055115281) (lf 909391) (lf 15906726117)) (node (node (lf 981871590655615122) (lf 10201096216) (lf 981871590655615122) (lf 981871590655615122)) (lf 855784546461073558) (lf 972895731106496662) (lf 7852564565)) (node (node (lf 2886000675) (lf 109963242962996) (lf 2886000675) (lf 2886000675)) (lf 69823350956091) (lf 14832803997) (lf 140203706269886)))) (node (node (node (node (lf 2483200005) (lf 3178761) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 123710025212065)) (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 16643981391) (lf 102816082649251) (lf 102816082649251)) (lf 99135754527527676485861384) (lf 57731139051561)) (node (node (lf 47830836387863) (lf 3408255) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 6107619411) (lf 16040911023)) (node (node (lf 8117288054694580748428) (lf 13892812828) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8120508441) (lf 136904298930391) (lf 16712007896))) (node (node (node (lf 188423) (lf 3490073) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 12885450816) (lf 125906229436549) (lf 125906229436549)) (lf 106115624304816) (lf 7181492323)) (node (node (lf 14027202705) (lf 3490135) (lf 14027202705) (lf 14027202705)) (node (lf 90673421238057828838834188) (lf 15436873830) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1695949) (lf 136904835899561)) (node (node (lf 1253401) (lf 12885426183) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 102762974726246480931749908) (lf 1071986469257216176)) (node (node (lf 14966579351) (lf 11274936360) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 8265118743802991411352) (lf 16846266589))) (node (node (node (lf 84122371432581) (lf 3522861) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875314855) (lf 14228676692) (lf 127005875314855) (lf 127005875314855)) (lf 46734143692805) (lf 130307497681093)) (node (node (lf 15944596496389) (lf 3359079) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 14832771277) (lf 16040943843)) (node (node (lf 972865490711134356) (lf 15436144742) (lf 972865490711134356) (lf 972865490711134356)) (lf 1499191) (lf 103367511432038939215151174) (lf 679987)) (node (node (lf 106113677893785) (lf 116559775957036) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138605) (lf 51132995575837) (lf 115457138711704186634747998))) (node (node (node (lf 42334217805837) (lf 3350935) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104984289447) (lf 117661166649416) (lf 128104984289447) (lf 128104984289447)) (lf 125908377182341) (lf 127008828350631)) (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 1958095) (lf 15906676909)) (node (node (lf 1286173) (lf 13892780056) (lf 1286173) (lf 1286173)) (lf 8120623157) (lf 48934106603593) (lf 8121147495)) (node (node (lf 12013838499) (lf 117659824472116) (lf 12013838499) (lf 12013838499)) (lf 69823216705583) (lf 69825364451415) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p1862554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31e60db817c907f234441f4c778ec6191457587c698a7314c11c828d0cce19a4272802d09052c7e0ec8b1e98eb0e241ca839f144a28244c68c73865e31c6097837298df2a9453b8c6d958631ae3e787c90f622baa634c68d0ca6197431c821f0436279c35989ae98cf1b4c3e484e317f531662f38c5898cb17b42d5855a916f247445b4249866e10141db42438486002c12445cd819617340bb4c6383d22dc618a844287a30f445b84c618d7e317e11c828c98bb06d462dc0bb01493166292855898af0f8c5a14c5587c61f2a629c23908fe19a2628c7b30f8d313e30587f0989b1834625c12d0ae9312637d87c6988f1c6461f4c458e2e19243414c438c0a14a42b94c418256029261fc6f30e7530f62928552987707ac5ce874498731bc43228664986f04142ab4c2f95ea30ba5e6c7af179930d63d787f09867004c08b415d805e00cc0ae8571095930c6287862c985f11b42a94c2d86360c1c0524c2b8a2a18ca44ac0bb05c602923fec7fd112a12f2614c7710c721952613c9170ffd309624a86b509212fe60dc81748da71f3c3e586f30e022fe2367c6cf0da6194a611c1bb0ba6185a610c5190ac102ae24d80ab0931307e3af853c8fcf092c12f8acb0c721e1433947e58fce1d3c3f24c1d8f520e9a60dc721060a1d0a457c90d115d30660f68444982f16ec6044c158c8e199a44bc89709792ffe1f68bfe9083205c420441d846e0d6220dc41b083a0292609c60b0fe930461fe8a54981f08941444bf197e2255a5d4c5f70a461552203c4071751303636287a09817096c20a836c98131b0c3cc447388e6156a603c3ed180b1ebc3e54c038ed21552600c0f706ad2ffe1ab835501ee2b725fec5070c692fee3d88bf98f6613425fbc5f717eb0f9c3e54bf38a1e16dc31a4bf18be61f2a5f7c44117db104420980a497d70a3c0fd829097d310141b84be784b602925f2c305051d2c96592834a97c7281c3bd8aae97c308a41464bdf8c8619925eec22b177d2f6e1f58bd98e061f3a5ebc5db0f8d2e0e1868b8297ab10841b84bd389ca138c3e34bd184be0a325e7c6fb17952f3638e87f297971ebc3e34bc984662ed25e3c6c713ed2f16247857697872c2c33a4bc1845e2efe1f58354977b16d43d04bbb84ae0ce41b94bb98b762ede36487a0976b0c341484bb38c721a3c32c4bb1881e1fca5d7c019175b113c22884b097572bec32c4ba9881202925d3c8d911f222c25d2c25b08160dd25d1c25706720db25d0c2e1173f06cc0524b9d860a0292421c30304b60a3a40dc81b1085217647c885c97370f8c56b4b99860602925cbc91911a92e56148828f03f6091a5c9c22706a92e461998354971f1bec3334b8d87c60d525c5c7030f912e262928554970f16045c2c5190a792e0e3818744970303ec5b34b7f8b761e82284c4b3096214242444b7d866a03cc1ab4883910623525bdc3e50f9d2de638487c896ef16c407a816096eb1b1c1464b738f6a0cc41dc4b7186620d5252fca5f00312dbe28c87770ec12db628784b296d7253c54680a496d3143c31a4b678a4e035232dc2c10cb6216e42d88d7921a235a514ca29127a00625b2c1ed02c52d8e4de86bb15052d8618b828e96bf1b0411b828c96bb0c5c3a1484f91e6213a352c6a50f312d6e35f87a096b31bec3e44b578d6e1e6a5aac64d0edd2d4e3b287ca96a316643ce4b4f87fa1f8a414c091097a20a448b8896969b0dbc1b981bd02712d2e355879896931adc3cc4b478b562d025a2c5f70f952d0e3d787c8968317b42aa4b3f8d4a1e6a59ec5b30f3d2cee291857696730cd407d835691c724344714b3782ce0ea248dc91d12352cd6197837096671ed43b74b31846e2cbe35d8666921724344854b2d91be241a435c921121a21aa595c9211177243445d4b298b1229fa433c81b10cd2c9e2918572964b2c5c4324b2381ea149c2aa4b21928e2964083810301e6006432386690cce13942414b1f83d60292570c40f15c12c7647d876090630c5c0eb84429017024440588309637076c0f780a495c3104c18b80a500d22b8237fc6ff047a199a58cc31900d20a3a58bc81711652c5616b82d503fa0aaa441c91911052c4e2d9879c962314543184b01865e0dcc5808288961b0dfc4fb4af387c610fa578c7f10e3a251c53d8a590e321c843fa8af315e21f1c3e5872b0e5a1cbc37d870107c60f642688a43161a284c21080a516221e6c5434b11865e251c52c839b073a26f44bd806905222c0c56e8b0f8a5a1dba586c35f084606cc3188a8095e3296453d871915e12c2e46988df923a237a584c01904d203241b94b078d760c6414880b90e892c16004801304892c0e100864e9603049c56e4aff8d8a1e6a57bc00501221ffc48b882895e71fd43f8871914f629644fb8af7150e1e6c3958af295fb0014401880095f7218c57cc8f911b12bde1c8837f1486103c50948859036221257ac5e70bea1342579c7c715e32bac5404aef881e10641f84aed923222b2575c5e50be21342574c095012e108a573c005097a2004482889895cb17b43e34ae387c61f22570c28f052207ec1354adf8a2a0c643a14add844e08d400c45418d5e097c14744cd899a006229cc5390e9a150256dc5e90bf2134256cc4730aa52b5e1aa835701e6040c113801895ab0de41c28a0695a724ec4a0838512c52b461bc838312dd) (ReplayFast.packedGroup 6 0x14a430b4155816a00a40aa8070995f2b343c68a24995b2aec3c78a2499570c2421f4ca9816a00a40aa8072913f227c25e4ca78dd21f3240ec77b103932962fb85549947179c2ec4b9f86e60dc41758b9e99430f841ae4c9d8a3215fc22e853d174e194a31fc63f0c822b9a5dec6c31779326e3ac853a992b092c1b94c9188ba3252646c8b710a932262cf879c98eb095c5a64c6f891a19d2635c30f05fe029261dc6710e1a1d0242bc3df06a91b4e3d78c3b19361ebc369885714120e5c4c64c3b8f5e215c5048ac30da626342e18ab10b562fee1cb8ace90af1ebc2e18ab1158629dc5528bfb0e0231ac57a8acf0da626341f1885695eb16ac3ce481789ba1d12369c7af154a1ec453b85c315622bd45fd86d314aa205c5614b6f8c7219c240bc1ed102d1b4e3d78c6f14121b4c1c689ce8da71ebc3d88a77154a170c5588af516de1f043694b6f96de1ebc55287b114ee170c5588af517f6259c3d987651586142c2d688170c5a15540a481d91876186435784930aed31be3d78aa50f6229dc2e18ab115ea1d9408385550b5a2b0a617c3e3020e0d5a5b7c7af0b862ac42d88c2e95f72bec1a54857873a29520ddc7650375205e3b285ad037718d426e855282fb06ec0be45c38f5e2b0c3d78817139e2dbc52a85c3151231bc2da885698df1ebc40b89cf16de29543ce885787362b3a409c81310ad205e3d785c31512205c5678c6d8d921e6a46cc2dd054d205e3d78b6f14aa170c544881712ce29dc3da8767070a0e74512898d11b201bc1ac80f30206006412b837306de0a2409582e108512ffe12f836e97370bbc3a14b098ece004c0648b0906e60bac1b84add8ec62b5e383846f0d721992456c23706a9170e3d78a77154a2fec2e18ac90e0e205c4568acf15ae0f8c52a8add16630e6c4e74b018d46199a56ec76316612b5e3d78a77154a2fec2e18ac90e0e31b2456c7af0b862d5c56445c38f5e170c34d869f101f327456745c38f5e170c56788ad0f35170e456845d092e205c3d78aa512ce29dc3b387630b16170c4e78389073e0e6c512898d14aa0f8c1aa8357041a035c01a80f31912006440781fb117231d41b98abb0922046c3c085190d0e158c2468acc900304cc1b945c38f5e1d9c53b8967102e2ffc4d6858b0f22117424b8531154a2fec2698a7512ca2a8c3b28ad714aa0f8c5cd835706aa26341068add071620040648a25101e0dcc5d288e10496097c13b8acd09261dfc31c8675091a2aec22285771636170a56bc8170f5e259c53b8767073a0e144c68a2515ae2364650835891b31d9c3d7896714ee2b5c5ff87b50f661d941a98add024e0dc406a88d5837205e2456c8170f5e259c53b88d9159e31bc1f18a55115a0e6c4e78287050a09ec1ce8385131a2c0451248ad91b2125c64688170ece0d62401c7831449200646a88ad0eee322432c80eb01ba1d6c31d863d000a14dc40085dd1006226644c84bc98df1ebc53b8aa517f61c046374c8d99221ebc5678a77154a2fec6508701191932863d7881707c629541f587c30f820fb4328853114ee2a945fd89670f6a1d9c1ce8385131a2894561810301e6142c243801909de095c041836f012a025c2144c918f5e2b3c53b8aa517f6273c3808c90993f0fac3e74c91902e1ebc64683e307362952646c7af18dd32263bb88ad11aa324a46cc79d102e1ebc3b38c9111b2204c4588c8d01ae0d5c1f689ad01c632244c64c8d8eee3232648c8170f5e1d9c648820d177e27ac10c8c9d95fe273a64ac6390ca532463d7868d08ba1ddc6484b6f902e1ebc53b8aa517f60f8c3808c6c902f1ebc3da8a3d0f462824191877b102e2b3c64a8a89193a15f464f898d0726039c4e7879b0d661afc5668ac908ba23ec55d859f158523ee31c85190f1614f45b788fb1155327e3d78817159e322464ec7af102e326e3ce8ace91f7247447d4c998eca325e0978576992b1ebc3ce879b0b761b244c68393139d31e60688c78992719643ad853c9923196431c86ab1599323e2858634991b15f456185b50b3e2a2455d8c8b88ba2e12644c5b91585321e22e853899070f9c3e74c818b4e1e72597c6b70ccd2bae2dc879c8da729dc55286d295b71dfc56648b3825e0dc240ec0e70a79205e3d78a09102e2aec3d78aa512ce29dc3d987670eca0e541bf83970722273c512898d14aa04bc5d2837306e2097c20680a503d201a40b185a10b4a185c249857a902f1ebc53b8aa517f61ec440b80d701da039c4d6898d15b606941c88a54834b0f9c0ef87cf09da069240bc7af14ee2a945fd87010f5e205c40e8ac8902f1ebc3da8a3d06461ec453b8aa517f632041cb898d06fe28941ca89cf0a3216043bd89670ec6320c22b853d1166205c432834b041a2cba40ec7af0f6a28f419187b114ee2a945fd8c81072229541cb898d06fe28941ca89cf0a3216043c0877b0f461d9c575853d115622cc40e881711f621943b0834b0c72083410f8acd13d6097c1f2830906e61114642c14f05112bae3d787b114ee2a945fd839114aa0e5c4c6845d15122bac5614bfd8d8e1d12575caeb03da2ff2641c7670ec619ac332822904f608e41b9812700312ff62db8bfc99032a9453b83bd078e0f144d689eb15b631fe38587ce985f1ebc53b8aa517f61ec43b28c2e98fb095c1b7489b88f219aa402c4bd100a226a63dc24b0ce9)) (q (ReplayFast.packedGroup 6 0x27ec3e787cb0de61c043d98c0b802e005400688ee9803005c00a800d11f121ae43587e097b31c0c3e34b298b3e2d2a2d1c5a30f312b86199822b06a929de1f78bd894e70cd46004a6f8f961f3c3d887b30e160032535c6ab0f35299e00a80171189298e3e587cf0f621ecc3858a5a94bf005c00a89009233005c00a8a28900f005c00a88d088bf005c48c421781d601f422f8057042e201a52ec859124d296e00b801511fd296614a8af694830e041c1896a93eb27d44c883c1132d2846334866709ca120a4fac3c3079a27524ecc3e306ad26ee3b28554933714543a249798e461924373494f866e0dc24a5cab30b1226124a4c949165225ea4a4c5850b22260a19fc6450edd0cf619f833d0995251e03585130181250e27484e50ab124ce03080c0925b18f458e491d8eda15620b9c1730995246600a890c922f113c2ac491588222b8247dc00f11f5009e2d280268033255c00c49019256240247fc96311fd23f649d88fc91f3250447c48ef926e23ba486c94f14bd23ae4a988ea91cb257c47248d1925a2342466c95b119923264b388c8918f24c446348c592662312461c947118524163d98c28920713ec60544d19296134243fc94910fd11460258450892b13ec24a449189f61242249c4fb092522fe4a588be89a3250c2684017802e1342006c00d09a1005600a84d08033299c00c490192f2006247fca73003123f6508801891f3290400c48ef93ea0062475ca6300312396537801891a3266c00c48cd94d60062464ca770031231e4dd8018918b276400c48c394b2006245fca5d003121fe52d80188997132c00c445188a20062229c453003113062608018889f113c00c445588aa0062404c87f1011214e43f8852904b21fc41244bd919a12f2048c8cd0121001646680049047233441148a1920a230a426c905109920e64828838912f245c44b47ff922e1ffa40cc9151031221e48a88ee818f221c0634025910e009242cc88710b1217e443885e906b243441a488f921a223a419c919106520ae48c882a900f24644034877923221da417c8d1105d2036468880c913b234445f489391a2224a413c8f9104d204647c8810912323e4472484991f222422e4c91d0b9107e648e81f88ec324043b0484792061d8241ac8ff0ec120ce47e87608daf23ac36b45c9918a1722417c8c90b9120ae46385c889b7228426d44bd913a12f20fcc84703f1209e42481f8818f20d406340af906602ba048c82f012120664138090902b20ac048402590320092408c8110049203640a8024900f20340124005900e0012404c80900092c266668cdc91f70054584415d8eee23ea013c02702b9314e0068c5299271ddc649463f889a18fa634c7771939319e2278c66975b1de46344509975a142229ac74d0a6933f62108d1e837717ac0dd4c7788aa31da0d2c5f9034932fe3638cbe994707b45f94c298a4a328a612c68f1851302e2288c2497930cdc6054b878ee62e1a5d9c6bb17912d7e0378b5e8e2b1dc45d942538082094a091c03f02451c4e27b871488d7111c235460389ee1c4a234c4f50c0501762238468807b00f402e450589e21412661c4ff1985225627f889498bb13f462e4bdd86662f72241c44f090501d6022807480e301140384073808a01ca03bc04500ed04e60238138827b011c09e4137808e04da09dc047027509a6024826884cf0124133426b809209aa654ccfd1551185e27e86168a5f114c2974481889e1202242c44f0909121e227848696071154581464f88aa193a30cc4fd0c31185627e8614892b114424a449188a21242394c4ff0e51124e22884928dc30ba437045cd808a32a20aac04502a9065e0cb85cc984713f46114d31881e110a416c82d0121309e0028c27106d1ffe3ff80049a5f0184144487b910e21ea43ac91d10e92e8605d8ba09a5b191c1054d2b8ec61a12694c13306e12c7648e8b1c884f18d431885a10c310c4e189830101491096213809f0849349e48d89069a4b01a4667816509d600bc0444d238b02163c4c14d21826a0dc268fc60f17aa34763b387f485ab13a427582d49a371d9c1b74d19801e011c00380451a2f045c0ad4d158e421d02689c397072a25aa688c12f0af1343e03781649a1b1da43b286e69a171c643f94d098c3a1d02683c4df09d21d02682c6010bfe20a2681c097012a10aa680c12d0c1a15e2479c4fd09f218ca416c8f31059200e3be880299ff086c4f24cfd8b022aca676c7810f06286a66eccdd19d933ee1bf839712e1122622784888a6b1d6c29a865899f304a42ba4cf78a3214ea67ac11b18412f9e1b8836f02562f9a679c12f02bd33c6093815a99df096c1b74ced8e861d1427486d909a133ae01a811699d31c343f04adb8efa2b6a673c4e309be12aa672c40d08160292671c37f072a26ca670c21f042a272266fc7650fe1336e66d86a10d2a272a66ec44f08a212aa66dc9bd0d2e2a1266cc3151731335e20f842101493356288863299a704bc0b14cd18f2e158c45b8906999f01a40604ccd89fe13e43a14ccb8a32158a664c25d0e4e1a1262fc06718bd331e3218cb6998b0c5c2214cc38c86191439446e18dc20a92660c2390ccd32fe18c8cbd80da0a3a3fdc9150ff6001265dc06f051d32e608d8562904324144104cb78e3a1a0a65ac4990abe22dc4454cb38e021f1a658c5770af2) (ReplayFast.packedGroup 6 0x155270cc475186d385e46f86709c2b1d1439d82e30e51168e36185a29b8f1d1439d82e31985357610d8d5c973300e424141198d2218e408c426f8d661e6a08cc8b9117a2e5c42488910cb2126c1378674822b0454004811883a738546e38ce503a62e6421f4e1583c60c542224d338f621f225a3c5190a76157c48ccaed117105063cd8b57146e32245198af514621e742da8a2b123205045a349198f3a16e44b98d330dd224641f186c513de0e4c4da41418d2218e428c889b0afe050422e85db1c23194c6fecba70a6d05062bf848d0f16146444d863908ba31a432988d311b622dc44985630abe126424d85fd0a02050431685b912e534ce6998a269bf706d430c4d338f361e742dc897307321b144da4b478d5628e248cca2f0f921f3c3d987b10be2246244dc89b12e637ec51d8d3314621ddc5ab8a369137226c5a38dfd13de1dec518810501ea28a26fec89b168e040c0798a289a6738444da8d33072627ba699c89b1a662d1a6fdc89b168e1dcc3ba8a3113de34ce07d810f1451226e5a38d3314761dc43b98775146e28c44f78647045a226c37d866b0aa23122699ce151c2226d45a386b7146e1de43bb89ef1462041c4b98dfb145e385c38086f31bfa34cc00b4e178f921f3c3d88dfc9c2b1e6c51d87710eea28dc4f78647045a2e3a709c6fb0cc938465a38aff14761dc43b98775146e28c44f7823701f6043c5148e0f8c8e37da702c3e31159226e51787b30f62381444d89189c1b0ccc63a4dfd945e179c6fe4e0b8f5e1dba704c2371bed2d1e5a38a3498cb1bec3e48c670ec619925a4c89d11cd2d1e5a38a310eee28dc3b98a3b18ca25cc2dc8b4898cb2d1c518877314761dec4f78777146e37d44da8c651bf70f8c1cc8a269beb1afc3cd4c65945e31943d987b11c0a24642f887ce98cb1f2c3e485e51c092d1e6fa8dfb14762d1c2928765145e31943e38bd30de62462703c235044e28a26eccdd90fe131966328a349c0b28bc37b8707123137fe3218686968f37ec51d8b47146937ee3ba89ef0ee228dc6ff8a271bf638146f98c59046e381c2ac87691bed381e51787c50bea19ac32289189c0b11e41cd89b5046e28bc6fb87630c8a24642f38c489c071b4c6244e018f621dba6ffc77513de1dc451b8a2f07c61bec3e487cf0f621ecc6fec5f5123137ee1ab835d167207fc11f8a289bf308dc1ae4df78d762e3a6fac5ed146937ce1cd89b48b3316645934df185d60bb43f94def98160e346b74ded85ca080c1524b9d86322e726f5c7990d561b0c2494de9845e0cc41eb83549bcf00d40894be9866e2fa209bc1b1026d379628784b4989b1db46264de38aa637862aa8ddf806e1212647c5eb191d3106672836f06e209946204dc38dd6370a6eec32f06e52bde0978b3a823f0ce419d844e823b047c08e8af69a171ef420c8d0a9bb71da42ab47258e4a1fca6ecc70d0ce1375e18883df088937562cf87989ba7143c2da863497df0f7c5f74dc5935204246e24dd1932a042447e4dcf8212230a6e6c1330a562f125c2c5831709372e19783589b930e1c1cc8a0c99ef0cd419988fe838f160c67b418d82d2071c0c64dc799ca11026e2c9a901ee23926e1c63b1a953706195863d106536fe196851d106536f631d86529b771c3c3384db98e321edc3f84db7913218f457e4db58d5a36ce32582630d09215e11e88569b630ff43f04daf8a0a12726d6c40f06e136ae4d280f7021200626d4c33511f9369e22584470a6d360e31e8d8292b32a5c5348959105135966b287b30e0e35ba6d2c5290edd35de1f18c551aee1f3a6d1c8b70ac535ae2228d6b0881368635c84829b3f17f43f1445f951a117a6cec7cf0f96366e3808a5f8f661ec44bf800d14bd366662489869b2f115c3354d958e021f3a6c9c7b10f66300264ec6fb193936463808c00993b2a643808017001a32726c7c6fb140536363c08c209b17143c3184d898b861f2a6c3c6fb13c936163d887b31815360e107865494bf25fc3d887b314bd35f66be853b09ae1782496c3e307da2662465c32f06ad201622984550edd11ae44f87fd10122224195892d08d5135e29d84d70a79178640288cb0bc1360628d816d0bba35f42e444699afa11a26bfc44b088e14f26bec51b0b8e14ea6bdc4f709ea1f7a6bcc32b041e18f429a8b1c9aef1ec43d987011adf27046b74923924622443384d7584760d726b9c0d701c60d5c1f6898e9ae30fdc3f14d6f801a005c00a88c69adb0f946b04d6b881a30b2353c46f0d4e19926b4c7871571359e0b385fd0bb135963d886f70f99117e006845e9ac70fb43e54d61888a11042068c6a9803291c6004d5f948616d45264807801a201a67fc21519fd35066a085769abb18e434986549ab711746acc49b0cb2355e5cb888c9aab167c5264d5391622be432c4d5191ba196268fc7031a3d353e3e787cb0de61c043d98d449a9b1c1c37b8c0b93f6302a6a5c2190ca935261b78373037a351e06481389a8b285c00b800d002a23f26a1c2eb03f609a26a0c1350c2e15ca69fc2eb04d134f619783549a7709c424d4b2b9656157a69cc6390ce934de34f845d19252466006891897df11141878bee9a6b2a843e786f30e02296c699c7b30f95296e0068a5a94c72a845378a628c830a5c32081f89a3f27743808a67801a299a66ec70316f5327600a88cc9853))) (q (q (ReplayFast.packedGroup 6 0x3c1e1858f0699231a4464843638f120d8a580c64316011a9e32186a69b1b16046c64f359e0a3c0a72fc6fb1cbd31362d08c4c9b0f1c0c6c349798f6e25e2533c9dd14cd296e5508a5a9d1301247444dd38662374a481c04b1205125602584948927012c2494a3b828228ea789caa5001a3c4a799c5b71bc93cc610182689e5f0f8c6324f2d87d62e2a795c5cb0c313ca606481629c8318e43bb8519091a15fc22e86751c8214f2793c57f091a14643bb86390d22117432c88d311b622dc4498b170ac6126c29e811b009a035c0b04c6180c63184792c29105be09aa791c1031e4308d41ac4f1f91a6196278ec3490cb13c6e722888c827b39a409e4ca58202329278cc6eb0e253c5e37c87c89e2b1de423082230cb13c4e5528017002a2322788caaf0a462ae2787c6390d22195277fc32f07c60d5c1b980d71dfd387e45b88df1c3e158a786c33b11fd37fe12f8dfe9a5f0c546974f0b88ba14f2784c405066e0dba783c2311a5d38b63748e2c894f15ec253857498bf1b0462f410b821603e44774dff8d5237fa782c39f0726281a781c9cd072e26c26b2c7cf1aca1f2a780c7b10dee1f2277fc11b028d3bf6421825b06063bf4015828a9deb10143da8ef4969b3b1c5a644918096124277ec09700e6210a690cce51a42029277dce7b00e60a3277cc33704b610541b74ef78aa6155401b80c908a93bd61ea8337049206dc1b84ef387ce17e43e74ef18eda15ca0e9c3e703a532ae1f28caa9ddf0c5403082909ddb3bb41be839714453bb6503838b13d93bae1be839313653ba632582590d093b9e1ec8b929a731a4469c4c75802631d2772c4850ab13b8e0dc84289dc314ac099857a98df1a4431c8c6e9dbf0d8433a4ed99db2260276ec45b08c22b9a76dc45d0eee19620a1c48d08ba1ddc348863902853b662d589848287050c33a4e9b86e606f41b7414391c2239c576889d170a050c6654ad19d362b444ba4ed78e8a3a8c3a14ed58f7610643f948478ac622744234eb5898a3ad2769c02d05113b4644e88da9d9f0cec09c4c918eee3242766c5271d961db41ac4ecb844e08d42294ec98aae155427184849d8f011c02483729d8b096c20f836e9d870a2c015828e9d831b7c3b74c75867231d263ec33918f93afe12f8372836f03440db4ebd863e20ca75dc1f704a50fee3c283fb0e221f82098c13117a93ae611c82909d6f089c11a88c897270ccc5c94eb5899e17ea1dbc7b506620f641db4eb3846a0d725c7c237171d3ac627284889d5f0f844654ead8aaa154c07d844e9d57101421f4ea988221c843f94ad195a225c274fc3e906b93a6e74d8e9f14193a6e1c78e9a9d4f23bc1c788f89d4b13fc27e87f09d471b643944ea1977a29321b1c32907fa0d8a74fc9f106fa25d274ec3d906a93a6e56889ec9d3301bc1484e9780da0a4274ac3d907c628ec1fb8a5298cf1bec63387c90ec619aa0dbc1b702712d062ca8b409d27181c3dc87f49d23192438b868a9d1f0ce413183729d1b01d40b14e8b82be00a40b14e898cf6124a743ce87136e0e3c4b54e87871a3a161c989749d073a044db837913653a061c6837b141939fe01684889cfb0ce42284e7b851602dc1464e7981da03844c04801867620024cfc643047208a42288686900f267c4034de38a4616542f68de29cef2a8437b870714b5316e0d78c5a9ceb2a8438086f314b539ce05080a3085536963dc8da499bf13ec27e84ff19be15ea5c8c22d172139c61e483a89cc70054006811096d316a45b44db78a7a1d6c329436d86da28d231dc63b1b6d397618a830319ca029449ec12b06e9226e097859b1675222618b825f0a8232fc0378ce508860dd40d881f286db39b4513814114760e5c4b981ed06fe282c444817f06861944517893d1ada27541b685b711361a6c515436d83da28bc49e836d1a62110c672840d1ce1226e10f83cf028228ec1cb8973113616842db85ad146628ac518845d01da397445a88b110ce2be4731834a9ce301a40b2816306d603240978289006a045c2f686350c5e14442868619090a30f21b6ca2f127a0c541818ce5014a04ac7358ba302be018c13e8a29019a0db2444c14114760e544da47fb8e322ec202ec7fb11120172737c72708221fca736c141072228ea735c12b02c539a60b281b102c1399e12f828f02ca05840d88b9c9ccb0fc43e54e638eba1962730c70307e1397e3518bde9cbb03b422e8b869cb71c5c32486849cb304940ad4e578de634ca68ec1df088922562078441087e347444a4cc78d46331a72ac71d1ca71fc40e087f2965b2cb433b4e51838a110a727c09700e5374e1998335145101c62da850f095612cc0168071016a02dc6e986330b962c22726c78d0242392e2468cca9c9304042ad4d578ca6355c24c4e4791c239165768536996b117465a4e4381ae01340b24e41912222c26ecc5fd1bb138fe24685629c7b103c616873317621fdc3b381bf17a934760d881b51a3938ee0148035051938e60168039051938de16b82cf0dba0aaa71ac24b0ced38ce06281229c630bac0e084289c5f0bac2144e2d88ae194a68ecd1d06e138ae3238a108283050451a4e29923633a2713c4e3091132c62bc857719621db40e08d2097332e643324c95863e3252712c5190abd388e24c867111be222a710c5230aa5387e3ad86709c3b19243b74e1b8bce) (ReplayFast.packedGroup 6 0x40c1ec88bf085231f227ec3d906ad082606884f909fe291c10489c1062e1d02104ca4704122a8227dc3e31a7a379c465435b8f6a0f543e4420987120e7c1ca8a1712fe27ec06884c7097e0f8c3e78d3d16fa232c01a88bf01fe041c0fd85fb1bba05340cb40d181a20d6c1048a4707362a82104c2090e6a0344550835b073e0e544bf89fb07c63062104c0d115420d6c37d820915321ba427d8a9d0c721a741c4839f072a285c4bf89fb065e0f8c1ab80d7020e2a3454a81970b6e168453d8c69152113ee54c869d09f613fc54a8389073e0e5450b897f13f60cbc0cb85ad0b6e16841f18683151a29ec54883570c6e035c634420986b61c0c1368f72832f07b447940d1898e132464e835b04da082437484c701460284381879b0e6a1aac3618a9d14f63a94552885b01a20cbc3ce819709fa0f8c3e08429166a0dbc1348013040a07ec3b783590ad2151429744fd8f3a15f4197865104da13ec05180a109fa34f41ab8035048a07ec1b7837308520534222897f1a8e071402d85991dfe2a3441e8b971921065e3da83d90f96065c1dc40d1953a1e1431c879104da131c26484bf13f61de46ae88d3145e28ec06884051bde291a068c3370f6a131c05180a1076a0eec1ee817701a2004c1348376945f1ea41918b1d07261e744bf85b30b4e2a3428c8a9090b7285c42d837b13f5216e50b885b0702291a42dca17098e02841f18445087e0e1c4bf8b7d03be05dc7528b731ce511ae31c848d178632421e8c7671a7a08ec115835711f622fa17dc2fb086d0d6e38189c115fe2a84235824b13ba082437484fb09f213f427f885b148e0c5c7b4874315321a3435786c704f61dc454e8a7b0c720d6c3bf8a2f07a227ec10f8323184a234c57c88df0cea12341bf83971522285c4bf812f19be15ec55285170f521d821e8c3e306aa1d9c1e8485b88d62bfc55084c70992327442d839113f5216e579842d049613ec27e868d0d5e1b1c13d8a9d14f6321c3bf8a17065e095c1ac80d710b622fc07d8ee1151a39045484af3999a09dc7528af309f6028c27f876b065e0ccc341826a95e710b405180a106aa0d641ec8429070a285c12b8371019222fc42dc103073a25fa235c9dd1ee22a7410484c7099232741ad8af308d6285c57f8c87154111ae2358af3148e37b442d4ea58f5e3a926f6c32f06ae2e4c1aa8373006a37b2235caf3148e028c05087c108d627ec57f8aa1190e285c1978ea508520dba643c385148d2bce5178f71153a18e437484c7099213e425f84ff16ba0c5c34686c70d8a2a843bf877115e60ef41f383e30f8a1f0440389fb0646087c32a88d311ba219c1a5839706fe035c076897f142e2a345d88aa50f522c7428b85550b5a2a52579c3d10ece1ebc5798c8713f52bce5c98af306aa0d5c739823506e637b606488be87a329ec31c87cb0bb6321c4fd8af307a20cbc7528e72990f0e5c4bf8c1998322a521e8c77117260d541ab820d046a035c32a88bf11b62df459c8b1712fe2a342c88c8686b71ba405087b51bda3b9c4fd833107720d6c62a8197832e0d5a1adc7b51dce27ec19883b906b6089c1e88f6e9dcf087c3bc87b50c72131c26484f909fa12fc27f8ee70caa236c58b846b148e2d7436386c514f62a8454a8f67100e1f2c2ed85ed151a03b42c58c869dcf1a3c7b74ded87aa0f64523885b93f611ae57f839115410f4652387b5072227ec19883b906b608d445f80cb06ad0d6e0508f6d06b5082626380a309920a4c3818d1f193a0a9c1528ded040e07f410486e91dce27041e8846b153a216c7b98f09142e0dec7b54f738146026427c84ff063a1d0a7b5c35513f50f464e086e90e6a3dcc54e83d110b70ef41ea83d9148e27ec6ae885b1ed53dce27d84ff0d153dc6357846a9dcf3b9c39a86c515423dc474e89fa9ee32a541c88397148e25fc1ea8c189dcf3b9c7b7caff15413b9e27c84ff16ba3b9c5234f6d832e1f2a773c3911dce27ea7b5c2f5042a0af27b4c6bb062e33321e8c9c11ed2285c1c0837b148e0f444fd4f69898e132425f8eab148e34f46f74f6783ce17cc3184f659d363be40524f63940626c434e8a069ec3098c1b74f5f99c60dec5114f5d8f0e27fa740ce8113e20e044f64f5b81ce262a613cc271c653d661cd839513e13d5e2ff87e29eab1c2c37c801689d31f2427487ca9ea70dc47a8c7670f8d3d3e073853a9b1317cc6c44dd186ba0d541998dd09e9b1d9c7544f4b8e321d027a0c45d0b1636da6a7cf411a9d3d2617787409e8f1bcc3e74da9866636a247ac09111e93d16222844106362fb26d0c66b0cce138c6d04f438de2199a7a0c5f314393cfe2f487ca9e7b1bcc6a24cf98a5633e279dce9b06de082c17384289cdf1a2434187630c962ec473782668deb182c2d0862e853b0a7437a87170dcd3ce62dc8c0c9e6f1b4c2f387c69e4f01a40ad4d7d9afe35f20a1c78b0285317e0088c5e9abb1de46ae4b418a462d02235c4fb09fe1a22223c44708d535f627a8d7c9af31ddc6bc4e678d5e399a77bc78b1e4d050e2c381429dbb111c76e4db78eee36da08ec03f0239341627a8d049b031eb46c04e1f8f16387a715c7691ded0176223805c9c1b002c7154c5f802638325cfcec7173d314e62f8c52933f1aa44cf4c75802231d2726c57f1c9901c636180709bd7012c6f546418656190247dc00911f5)) (q (ReplayFast.packedGroup 6 0x39262fb8e4899ab25fc66a40bf8e7602fc39e4f55994e3d526c8c1e11355331e66386fb1cbe12442508d909ed3098c3434f679d8e2a4453d4be184ae2f82653cca71912329c0dd8a6b15d63392653ca6b194e06ec640898499cb260c3c58988995f017c0b24cad9d8e2a441b7837104ca04ac0524c6580d60292594cc6516522b3c3c48a22965332bc6728b29195932be65787850f122882672cac30f122872656ccad0f121e1c50d4c65837633946328acf12c6262c3c2878715962ae412f812f06e635843578f6580c6097c1ba83731dfe38ec54a815a98a71aa46294d1b80c63a2c0b08a95006a0a22632cf651e723d940dd8b7118ca346a7b2cf651ece169c364c12f17421e7c35986c909253d9e0dd89849ecb09bc66c4ce599ca3d56529838d13993b3e43a8c1c9a3726343c3898299cb1e6c3ce8ce50b4e1aac66c4ce58f3606ec3558b7099b333943c28787156d2dc64c68785131106ee1a181bb19b20e5c1c78eed1e6a2b3c4b18a53081e346c7868ecf18261d9c7628bc3122a2dc2767ccd9072e2b02694cd611a5223fa68dc1bb19b20e5c567838f14a60d0c776840f1e6a04fc12f836f0ece2b046098ab90f1e288c12f840f1a360dd41b7860f1d9d346e12f840f1a361fd2618c59d0c1630c27a2ce9314b534ae56f8a90989f1c743578c4e92071a2c481868498ef1abc63b4c4f9a56313a1dfcf4507960efc4cb48958f5e22527a2ca27078e2662797c6f70cd53c36786877f0f022ada786cab90f162b2a77fc76b04be1a1c7618e729dcf17d47314ea58c2615d273ec25b014939ce19d8e7c9ccf003400a801711d5398e00a800d002e006272ec6a10d3a2a0a71ec00d048111e623f84791c571344702c015002e113a700c71d176137be2078bcc9bdb005400b800d11c9377e38e8c4e9bab03240884dcd8be2179452d4d918e3a1ab439d4d6d88ea156a6b5c0171185358619c8f0c9abb1bcc6c84d5b8e42029244ac895176133660dd879d071e29ac66c8d5d1912293455f878d143a2bfc3d78d5a9abb29ac1c98aff196135060238d409ab7103c3fa856d06e20dd419c8df104d1350602483748b0f32445d3858699b32b0c566859f19b1348655e8c91157d33fe55485f31341339666c8acc99bf092c1f9837499b31e2c55d4cd78e3a1a122c3c58d0b0d31de38e868898d731ac63b4ccd94961e2c5284cb193961e2c4e24ca7957e321e3c58ab298d71e346354c7794421e3c55b4c6b8f16286a633cce119fe26ba632c6b31ba91b96372820a813302647b24c5b81323362620c0991e5d30b604c8f54983302647a24bef8132316a5f6c0991cb92f9e04c8c6683a702640e94bc58132398a5e1c0991a41222604c8888974302646584b9f813238f25cec0991ccd2dce04c8d60968302645f74b1f8132319258dc09918812bce04c8b9c954b02646b54aa1813235b2006c0990019005604c801494df02645374a9d813231aa00bc099002d2a6604c8ce4952b02645d044278132109a548c09919ad106e04c841a951b02645f64a7b81322f9a189c0990625298e04c8b9e93bb0264616499f813231da4bfc099163d245604c8b1a880f026420348f381322452052c09901491d4e61185748b2f1ed43e54507878a0d2a0ddc7890efa2774511878515960e4c4e6825f0f0e2ae409f87530eaa1d1c0dd80e714c6141c543858d1002165c5638587116a219c1c78a531e1228ec479834b043e25fa479c3bd078a23cc4f445978d52267a283c25f0d6a16746e6848f18861a1c324864b14b6141c47f41bb8f121df44ee8a230f0a2b2c1c989cd04be1e1c55c87d1027e0d0c5578f110b2e125c53185950bda154c523880111fe0ce4325876f0f621ecc52d84790375298e3be89dd1581291e2a980370aa928be2f385f514b5285e2a9855517a6377a4eec9dd0f0e1e1450b8ab70b3e2afa50bc9dd07261e1c50b859f04de271250bc26f13f5267e321899f18a63bea4fdc393138d27761c98785169630344e5485b817202fc14745d18d661e7a2ccc5d10edd165e2988f1114462ae45658a870b2e16642f6885b0aa50a7632487bd053927063d887b314b525fe4f483e511e7298c2f885e514b61ec478b450788e2141c25548bf8916126a0ddcb411bc600dc2728bd3037604440cc87ce90b72d0401b8dcd091e11b447f8c4314b60ce43258e00907b00dc256459995962ae45118f11155e2a1c5e2848f0b32011c5938d410ba2172c3b785530aaa00dc08f481d866e0dca2ccc64b0ed2123c2cb8bc5164e350402385cb1c55161e22e881c8ad30cbc70244bf87da12fa27fc457095d13e619b88b2899312342af44c78bb6329a25fc0ff1195099e2938452832f035c6e540d182060d72050c20304cd02660508099148e2a54068897f0b72065a068c0a109fe13e40688099148e1cec3618a7b0d562a7454a8c891522123436289c10ad22a643a0831113ba086431c868d00b6161c57a8a8d0eee356a104c51904110f4624682098232157a051c11b0ac9026621680a1098e132425f82090d8a1aac4e08def0702285c06880a3013213e427f8741063a0fac1e887c88ad3028427f84f901a21adc39d4545824e0dca050c0a10413034427c84ff0e75028655080d10146028427c84ff041210b43a0839b070a0e441ce89c1142e27ec4bf82851d4a0cbc1ac835501e6) (ReplayFast.packedGroup 6 0xa22425c7ff1096094a3acc91b0eb13ece113823511f13ebe113823512193eae113823511d53e767bf83589f3301bc19787730ee22aac360823717c20d640798103121939f61ec88cb172603cc08188ea99bf040c1ac4759916e237c2af87590eb61f8c66f86749ae31a542468fb4922f114c48b41dd80d207740ad4c238676308a69fcd411cfa0dd2492c7a91ae1046656181191499220e3bb8faa8b6734fc6ee41199f5e3ee47d985a7156616cc55485191eba2afc2dd8a81091a271c34c857d07d6278c4418b57157a1ddc31c845d0432046432c855f11a61f5c70b48839f723ebc7d985bb0b662aa44418777157a3e64079810306a6249400c4f999f3a372a441c9c71f5e3ee47d983eb13c60bd43c88f99147612fc4d28f5d157e169c55985bb15021a642d98aa90afa3eec2ee85df1106372c06b80f30206053400c8ddd0496390455e89258d6e3832441cabf091a271c34c820d1106249444e8ccb0236350e59a8d431bb9220e1e183f70f5225545328a9307f61f8c3f086010e1e2d5c4148abd039e18e422e8437110619627ddcfb91f5e169c55985b3155214644e38f5d157e16ec54086990afa3eec06b814d1bba092c7208fac9f77271c54086991b9608346fe8abd1f3b08fc1168019024e2cd46ee82eb1f3937f631c845d1bfa19627d9cd3d119603cc081814d1f6600627dcc9c71f6f0e6c5604fb5924a248444e890b0abe1d343cb4fb383f637727d8c777158d3e6619783d906ae0d540a68ddd03f63e627d7ca4d14020e344e34fad96ae2af27d5c45d02313a963da8ea49e630b947984c65808a31927d4c70118153e5637d86b90ccd33a63d48ce8877f0efc4f74f698bd206827aecf95065e3b1c7ae825f1ed237727d3c25f1bba049c097832f1d360dbc76388cb06b20f64113823508523e9622a82ef12053d767ae8a4c9f471dc434e87969f4303cc08188f89ebb3d747cfc39b138d3e7619783711f3210a47cdcf8306b13e661978ec707b21ed44658f9781e6040c4024f95949a3d747c9c39114013e462488f7a81fb03f447741c98392073c40a4f8f801e001c00c403f807e010c6658950864f0c9c0914f8d9cbe138c7c24f8b8bce17d42a18c4f0ede13440068017002a11527c4c391073626c27c3c6170af53e1672f86fb090600e45804f83812a06cc0ad802b00e93dfe079810311fd3dee12f86af0d0e1dac1b98f699d36054c7b74f5d94d62b026f7c0f101fa23aa611c52b026603546118ee09ad3089c11a88fe99db0d6411a8ec88ea70cec29581330ea6035266ac25f065e192c1138f3a8deb2e4c1ab86f506a9313e3d88e1c9897192c7b44c35805600e42574ba9821a2ea23c3cab10f0e2a9a56dc0fb021e20123c7ca4b073227123aacd69159d0abe0dd8f5d141106ee0dd82af0f221dfc3c187551e1a2b6c4c48a21025e2afc3c6c60b0b4215e4249860b025e16842ba87650af2012c61a8c1305de33545484755855e1e0c0dd87550f1a37bc3c78ced12e226cc49d85a10c161c743578ddf189e2b7c3fb876505d6312c052478f8eaa37bc3c78f7b04be313a7bdc78f1bde1d5415787810376260c12f871d0d5e240c56f876b1ecd1e3e6f7878d0eaa0abc3c081bb12d62714097860b0b421e3a7b2c49b015600f2700c6af0d1137be1578783143a1d543d78e01149a0e441574dcd843e278a67ec5f51025329e01b8668986f0f945bc4813801a005c7bd478f8aea1d946ef4755855e1e043be81bb1006263455d878d0eaa273a3c6c395055d1d56097896704be1abc7b2880106e60ce4464472384be0dd2309c47f186d0abe0dd8723194e258c4c582af1e1a2b2c3c2878d159e288c207812f06e20dd43b383390fea37c4134861318c602923a8c12b17a91d1e12f8bec8deb00d447f42af8e8e329c0dd898b055e288c3c786f515711d1e3918def055f06ec653898b12c61c8c56787890f0e288c55c812f1efe2a846e689e9158e3dac10f87230376329c4c5878914461e1c55c8b2914760f140978f7f12c61d443aa874719fa058c745815f07e62a6402680691ac2035c03589cd06e60d2c543824b10c2218c34f887510262be432a8c1d055e09d27bfc96303d22a647bf8cfc9b9b1c8c65381bb13162b3c3c3878914462ae47b58643025e258c67e81631d16103454c8d61016e02e41b9844504c637343b785750f661f0c213c4270c2d3e0612f8bed051d3dfe0f481d702a2029413283749efb35847b088fe9b9b258c294852b08a639dc02f815b006e00d43354cfd92c60dc41ba8d6104ca3a2c635c1e903ae02925f4c557005a3b22594c12f17d11c9e561878715651c8e6358cfd14461e3c55c878d159606ec4c58b290deb2b043058963186a1c8c393897f1b9a1bd27aac239045223fa635ccfd03763d546358c8112e21e344c44f5584de3d527bdc01512013de60af8165025a01a40524f73801a005400b88cc9d4b0f6c3e44cfd965206ec653898b1eaa33f40978f731d4a06ec4c58f6b19f93dde0ee815b1eeb03f407888fe9d4b096c0dd898b19fa04bc4b18ea500d2058c0f58ac09d4b04bc7b380a50eda3a927b9cf6d1ed716845604cfd958206ec4c58f0d12c633f40958f6a99fb3c344b18cfd1ed73dac7b8c0691edf2bcc2a04f6d92c60dcc1ba8d1b1ac13dae12f8f67014a1dac3938902981f3c1c1858c0f11fd)))) (q (q (q (ReplayFast.packedGroup 6 0x231264dc32f17811d263a48c9a8e7f1bec35d873ea0270ba4394501197722612807c227046a2402806c3f307f20fdc4b88141065e2cd41b783d909fa0d5406481fb006a2402454c70b1801209641288a8a0172bfc5294f8d9f1a3122804c5f90bd2204a803c6f310253ef61c88ac097c73ef45f14e9f81fe3a7a802ce6915e52ee65dc8ac29fff041c5be835d06ae1db419987591c3223227fecb911192040c7fdc23f06b903465c98b7d1d6e03444644edf8de63c4a630c0f3020623225dccfd918c23b7c5dc8ac09dbf0464706ca1d070a2932630cfd918c230347fe4c61823228747ec857d1ffa169c2dd8ab31ffe28047fd8a3518c22af45408aa90a321ea41948777106609bc55f4833891a1a4431c8833108e238476f4c618d7e08dc5358e0d18c20064801c33501e60d62759cb931d6640065be80189fff293408c83791439318635f8c609e5f19147974ffd949a046450e838515813fee1ec833117262df479180189c37149470d46cf8d361b3a258c3911445099e08382670962149c6764ff9836a185a676c359046e33b25c7c6af171d37866f08e209d67040c7594b8f8c862e3a7fbc28f051a2bcc1a98e689e8719147a14b6f8d1e2dba7facb9316fa24347d780d082b305640318ff399ee0d627f8cb931efe0d741ab83351ad13e7611b86bb1bee38343b58f9c9fdf0fb407f8a731ad20d727f6c4f709ea1f9245fc28d0d0e013445f416f87ba05ba7f5c3d906622e4c27e8f231fd303cc47e4dd1932a37441f68a731fcf089c11a88fc9ba326541f68a731ba13f963798e628caf195c3a5865c9fbf1c545284fdd876a3f741dc4fb98e023ee27cbcfdf00263e5a78dcf1b09313f8e0e284369fc322ac29b4fdf8f6a0cc41ec8f9706aa08040fe876f076a0ee42948fdd837205da6c2c4fd076a0d54079810303fa23f26bac1031ae930a6379845e87df0fbc4e88b8b1b0a30a21f7c3ed07de274268fc6f31a3d3ec60798103118d087610e8fb09fb708b411f88fe9dcf179c7734183830614da7cbc3310f6a3e5c27e4fd9949a271c08c83811439368e1168da29faf00cc2424fd59faa28341c48a529fab0e041cd8a229fa70cc427e4d858bf236127b4ccdb15961a64543416f82de3da27e8c20d0cb13f061988b329f731bcc6b74fb188ce19627d2c9e508ba276a739c23f045a231a6d1c23f11f932a61fc83f71415309e22e871497c33ec45574baf94461dcc50c4ba18236368a3accec90072155a08ccac3018b04643ac8c0d01890a0619782670ba212c2062ca4d018a0cbc3ac8119175e0114031806904ce0a047e2825f14f6377474d8099024e029466a8fa484cf01bc0318045020e0d64113823704ce3b22140c759175e01a4062832f02320a04079812714c6057a140c1190eb22ebc037849317420134062828115822afc5548a8115662af43fc8ca90ee21a3c246845d0f2e126c424890e850301bc0318045065e08dc1ac835502962ed46ee8455050228425d7c0c5065e1d6408c85d109622ebc12f881d1d363dba258c10702c20d647918047044e3b2c227855688ef1744258850916be2f8423b8049089d2ebe61381190eb203142e8881d1ce612545d7832f0d8e088c2848235052139ce0978e7317422eec7e04c8b8eee322a7c9c2370d760d640818a10984f124c08c8759018a17445d08ac1157e2aa45408ab30ff232a434a8773091a1e5c48388b71996046c0b08bbb1f712ed612b8c7d0c8e3cec364c3b104151746079812702c1088e57983190256298c73540c582321d647c985d116b60d7c532895514022af455f86c915662ed4026806f150203145dc8aa8818b12343488779027e14642bf845d1dee126c10982231116223445b8aed1996157c29e81ad018a309a5dac1190eb23e4c5008bb517731b1459e4bb595522ed45dc8a80976b17443648ab316b62af455f8ef7041a087c4f186c517693f366108fcc96ef2ddc08284509f931a542468fc89f9f2bcc1474fcd8aca123453e4fcb820a23fa7e4cfc90f2d2ebe03786c117c212cc2588477175e047c0938163017a298a40ec0470092026c04e8d41103a10a27e4c0a3120d3ede00684828eb33edc08c879c814722dc05187589f8f144c2594d9f8f52367a5d0c12f17413f16197812f1f762e847478fc381e63f0608184509f7f0cbc0978fbb1d1e3dfa7dec7730eea27f27dbc9c71f6e2932739c12f17423eec0b08e7309250efe1e183be9ce701947394fbb825e3e660b0815f016a298a492c76d066e15d44f785fd12493d763b68e73192d046608c8ac29eaf148406285628b7b089414482fd0616029208cc5bd15fe0462611c25b051116f608c8f93065e16f4093814d11aa0d625bacaf3052116f67c98a4d1eba04642de806f184603cc08188d50032095c5ba4c239eba04645268f930b7a169455985b1155214645608f99092e0cbc3fc895515262afc2be8dcb041a08bc11b88d513c62af4061868f0f2e241c484891b172e309438a84d90dd6119c1ab83d9146a1ea41fb8f57088d23561138235003116f61978ac10ff22afc2be849315021a546118ab30b7a1234083835706b208341138235046e006455e8b670ee21e5c483890911be2e5c69c87150496115c1ba84bf07b2316446a4c239776308c0798fb982060062611c32f18463c8400c4f93949a3e4c5604fb595e6) (ReplayFast.packedGroup 6 0x2b1c22e86910c7214c45f08a9f14e214642bf848d11020d6410686591bfa234c2ef85dd11be36ec44b48818afe035c7bf8c8b165a07d4455825312360fea03dc66f092e124c5cd832f056e032c80887d1085a39b403d839b097e22044e285a1025e344440e8ddd06e218347cb8e2e91030cbc3b98d23120e242425f898f11022724488889315da246c45b89bf137224bc2c5835f202214647e4848d0ac617fc30086fb133e223c7e98359136a40a43d480c30fc20fec091870f105b20dc41d8897105a1164055488f81ae03cc5c390291b2d22065cb8aed137e26e4497858b0ee618e422e8715192208345df8e9d06b226bc4da80d70442084437686eb0f5236046df8ae680f719bc24b849317360cbc15b80cb20221f442168963097e367c03d85a1025e3e5c68888559f7637741b8860d1efe20e6130842880f7404437d899f092e1f44298842d157201ec08180f302ae3f6c3358da10906130c285862d015f18d40ec861880f712fc4d5832f16c627a41e689cd05ea2a7c4b08a711cda125c3e88fd306b228ec1068fdb047e030c09380af0f5201ea057c42d10aa220421b81c502b6013403a8275012e0254125842906e901ee246857f0a320d7c45b891b0146158c3f083fb0bfe1804091870f106e20ec41c8897105a072403d850308b20164055888f015d055e37d899f065e040c079814d02ae3f6c74e866b1b42120c2858ddd06e238c43184d9f865e2d8c4f484bf139a258c736866f092e124c808853117c2390431c845d0432196446988db11be246c4498d3b1dee2ae47cb8d111b3e28ea69dc57d0b422ae42468d3b18dd2d8e1f58bdd1efe0d5a590c65116c62c827f4c49516db1b1c5b64fb5865e258c54385b700de1b1c2e88d6904460a427c9c23706b23dfc74fc6471f2539b634a869913990bee0e782fa98f704bc6888ddd091631ea720c9c907362b1a6f9c5a11a2137961178e9e9a47162c3cb4b9b9e520ada41ec5190afe132215bd0110fa210b441e9021131625ac1c8896f056e2624197825f1d360dcc1b7881d0d5e3dbc7208af31a8e3b0c7e98429012e01cc2878b9a856f20f44c5839112de40844b59011056e261c674c23709ff1bec4cf8df6856f404441e898b072225bc197902112d62f044b6877301961f44216868f0c720adc4bd86c70a1e13fc2ce881d1c82092c12b825b1be612cc6f2848b08ae19d447088e3172e248438a8653041a1ba48118ce90e7513fe808883d13160e444b7832f019640844b58bc112da0adc4bd850f0d8e1a3c33787730fa210b469184950f2e241c48488df172e13fc60fccbf173720741b78e9b15e62e6c05244ff8d8e18e412586730e1a1cec3a186e904fa13fc32942b78d1e1dcc2c5845d0f2e241c484887515da2e5c38a8c91041a0adc158902306b2307406b8c1e9be71674033806d1be62402720c32f1d362004579900f051537ce052860d203120f6216883d12de2c1e57f8e86907b2bfc41e8a6b131120f6808879d0b6a25ec644898312d60cbc33787dd16ae046c4c38197966a0dcc175824b04d22cb40fd81968fbb2ef4644879d16ae25ec4c1857d130e123427cc8831995032e808842d07f2032c27c8ad113da0e447418f39144513e61fb80cb1b0a0fcc19b8e6d06de0fcc1fb8d85066e3ca427e84f917463504808824b04ae097c12d849512fe20f43ee839115962a1c6f980d71c822c1c13c803502c6049c6544b07965a2b1c6a08b0714f537ce12f8acb091a15fc6a0825b12fe095c12583371be623fc031815b0236332c53d88bd112234e45638239160f1bec5834e41866e05341b84b2d8d2239023eec53117c6281c50289f70b021f7241ec97f09fa16dc0378e6b02ca058c05280c90a2220f465447dd9f921a5424687dd165a1e5a794caeb202139b6216896f07223a1c703caff131523f649d825d04b225fc79488fc9be70cdc09383709b0b39b44f74ca991fe0e444774ba393fe28a61c88ab889fb13f47c489cc89fb0e341cd8a0681970fe41f980cb195225c419883d90f6a3612065cfe9055a0fdc1f99011065e28a40658aeb17462df427e8a3b1c0e37ca27ecb7d1a820cbc27e803501fe40b41cd8fb5044e133426587b5076e0ed40bb809f05493ed67da88c6a05b3dfc7dac7b503fa0ed25d1c3f31a820fdc1a98e9507360f644da8e07024e0dd413c825b2059032e4b98fd307b21ed41db8035076a032c0fe890094530cbc1fb903120660d541f98d41065e0fdc74a839b07b226d41ac8f2301e628a412b8ba30256052c7da503382820f6469e50319d3a25ca817cd69139940b64bf815aa057263c11a88d0a05308dc73950278c721a4c6a550258a32160429d500d805200dc6f24fe987ee40448068fe9204a0f641f589d49fd30fe465489d31d3a3f4c5ee823b1fd140965759024a01b0fe44b8896d201a326c810896aa04b0cbc1aa8b7d204a0e6c115c22b045e089c11a88c4845726bc11d822b118d40964f4822b1efe232a808c7d1085a4042767c2931d9d30561168c14a0473a744b9839d14753a761988e9ca0430e641cd898aa03314ac0998574a023404480c901f8732407657f89c685d30b542758d0705d22c5280dc399138d4066808839d15813b8e74d8fb49a530cbc1ac8235044e35a469481330a56200406a82eb1dc5405e57f89b2821304244635015866a)) (q (ReplayFast.packedGroup 6 0x1aec37d87498e76267c66086650a16120a352c8df0c7234e464a8b1c898f126c721853c807f15fc22e803e894b258c0978c971eda2eec29584530773096c4bf8e8a864f14641af88b701462c746658601064d0d1679c9010807f3bdc1a4803e8403008415b901115d613f207ec0f101f900fe1a2815c80430adc06590110fa210b41978021007e08040e483b9085a1f4480881c9150a125426343b984be20741b783731d36049c360890305de3dc405242fb85f60cbc0c3835904ca15147ed42fb8b721a92100c0cb056e0084808820107720e6c17d89ca8773168421b8aeb1f7d080601f832f20221f4421684a50ee60e6c4de89cb138a14642c0881d0772061c1ac826506de0dcc177811b024e1f6c3a4820108a91f6e345868509161a3466843b9897e0cbc3e8842d020603cc46383b91ec1129601f832f20221f442168437103a2bac54384a506b2061c132836f06e60bbc09387db1b6a23fa3edd0110e93019401c86ad1e65129619787d1085a03fc08180f31efe3df41dcce8f04c6192c095807b06a607f41dc842905de36d21dcc7b51f823f742ea83b880f70cbc03d443795d62b2a0c3c5b712fe057c0b2812b18c900fe19790110fa214c42168497007e0e6c21b8187039208dc791849106b203cc6ff8e9f11c9061e24b832f0fa210b44e584a50e920d640c390288e93190c197810301e639cc46382631e750bee19782fa886f00fc24b832f20221f442168437039212443a4825f103a0dcc09386c10d5e1a1a3a4c58b0ee60cbc4ae8a9b14da2b1455b845d0d3612fc69189a912122bb45cb82f48d831d8c3258f23100910de2c5839b0ee60cbc808892f137226fc4e589c908ba1a6c691890915da2e5c25f898f05ea271417dc5a1025e3eec7478fb085eb1dcc28c8b870a6e035c07580dd0bbe17741ac863b1fa100fe808803f085a1f441978aeb1596097c1b981271ad23e9c74e8cd51efd00fe24b832f20221f44216803f15d62b2c17a8fd306b20be67ed8187824e37740c3837085eb190c19780f31efe3f6c131807b9d3a3cea01fd0110a622bac56589cd158e2f8401f832f16c627a410c82f5097e26ac1e6869f08ba2a7c4b08a71092e2ae424885190afe01ec32c8dc30cba18dc3ae87570dda0be47e98a3b086e22ac45a88751236221460e87e10fc60bec16c8d04886f1a7c22e86591a6e14dc07580dd0bba18ea17cc57f01ae3dfc6458263115638a434541879f060994214407b91ba236c4428b17086e14f40c38536807f16847df4021865e0adc06590110fa214c4216866f173600fc03d839b00420be40e482371e4612541ac8b210b6e01bc360847685f319bc3e889bd05f2125437fc5b70df6143c35c899f1c2a1bfc25987450e7601ac38d831c894b0f6474e8b7d20510086298901100f619bc19787d1085a00840e48495094a1ea479184c714560f645be8b931185072619785a1025e3eec0e48bbb1f851296337832f2022125425f8bc1094a131e2db806f16d912963b98a57128a2a0c53f899d13b61a3c28c85810f2e241c48989091236221457687e107f61f8c38781cf1a0a0ad62ef84630a6d073e1e681cf05690086298901100f60e6c3b987d1085a26f472085b7097e1a3c4c782f9138a160401087970f461ea448489b515da2e5c1ec8e9d1fa6083406b8c25098e1d2217cc4bf0b6e0cbc097881d06e237747cb82eb12fe10a40b1860d1be6129431940218d1e26fc49789bd0ee614642c08797120e242448d8aed0fc21f8c38785fd0bfe143c31685db204a14dc06b802101ba118c7e98447136901ee7da8a8700f60cbc54385b705f20d647ed81270ba2057c0358a6285f32a1c0798f7f1fb6191c7ca407b865e2d8c4f489cd05ea12fc4d583cd0b6e19bc3e8842d17c2390431c86930432143c05485fd01861f8c493891f110a2e5c21b8d4b038a1ba45f985f10bca296c3d887c907b201ec097885480f7125403d40c38f461ea451d83d91a6a1f242f28e748153258c31686330be217944bf8a5b1cea1c6c3a082df05c20dba03dc50f0b6e1f442fe87e3124e247c4428859172e10dc0e28bf30cb2179422b8619095a04ac0e0804d06ea092c13a403f8cde0cbc15b80cb20221f442168497092601ec43787730d2a348c2c589071226242448888b711be246c4428aed1126072401f80c3046e22b41ac8f23077a035c07987db0a323f2424685ff0c020be426b8d7f1fda1f841fd870f105235f40e78437015a02a424e47db846e383c47541c9865e16840978fbb192e20745dd810301e6114a061c7730d2a348c48388df116e162c197835f007e07247e4848d01860be63ab81238fb619c2061c6010bfe123428c87730d2a348c48388b70b16158c48d8fed1222224c4848b9715da244c44287e107f61c3c24685190b161dcc79180c306b2035c17c8d7c8187162c34a820d044e309c53488cd018620b409142f98a32035c0798c8b09ae23344ac8bdd1726073c4f283bd056b0be421b41c98ee61a546918907116e162c01f891b1fda24245cb8913110a0cbc73e8ab514c212fc5e089f5146618e422e87151922268c4f087a91b7e088410882b507f62bf40e4843690df01ec136849717360cbc1a182b706be404429883a3097e21bc4388ff11356213c1ec8a3b0f52223c55c8f931101223e19785a1025e3eec5dd8f7e9103) (ReplayFast.packedGroup 6 0x32c7948aff0079032e2168aeb177a2bfc5358b57191225ec743896b1312261c4c1896f0fba0cbc08d81968043032c0108201056e0d142588099085a2b4c808853105ea0e140c186a910d62d7a354c2370d52190c3338a110206018c629829104ba25fc0b285a109221cbc341418385ea0e1404c842d1faa2b4c8088ff1030613542db86b500de21ac146828f205e0d4c18286c090d701bc2db825d04b225fc7bf816483070bd41c280991fe20f6451d83290fa210b421283eb158e3f5456990110d5e060c2f08227205e0d4c154c6c104ba1c7c18282f10e7a1bcc15446c192fe05940af8069024a02922f0c0990d5e3fc41ec8a3b085a2b4c2f0834f06b233dc626806316e90d3e3578ff107d60f640798f7f069e1b0412c820b0516396c46c45e1892e02647f8842d15a612441dc85e106b21dac67b88970d0d17862bf8f7f0c9617820c1d01105ea0e14563845d092e02647f883d914760ca43d483eb13d23fbc4d5853117c210b47ea8ad30afa168424883b90a3221ac8178353119a1c343f08927123e21ec5768e710306322a466c6af15be1a2412e827912fe3964052486b8d5e3fc41ec8a3b0f520564148828d15e6092c12c81d91efe0d640ad876b02361a0c1b1870d10d522b60318cf6912f018c12e897f02c917861de80d71efe0d3c645825904163b3c45542f581322e3c04c86af085a2b4c8088531143e0bd426a85b700de143c79985e1046a3f9c75880f3200a1d122f0c06f0b6e1abc148828d15e639a408188fc85eb02643578531175e288c5078a15127210b456990110fa2162c34d845d0f2e241c484887512362bb45cb8feb1ba21094505817f0f520f0c3f087e30bc21c342fe82f50dd21cf41dc8af30b4233e40ec812d038615d42ea817a8bc3194c6db875d0eb6060c1d442f595da14645c382f50bfe14dc07580dd0bbe18ea04cc42d01310c965be822a856f25c415b803c840300840658201064a0d1444b85e109632b5425889ec912f28841c28aca8bc31784674901091033c9471c45e1885a2b4c80887d10a621784437c4d5107701bc2db86c70a1e2db47998495105a08d47588489098a3852416c6c700de16dc146829105be2bcc4bf812d02c517862168ad320221f442988497092617841c28ac717c220847f880c3077a0f641f58a3b13d20ca43a487a507721f6c3f185fd0af23bc467c812d1e4623fc6b48af306b205240a586330512145412a80a48fb7117431c8927123e21ec5cb8c1d0f4f324415886588f4b14642bf88328e9315f42d083b90a3220ca2f0d0110a6224e450a8a0f1446287c5d78feb1ba21a542c58d230c721174505890712121ea46df891b15da2e5c3f087e3184e324438785fd041a0bd41dc85a11de22f041ac89d301ae084411086ed1b022b9a17acb9715da146475e82f489ab284c1c28a8687732ae41c28a1a868b0c941a28200864b08040108971056f0e147034201804210b401e8f2901333f5404c83851365028e7418e81136102667ea89cc807b29044b840218196404415b8021040200f41c889370146097c04c89f70b6e1ad4037828f064a04ac0378fce864b1c8c54a81628133097c1c88937064a026409788010e463a3c68d88ee81330c942c5849704be0e4449b87730f2240445d184911bfe280c34d8d23120e24245768c8b01ae0ee43d48d85066e3be404c897f098f01a40b243b992361f843868e00864b125c1c8893702464042051c021007a0e4449b8201056e404405189f70b6e01bc192812f02c607640f5897f1a7e298c12d8d1b1eb90c9603790110b6e3fa2051c03d0722008450289370ee61e4410082b70196404424b858b0d2a124c3cb890712360c940518ba3025e325c64c8925177614ac40283b906e5028e48d88b7092e404429880a2864b00f43b986950b161e5c483891b116e125c1c887910402008415b80cb202214c42d08ba30147146424680a319961f8408d870d0d4a280c35d8d8f0e9100f61008021056e40443e8842d007a097c40e8f39064a2a1c2db86b500de3db4147812b15e50c9621687d120223ce440e825f092e0c94193cf6d025e049c09584910d5e3dbc625806319510c9624b842d0fa2404440e81238b423e4201ec201056e404401e8f39150e01bc80885b7024604bc7f4412392c63db40b1825b12fd00f61008021056e40443e88531092e124c5cd8a0715962f8c410803d094a2e8c2bf848d064a1ea40518a3b111622ac469882d091a15fc28c896320223be4091897f098d0c962bf853100422f8c5038201056e032c1928ac7091a15fc28c90110fb6222c455886f093614f402680d701da36440b24325840209b419288ab11a620b2192c639091a14641af88df12362c741938d3907f60c9441d884f04a500f60109011056e16845d1848d0a3215f42988be3153e29c45038201007a1e943d380a3111622ac469882d0246126429e853701da13542f04123958e21bc80840a38eae237c09180a290432b2c24b868d0d222b1c077c6fb10b2267c6608483098a142c70a403d8042404415b85a11746123428c857d0a622f8c503820104da032c3ed888b1156234c4168ac710de1264055849b0a7a14dc07784d5007a2084453850490df115c42cc6bb0df6267c332482d8c72117478e8c8a8fb7123428c84970a6222dc48d8ccb0fc2046c38686a5158e))) (q (q (ReplayFast.packedGroup 6 0x92c0a98a9f12c229c429c853d0bbe17743af851d02462024470889f0e1e1f9a0a9c6390422190478f4143865e0dbc1b98e9b019235a437a8e9d07da10a408982e1005300a414440d38d8e2bcc054825b051502a63638af31d2e029201fc02107320e3c01f8aff136100fe57f9011085a00841cc8383202e1e742da857d19120cbc6b9878f137a14645358b571396272424681431916092c4558ba106e500f671d8efa8043404401087f9007a262c4b1803f0132288c56a8ff101521abc06984d50b6e01bc4358ff681a700f401f809900421fe405486af2022288c56a8ce9158e262c7f883d914760ca43e8842d084a0fac0618fd512c610bc218849702f6034c2f08227055240ba069c0990d5e14c45118ad519d22f847f883d914760ca42168fd512c616841dc84910a320564817834d119a034c0a986870c6e1da441a80d510f22cda0a9c153024a3f3a069c71f12fe1abc13b82790cfa056c06981250ede02943e0899a82b31abc1ac81590ed61d9c67b82910d061c5c39787c70be21794006417b94462b5404c8ff112c60d4c1a740a9a02200843fc803d007e02645118ad519d2258c4c587d10a6221bc05480210ff200f4565803f14462b5404c898b1fe20f6451d832907d627a47f79011018610b47ea8963085e10c43e88531092e20842498f9d158e2f843d2874907723404579812310d205ec0c1902f069a14ac67c81290c0a05e406a418386b222b4144417b84960d8c08d816100c609e47f9412388ba18e443b8b970f4e0e9a054c0210ff200f4565803f14462b5404c898b1fe20f6451d832907d627a43e8842d084a3fbc80880c312c610bc218853101e63dfc1a984ff158e2f8441d8a87092620843d287490fb602a41dc40ef9cea296c057c5f10f8d02a64b18c431cea05ec054830504aa0a240a585790aee17f43b287e90f8e1c3468440a992fe02a4096860d038502a64bf8af3014a14546928634807f00843fc803d12c6262c21784310866404421680a909fa00fc05780ef0b6e01bc5ce40ef89fa097c4b18123064d02be12f86af12c638ec6b083731d36052c7b7403f807a10b48088021086610c43fc842f015213f44c587d10a6202bc0788a87007e2b1c35d80ee81e316dc0378b6d02c204bc24a403f80421fe401e8acb0c7210b48088433086210bc0548a070a622f8c27e898b0fa2125c410845d007e124c1a483470cb2234c57c88b701e22e8c2d084a481e3146441e87d50ec102be01e842d2022008421984310ff210bc05484fd131602bc35d8b1f10b21bec27f8039133e08cc1148d611952033c0788b3307e102be06b803d085a4044010843308621fe421780a909fa258c4c58ac7007e2a1c2db806f0d8e143c8068b831ac2088c5ca403f80421fe401e8acb0c7210b48088433086210bc0548a0709fa262c3e88531092e208424980af094a2e8c246803f0afe322c3e98e17115502be31c80210ff200f44c590110afa16845d1848d191622ac45b88df107a1f5c33840a986be262c3e88343032e0f6451d80a904da0e8c438886d109e060c0578fa68307223c55c851904da0cbc5b189e9097e26ac061835f153e29c43e8853115963ed424b88210afe3e4c5638be10c7211740c18359041a37f432c85df0bba235c3fe82990dd6061e38786d6830718e42bf848d01ae3dfc6458b2d03ea22ac12988df05b619c2054c19707b20cbc4b187d1015202bc1ac818305f60be20c1c32f032e02bc1ac8b6312c6060c54385b70d5a143c0c382b70e3e0dbc1708742830727341978b6313d22b1c10c853117c2065c057835907b212fc4d58963092e117434f81831f7e124455c85190afe080415bc26504c625fc122802b02c9060e56389cd0d3e117424b832f16c627a410c853117c2065c05783d9097e26ac2be85a109222ae428c8183040337741b78e9b024e10a4100871f0d1618dc3b186590f8e236c3748b1718d2196c0c485368307168455c857d158e273434f845d065e2d8c4f482190a622f841ac819712c60994131897f048a0024015815b023604ac0528515040218c40c185fd0dd23084768865c840317c42f287c314b614bc70e41838f8e18c4065c7b30c3102be7bf835304c6192c03d40a9865e1f4429880cb01520d647ed80af0b6e1bfc7dd8494815f049c1978359047e08b437d815704d202bc04b80750ba1055e0938ddc815f09a404b82df05da01d43a0862b02b502a637d899f032e0cbc08183531f2a3684335849302ae31242418c990f66142c05780a881972b2c4e6819707b228ec1978b6313d212fc4d580c3153e258453889630fa214c45638be1019618e43498219150e16dc28780a90bfa060c7dd81871572027c28c86190b8a17943d987c70dd2352c46988dd12362c7442f87e906560cb4160870f00fa01fc5734183832e0d4c0c141979a6a17c42f28a5b1cea34ca0c1cf7f065e16dc28780a90fa23a740c1812f0c1a377441c837083070cbc1aa8f7f020616dc28780a90bfa27345b189e9158e0864565869301861f4424a8183065e377474d81490c3217945f941838a1e16dc4b1824b04c20814101897f17e617c42f287c30f8a122452d84ad0dce0134386827514ba1fa2065c32f16c627a456382190d2618e42988be1097e258c22e865911a6236c46f88931a763bdc55c812f18f63e5c42a403da022) (ReplayFast.packedGroup 6 0x2b04437847f018a04fc3e8842d0e9221ac43888778706288a438c5ed12c60cbc4388ecd06b2156411a84850e02142c061836f1d362bcc7a4842890e3043c07d8c5f11fd1bd619786f490d711fc3e8875510d521be23f80c510db0e644e6474988fe1d22435c03f155d11fe57f847e90b30f647e9854d0f9511fe42c847f10d332244e34859873203122d3c7650f621ecc2d3447f88fe03121f7c3ef132511fe23f901a90ab1ec41a7484f9e8e1f3c3d9883d8e02398a23fcaf5027e11fc2df884e8e4f1c9c41e484f8fa22d2c66c883d807e2aa223fc7d108fe00fc1cc89c290731f243e586f3069d20b608780fb11fd1bd659c86f4855309b406287d1071e00fc50387850eaa0cbc5658ebf04be1abc1548133060a40bc14542a984da3afc12f86af02660aa48178e7a9033206445185048fcf0e1c50e44a5885a0e0c25244ff948e3ab223fca6b19123362169c327090a1394169411981ea3f2a062c119018a11fc56a8a2288ff04644c587e7018a281c0dd87d1085a2ee42f685ad1646258c41c847f105a01bc47f84ff0d8e2bcc5f544ff83b239aa23fc8390232262c3f380c5140e06ec3e8842d177217b42d68b23107a11fc47f822909fd20f641c87e70232262c06287d1085a281c0dd8bb90bda16b45918787032e20cc08081050ec61ed447f83f104ae0894354483b84c20dd2416c1051ad911fe23f882c9073046406284fc906717b450b8ae50a4a39d2416c1050ab5208632186a31602199462587fd8072113a3f3c0c50232281c0dd8021155d1f762db806f16da2f4441684948b4f11e42a9411982322c4c2d347db8e023cf23eac327033d1f4e43a88df12360e9c1f483fb1d751e3e0828cae8b4f04642d381bb1e51169e062878f13f9046606285a712d6046460645a7871a25ba08cc96f037600fc76c40c586861e3c3e8842d018a1f4c08c8aaf1446041c3c487d4856f01bc0318ec882331f4c58983430f1e1f4c06287d1085a28643c48bb902323ce44e1411987022862062c3430f1e1f4421682b70fa6046455789cd0502166c2d68755018904663e982b706861e3c2168b130fa2270c1378aeb155a1e1408c42b7865e0d0c3c787d1085a09b43e985a7155e258c0838b6306b23f4c3ed8acb0fba3efc3aa8bb90bda2c8c2ad8c031fb600e415b8f7d1d3610a4177868b0d0a128c24847dd8fa2166c2d687551fb11f6e08387d1085a1e143eacbb90b5a1e1e2f68e1b137639d43e345a78fa609b41a1878f0fa210b43ea8aeb1fb22c4c55687870b4e3f123eac7d1085a1e145758bb88fa70d0c3c7898113162bd44c247a7821e03ec48047a5820608fc1ac44778d2a1a3c54140f181e216dc363900d08ed010e02180410ce91e3e3e8803f0f0a1e243c78a0713161d545658a231ed63efa3c7c03f0fa229ac5b88c8119b11d8642988f68e930f640cb46ff87320e3c4d846df87da29cc37a46d7801a005c40243c398ca12b21dfc3c3079a0efc4b989b513aa08bc1f58bc106ba040c6e9432586623c8c6f48b7d1726231206fc32f07d60c945df40c384f6030a012c0df00491b0611486c088ef01bc23b46838d221a0a31dc5850c7511ae3c5846a877f10b41df44df89be13843e746cf8f1620ca061c25f0185009623080248d830ce45da41bd837a3e6a23bc28108ed1aa619c8f3a8d4b3b1c77146838eee37f233ec78b1f9918ee3c58d70889b113431d465d800e346a235c69108d5196e3b886ce8bc31dcc691421d8eee08722dec0110b7913563c58b2c89631dec7a744a59b92405a241c773204910be3c5883c884b16c470c43e98f1631ba1dfc17f077d0ee619c8f60876f0f846a743a383d23c9a07ec0ff01f90d8e1368f68869f17b4773434984da3d7a1a3c6511b0d0d161f18b92864f139c7eb40a185ca028217dc32f1b510be6034828885eb1d6c29f4177897e0cdc3da83d9076e232c1da8b7d1a823a7408181fd099605dc095894e8553011c09a80a484ab177c03f8190846727fc08d8cca84031c0c75241cd8db6193a0c1c51908ba18e43bb81c30306035c4698fd11b95070e28c8777191622ac0c1c48d116e32e4352417b8afe322a038c13f00e1056600a800d1ad5054e2f88c7e8287180440a410980be0302038c5b51bd601c2033c387143d01564d783e914e608ac1aa835d0666042201fd0110fa210b4010838f07320e741c1803f140e2734511832f00aa2a1c363850f00ce097c60f40678a1e2734363832f0fa2019c1ac8c1f0187096c13b8ed680cf065c1f685310d8e0cbc4b1813f06a6034c03380c30225048e5e9848880cf00dc03340c3812a143c06480cf06e2298c0e08d8b0be217943e187c5002a1dbc36f873a80cf143c3638067201a12bc2ce849480ab00841ce803f073227341c78a070706288c64d89e9065e258c09f90110fa214c42168497018633a40cb8ac717c20ef474a83ed07b226ac51d81cd00aa0d64106902f046a048c12f836f1d363dbc72784288247038c22e858d0fa214c456588210c72009432c812311b6200458b8c8b1571015609f87d10a62015412f814280ab038c22e858d193627a409f87d10a622b2c4108639004a048c0a1402580fa088402a80251aa1048e22e824b02a618e454f896114e2048c45588b51162237c40d8af90fce324432c870f0dda0ae40c9818b0bba05ac573412388ba)) (q (ReplayFast.packedGroup 6 0x26dc4a88a5294c3134400b800d002a113c229855291531db428b8cb906e520be3d48db08ea717fc41744f995fe3a843ce8d55148622a453089750f361adc527857d14d629444db8753149633342468387141a372c6a1811b149a16ac27c8a48915326dc4f88e850b72293237cc6f9115115ae2b5849096431ae458f4a11816e025c2898ed68ea71d4c52186c30f42357c3a9c75314991f766a9817a8ea729845ab8a4f01ae25d457a8a4914221d4c4f88a6b065e29446448a4b0fba3522536c77917560d2a3a9caff1b9226da09ec02d02791b2656a803f085a1f44495839112ba0e144b78971065e29b43648359201e089c3a946c984be0cbc5ff87a706a6192c3648cd4879b06d41e64a6d972629b2588c391007d2b7e292881295ab00844c04ab587c6344c4b74a9b8bce33f220ec32f083929b63d383568ea7149c2be87530bda13fa534c36f197e2a42508ca111d0d29865758a4c88ff0cbc23f8d4894bb00fc55880ef131929061d882e7054528de4db89f1072a294a519c9f1072e25d216cc3ff074e0b643f04a318d5e335a508c975072e402a507c7cf0f961ecc6164a0b8b2a3882092c0090026049412380f302b5252e30385e5162116f612b85bc8ea715f43a9894a93eb0c146f88288910300b444049b98d5e32da09ec13d02c1268e52789d7043226da4cfc71d0d15266e2fb8c0692ff0cbc7904979836204e24aec94f136e25461cf8974929f0e741cd896a929b3f7c52749398e2a28da497c7b71c3923d63dc85d8912f041c2d6816490e307ec0ff836e90df1ae47e3486983d631ac5dc48338f02123434a8674901f0cbc1b7474f89ee23d438944498892112c2b146ff8c22241236fc25f18ed160e114828a8acf087c78741c98e561fc2077c1c901de0e641ce880e879b173c30c4183849a07e2077c13f0ace05fc07180ef07320f3457f86ff106627142c189c50a622d5c492818314d627244de874f13961b7c246817b02362464665483381de2bfc1cc88688dbf0cbc59a8373083e09a4009800b03f6044c6e540ef873a03bc56040f18a262ff2077c3cd073a0e3c503832f12c60e644e680ef0e3a2ffc3578d2a81df0e744b18399139a0f342b380e302fe07242e184a501e2145418c8e751e9603ba36dc5e509a1129654884a481e31b6c24a8acb1572258c298813f0bca03c43038e931796225c5f08ac70fe2108454886e90e061cac39680b513d218b42e084af08ae048c5c28c351162034c57c902713991b6e05786df0c16304c6dc842101de179436d46df9a1610647a246db8a52377c3058c310bb2124c36bcee102e9129e2bd84a7092518563798978815f1c040574567879a0e741c783990392170c36f8aff0dfe1e744c7832f1066358c43883ed0bf217a421087c90dae21bc36d87f10ede159c30a46df940e27344d5832f0dbd209e190832314151b563798c9c8ce706cc211463f8c7e19cc36a8826924f01b425749258d861e6a23fc47f04d123f620c836e919b1bc4322876f0dce14bc00982a291470cbc45148ad84560d52451c22f06a9225e6c585c10c5d03de1f680f6911f170c3e487cb09d2223c56140f7865e232c07b8eb706a9223e2f28ede90ef2f4c3838bde90df13a443787c890e30fb43f98d6309d21f242f4886f8db21b5e26886d690db0fac5bc486b802608143b785cf0a5d20ce1f68d88900f146c29d46d7802a1b5a3eec24b09a91bfe57f86fe8fa705ec48c842e87f72a3c1fd475595e61b143a241838f361a344e289bd14d62d5c65889cb03062722252c7f50fe6183c6ad43fb94c2254441443cd873a0e0c2528a2287970cac14b8c1c877f1ecc00a43258de6201a0e4c39d007d05de5cc8666828715c40b140f18f661794624404b807e00844c0804b13421d544e1819707da3fd2025c021130205dc06287551386012c1de83cb079a0efc19289fc80972aac4e1894d151600fc3be87f90fa210b41c28391143227f41978c9b03923c8c4ef8aa71fea0f6451887a90fba2ab424a804b01e2241c4898a7d123622143e987e307f6073c42681428fbb0cbc75f8cd5024e24323e9c91b11be00fc3fc83fb0fa60fa41958252809700fc3be87f90fa210b41c28391143227f40e48aa70f0e29f42db86c700de17445b68faf00961f723c3c7710d3616143cb4755873600fa3a4c7b11ee51c9e1f68d6307f3366c3e742a9801e001c4804177807e00841f983f9143226041fb8a3102ee065e1c889fc804300fc3be8020818b00fc3be901080e30cbc459403f818a01c443b80711582031403882a9007e17b42d487870a1e065c5b4862d036a21ac062807112c600fc1a980d310d90aa603880c510ee01c45578071018a0e6415489cc8d83291c2a9846d1c5511fe1978d49013e0bac6a38b3480e300fc2d1803f00e216bc3cc86c3007d01c603887d10e4d01c601f85b5176e00fc03880c480f7169c624403f818a11fc435847f158211fc0cb807b07b200fc23f8963018a1f4421683830732288c4e682a9065e1b045578d2915b617b42ca85a680f70f6401f855d08fe258c06287d1085a0e0c1cc8a23139a0aa45578f111a5217b42ca835309fe095c03d8763106500fe3a487d108fe1d54062838307320e3c01f8a23139a281c5578237065e0d6408780fb1c1e23fa435c38f140d1d2623f8749140e0e3c062474988fe) (q (ReplayFast.packedGroup 6 0x250236dc385081101260088007001e012447c802102a6170c3e487cb09d21b6a024c04912122bb449842a987160aa2024c8e5103a10243c180490f2d24c6498892b02a607b4022804702b6035c28c88e5103a10241af809d013614ec2ed893b0fa2165c215844092630e2c204404988120e244988049008a1a345b0493b8b863152472c57d0f2210241af80450022001c023800f07162b4c495895f02c52076049809d01361dcc5b5877112b61dd449b879108120d7c1c58ad3071224ac1f18931020e37e236dc6f30db510de35d824688132074204893b12ae23944b1804700920dd41b98767126e01140088007072e24ac1ca8931086e056c0b1854d0f961f1c1f28439051e0a24330824692bf07b400c48e591ca255e20489370022255c15483970726258c57f893092af24ec0238049103a10241b9876712ae10dc68c495787ce2fc240ec93b12ae1f4440e49578022003c00388f91276012402389570f220dcc1978ca892af0044003800f1192258c49d809d0136024c4ab895f15ea2daa4afc0490022011c57582a901de2504207837491cb2bd44ab443783da255a204c93b000e0bec76342ab87b2165a0d2c0211219054e0088f8e815f005c155407b991629440a980af140a102403d8aad01da26a406b8abf1312322c0d28a5080f701ec505440993122afc21b88e512be2adc5058aad015e2814562821f0ef2322c5288989157e272c6518a8502f6326445a8409062e219c5ee834a93972afc4728ac512be2adc5058aad015e281410f8779191629442ed85f3090626a445a8395079e219c4e5834b062e2f72505cabf0bda26242d68c8b14a207b46478ca3175e2b9450b86f31929257e472895f155a262455f85a1191629440f685ed0c6a282c26e8bf31bc5257e4c48abf0b4202bc5028c8b14a207b4566895f0c66143c2498df31441257e55f8989191629440f6895f0c1a27742214acd91ca2b343e88989157e16843c882ad191629440f6895f185618344ee8c13012e145431a8ed70be217cc6578d250d9532be4a380270111304e0578a05191629444af8c12985702bc5028abf1312322c528895f1856304e54c8a20959b262455f85a1191629444af8acd0b86182c6098c2b151901ee4c4807b157d28861bf8a2091cb322c4728a50993302bc5028395139528e637987c693cf09f41ba415382a6279a204c989191629441de8abf03da02bc502895f088a110462d83090812279c1e28a38834b17cc0d24c2b83d630aa64ac5251bd9322e4c48abf015e28141c88436985b0bbc3944bb78de60d6a0a9cabf176e0f940a98bae976f2afc1f28c6f02a62eda5eec0af140a0c841918c2d14412ede5db87ca931326240578a05072e0e4c5ee4c8380de04bc6298ba518d531fe3d7840f0fe931ee2a5855102c931de2028337076931be1f28f16834b06941f38baf0f95317e63581511749314e2d28cd2861f1114220830f080d31363da83d50f95310e22084450636101a618c3e71a3930b65658a38983f144c04b86c70e863a8c0784c0d862e34c46318c6b1e9a3d9a565c3d51d5523964728b57159523960578a0512be0dfc1ca83971442272c4c483170d76300c2c188e5180f018c75c458384ae160a601c3170df61aec39e8127174a31ac69884430e52330c54c84c5074603c407a817697fb148c2cd855497bf0c8c1d64bab8bee1bec641494b87ca2f9a057cbab129629445ef8acb015e2884589838313112eae4a58a5117be2b2c5d58aac97bf252c52880af070a288203dc5ed0b5a01ea5c0c33517012d3e3d48b4e83e7025c04f81f292970f8c4a54bdd93962bfc5654bb78bca37b25d7c7b30f6237b24a5cabf129631543e787b30f621c046f6494b8be2179472b8dec922b01e40e581928f1b043c1ae40af815e257c1f18abf0f1a2a942058914919b1114220840d18b51e3621f8441060e2452252c3e31195078e1f18d3c815f29445d78aad01de26245db8abf03c60cbc4af87af0f1a125405784a50a2a025c04a81eb129637b468586f30e3236e46238bcb0f921d0430d83eb15e602dc0b288cd0d962f4e081812309591e36097878c977b03cc6784bb7959a29445d78aad004303bc0104baf83c62b2c5288abf175e26242d682810736272a5d7c1e315960e7452845b3865e004c09385b306e1078e5db8aad03c629445d5c0ef13122bac55f41e3976e0cbc5d7835506ae00d43cd879d1756078c0bf811301920dcc13d8d4283c72ebc197835706aa257c4d48dc510e22a640f18aa4976f0cbc5d7835506ae00d459c810711ca2ed60fd8b5116992ebe55f8baf15ea2ab25d7c79d157e16e44c480ef07c629425d5c32f06aa0d5c5be8035029a23945c98d4285f30ce412b82f91ecd2e8e03786b505192e8634d8b9b89f2294a5bbc06f0b3604bc44d8bbb16ee05820bec5d302f900ce01984e709112e660dd83230f522c725c2c6af1dfe2ffa5bcc52b025215da595c445087e07a4203492392461fa43ad8b2a94b31ea41d48c1d02d205ac52c4b6996262da25bace8b1d192dc61f1844496db1aac38e8e6e96d32bac554413d9d92155c004813c96170fa45858f0e9247248c3f44b6387ca2e2a364c6c913112d2e005822d1b412cde19a80fb19d92cce3db8ec10fe504de0a480c9026d11b623a846d1c091c963db8724965b1dd43b88a0292a3) (ReplayFast.packedGroup 6 0x110c5b28d3f014a2fcc097814f04b62acc42182890d761b1c1068abd1dee2a02601c317183e0f944ad8a35064630c44d280ed06862a5403482a9170a2a0461586bb157a18e422e8c0298570c5c54a806905520a441478beb06d60e8c01a8b9516da006260fcaa1087e102c5ee495b87aa2caa444c3170d1a2224540869512b630665b280691529222618b806f1112210c5c28bdd180b2a542214bef8d8e0a3a5d6ca0f164b0dfc50e4a0f881e2fba4fdc0af072a2b024e5ca7b0fe9141e12f8b6a828304ac05240af815e0e3480e40af983e2aa452680af15861b4c60c8b631f5a278c3ce85bb15021e6c3bd845d043e30ac2ed8c4d180a2f2c0a083bd07ce1ba419189a5175a03b457d40af95522d5c5268b25130a02bc540898518da27ea057c0e7157a29343bd845d0b1a27ec13786390d22141c2ed853911622be44e586590dd2083410f835b13c60f941848cab0f920b5c16887b30f6213ac17380ae8a0f1a4431c845d0ef631340a0832318061f3c3e586e90f62324450788dd13c6219c10f850698070ef41f28dcd14d92c9655e877b19022acc6018c4d02820c8c60b8a81107a0ef41f283e713c6269410f80ed164a05ea41ec7cf0f961ecc3d8883c9807300c60b8a8098072af42ed8c2b13c60f94601814119022acc28c877b08ba15fc29b88ab173218e45354c2d878e0d2a615cc811566146410f8c17150215fc3418a6a941f0f945078a6f16f61f2c00c870b077d307e5898c19930a0e4c80e4c13991228025fec10717f93036246878b19963b4464845678ef2159a491c7a907fe1c444914c03861e2cac0eb8a98919b0c546674007800e23325ffc00719052fce0038c5e861f001c1874bf1800e310a5f7c00718192db60038b6c90d3001c434446d800e11b2534c00714d11ff600387fc9657001c5954755800e1d52054c00701512086003882089ff001c27f40d3800e034a5f6c0071d99088e0038222957f001c55f4917800e245a44ac00711291d1e003874697bb001c6354bd1800e3de24b3c00712cd256e003895a95b7001c56d4bcd800e316a5e1c00718312ebe0038bee9747001c5f641d3800e074a5cfc0071d952e760038bc29113001c4444b73800e2e7a49dc0071275047e003811e9683001c5b94af3800e2d0244bc007112d2a960038af29543001c5524a9d800e2a820b9c00702e50cf6003833c9533001c54e444f800e113a22ac00708a9132e00384ca899b001c2664453800e114a260c00709812a560038a989523001c54a4a8d800e2a4220dc007083529ee0038a8c94b3001c53d4313800e0c4a4eec00713b9249e0038c5c880f001c20346b5800e1ad2052c007014920161e48a588d0f3d740978e8a8823001c17d8804834b001c216838312022e3c3e88bb90982132c266841103490e0e003842d08a611541c1839d1d4e0bec01f8e0b119110462d6834f14c1012664b812f0b423e1a022c6c70a26249a008c6af04be1a1a007c72108221fda003c00f000e004400c8045000e00440078049118d2e3e3be803e8cdf19bc6164b858cde307a5b6c66f1805284633790128b6719bc2d949b98cde284203dc9b900f511fe337847e933f267c03d4b6b974601ea5b2cb8500f528c6518807a96c32db403d494d8cde2532497c92f00f52cfe66b807a910319bc44044a78cde129a30ac61500f51b7e36f807a90ef21dc03d4b1b988a01ea581c66f1dad2086410807a96033ba403d41cd8cde073257acebf00f52b965ff807a95a737fc03d4acd9f1a01ea45fc8bf00f52b165c7807a957f3dec03d43638cde0d8a55bcf8b00f52ab67c2807a94d729ac03d4a859d1e01ea528cc4f00f5288666a807a8e8f1d1c03d4a0b995a01ea502c66f1e19272e3378d20935319bc67249899dfe01ea4b3cf6f00f51c8e391807a92c7331c03d495f989601ea4adcf8100f5240e481807a92af19bc79843b9877201ea14ec29d00f5254e748807a9113222403d49418cde385249dcb9d00f524de72d807a92632c0403d492b979a01ea47dce5f00f509be137807a91e72f4403d48e59caa01ea44bcb1b00f51a9e353807a903b36d403d47299b6601ea38fc66f19b51c76664807a8e2f19bc47d426584ca01ea12ec25d00f51a06340807a8cf719ec03d425984b201ea131c26300f5123e247807a8db71c7c03d46798cf201ea365c71700f5192e325807a84bf097c03d46b58cde23ca357c6af00f51ace359807a8d631ad403d46ad8cde1b2a355c6b100f51a8e356807a84d319bc134426b8cde09aa345c68b00f51a26344807a8d0b1a1403d46878d0e01ea33fc71d00f5193e33f807a8c9319bc58146438cde193a2a0c64900f51346321807a892b19bc24a44938cde1ca2204c66f09250aa62a0807a82a71a8c03d409d8d5601ea04dcb3f00f501160228aff12c50126022896308120e1c575892a808f1ec451c40458f2210241af8ad3008a1ec43798ae3008e1022022c011000e003c02280190bca17c42684045808a102404d89670ff225040238c5507c61ecc02487ce8137026c204835f0f222b4a04dc7af0812315402340938de21cea024c70109a101162048045008f0dfc49b404588120e14049809d0136011c5b58153081201140088941055207b444b404788120e1420481530092254c4a080110552011402385a116c9012602486db07c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec3d28a970d1e1b74471892109ea13dc1ca839706fe26fc4be8a15062e283c551895b003228b40f687a908860fcc3f447a5872a26fc35d839706fe0e444be8a15148a0c5c2c18c0716da21fa3c1c31719751c762c284c88dbb13cc27b86708d830e5c35fc39112e91ace009800b0221185e3248da48c270c2c17e80a48bf72f7412d8c85174916fe60c82a88b7701a47b345498d8e3a622a2c33b0a89151e32582591461131e0f484c6869f2f0c21f81e914f50d3636f896700de124216ac11b1c7d072619b88fc819f097c18b8cbf152a2d92057c12b16e9006e22e815c803300640578b57158100660578ac10032293401f86d31586006c5008abd15fe3cb44e389e30432033c4c28c8116261e7460b879b14d62acc554857d1502321c24685190d06220c71285db0bfa07245e540cf803229340778aa9015e2b0400c8a4d1626407c4c24019815e2b0453580af1582006c50080cf19022acc00c8abd07c63acc4e385470bb60d343ce8b130afa16ec55482d5150214644f182190d05033e0578ac10f3a02bc56080cf0d8602bc3cd8ac0819f0d344d28985069e2aa4071857d0a8e176c00d8a01015e2b041f18a810f361a3406786bf0d662af431c877708ba14e44588af919221964374820d0f921d9c1aa40cf803628044c283e3138e033c69e87e6819f26141a780af1582006c50085bf138e15241a68547006a044c06480cf0bf60b5458245fb8f360f8c04d8661094e315c2e58ff90c2e17e60e084408a93006c50083e311961f9a1a7c547003628041f18e57069d0ed61f1835513b200d45828245176a13ea1a6c01b14020f8c1a6884f1ac50d3600d8a0107c60ed2057c01b14020d3452683e30a9202bc1dac5f90bd2398c7f28d32815f15241a68a4d076a006c50083e3015e0b543098a1d119634f455085fb0c8e13ec582871716b1191e60f81d713b917ee1f18d3d119600d42a68b05048a13ec0a48a8485ab3ad41f187030622315c3e4835b0f6617ec27582d51a0e2c5450886da8c2702bc1c489c68a9b054c6204549869a29342a3c01b14020f8c41e4019803628041f18b7d172200642a38ffa876b006c500834d149a0f8c1da87b30f62398c1a78d94876b006c500834d149a0f8c2a487ca869b02bc7cf426b8bb62f3a111c6fb1261031619787a4818719fc3f840af815e383400d8a01018608dc1da854d069a23541a980af024e2bd43bf8bb90f5e3d9c6ee806904ee09ec0ad80bd188e1d1432487010ede14b400a40c3803628041da80af149a400c06183591e4600640628ac304d63d9c5dd82f900d20534111426b815e3832061c01b14020ed4801854d07b202bc3b58767065e0ccc50e80190f06018c5dc89f5018609ac144828d154a1ccc729454d80363acc500454b8d5e1a222a4c7c909d2179c7f243b5815e29341ce898483e7191c70440c38d5e24ac472871d084502be00d8a0107c60d141da8dab02fe151c4c2831716e210fc0f981b3014a02f4057833501920d542a4889501860dca2a4c38b143902be00d8a0107c60d141da85471b5605fc05784fb022623547778d2f04d61aba2a3c01b1402040c80043b5803628041f1835706ba0cd446a40af9672006446a878c803702bc560883113f6293442a801b0f66179c1bf8397072a28744c289c718922af44f1821f0bce1ecc3ba834312aa29945498317141e1f2c3e38bf7076a092456183bd0dd2269451a8547184a234c46e887510ce0d2c06b80e91c362fcc22183f3152a029c6014547862e1abc6158b648a872fe43fa401b815e006c5608397130909263da83d515961014124844106062eba273c34f0d81006e42a89fb106202bc560801b072a271a150c9dd0885047e3d885410d961b9a00dc9e3149a2b040dd801b0542398c23c846d09ca11ec27384dd157a087c5928a810d36115c08f85470c721c545bb88d31566237c24685428a8f1d1c44b81e9199d0bc63fe8ed28543006c150854914390a86526854d0aa2152c2a386dd0f621f2430982b705e231ec0b08bdd087a049c12d82a10ffa0a22309c5470a961914309811f0edd0bc62a3854b0aa20adc63d8bdd087610f412d871b05e11b7637b86d90dba1f1415b80071cd22f745e6840b04b60bc22a6c7b1098a313a2a4c37f1581006e4f18a4d15823114626801b16490e8e35783a28a870c5c61d43a3862e1bcc365873c803715242a68bf30036110c5e6812b13ce056a00dc59b156616c4540854d0afa150c2fb89a5079e0d3c3ba81bb12aa299454983f3081e101454a8ac3146a029c1d183230236049c1b38ab70ede1a5424686370c9a006400d8c0310f222ec471890b0aca19c43eb879698070f2c40245498a860d3c2ab80f5020a00643268c028a871db42a1854918b605940348a9514b1316e3b68bdd03d2102c52c4c4d958231146268c4f9fca1f1a626cac1188a32ca625cbdd02c531163b287b1069e398c2a98559029a03d408284c117762c9242ac9fb149a21544184c438c96300e19c876e96ef2ddc204889a90ab0f943818cdd10aa1f225d6c7af0cfe1abc4444831906229344fdc0af1f7922263f987f10e7a02fc0e0841b05c22a342114831815e2b041cb8830876b0c7c1918a350f6a0f5420283b50492001c75582dd175d20c60578ac1130a27ec4e38aa9062e30c45d6837f143a22246018c631062) (ReplayFast.packedGroup 6 0x1e743d783fb0f4a27e42dc85ab0c3625f45458c5501de29120a2c6070c1e0fec547878b09ea13cc0a28a790b2211b4355874b0e9a20f2236c7af07f61e944fc857d0b021624545897d0bda041c23687c68d571ebc1fd878b09ea13cc2a388e111ce2e5c44e8e250abe2a2c28b875b0b5217b456c87c70aa638b454b459187f61a3434b868f137e1b54552854d8a1e1d122a3c3fb0f4a27e425d84b9096e023c046808b09ee13cc36e86770c72092c4ac8547148a0e6c1ce89bf16be25f22a3c7af07f61e942a389f8828b2a3c0a288bd1122155a2a3c3e318ae1bdc4fd414589e20fec34a8a8f0b0a13cc2a3888b0932115c24e878b09ea15942a6814512f9155e27883fb0d2a16142798547111612743c587a513f212ec25c84b7011e023404584f70dba225433b863712b2382413889be8a9b0fec547878b0f4a27e427a84f30992389428b8a8b020e155a2a3c78b09ea22dc46f885509910fee25d84b9096e023c046808b0a8e29e42a68aa30f5e19fc53587f1153e16442c2860b07f516462a68aa30f5e19fc3f8860b0b21155e2d685568b23151c53c874713f21aac4be8a8f0a9a2a8c5358a9f0f02258c54b869b0f122a2c083859107c629142d685ed106215523c4c4f509e613c447246ab942216443a389f907c60e74522459194d62a7c2a68aa30f5e151c53c84f309e21f243e586e90bb617b4545858b0ee6164454b869b08ba12646ab888d0eb639122c8c5470a9a2a8c3d787cb0bda2b322a6c74713f22844500854d0a8e29e4508869b0ee21df43a389f909ea13dc2c883e307b22914516895b07ee1f94490890b0f2e0e141cd839d0afa28544df828112f916462a38a790a9a284435585910e8e0d544fc46ab8efa1d1c4fc84f7065e0cc41998a15145a1aac69387888b231644508ca6b153d16463a389f90b2228063fc8a4507c625564aa81ed03b607bc4be89dd071610fc54a8a1492ab11145508317142a0e244df45918a8e29e42a6877d041a1d1c4fc84bb097212dc047808d011628044df89551f461e1c355859107120fec19981fb12fa31c450a49558d361dc43be874712aa27e2500c54714f2153434d87710efa08343a389f9044e1aac4aac9071212246c5cb87df1af61d5c3d48655145a1ba41ec87c88d571a6c3b8874713f212ec25c84b7011e023404585e10f2e1e1c545857d07f6148c2f684fe8a9b1d1c4fc84bb097212dc047808d01162564268854d0f661aac11f822d099614b419a876e8d5712ec045808f096e12e4046822312b1153625d808b011e12dc25c808d12b21d1c4fc854d0a8e12ec045808f096e12e4046895912aa12443a389f911f6088c01c822d034a1aac19a852b14a125563a389f912aa15362a68a4492ab23ec0a98b1b0d5711e44ad45478a8e1d1c4fc45478d46151a2d7c60b1a21151e2d789e7148a151c3558a8b0b5224be1ce897d07360e144df828114292226083887f873a25f2355c9e7004229122a3c88913ce29143558a8b01de25f42d78aa301e6040c43f839b0a8e26fa444c9e7148a16bc444832f070a2852444caa30d562a2c500892f15461ebc4f3867f11121c043f8860712a928064f38a4501de25f42d788318eda0e6c1c28359137e285457a8127173d1aae55186ab0b52041c70d85ed179611b62ad86f308d91aae4be89e7148a0e742d7c9e7148a2a7c3558b7f0f3225f42d7883093cf1d1c4fc83e313ce27ec3d989550be236524fdc7cb09d227d62f2895493cf1d1c4fc83e31cad278e4958838938f02944ee86db0e8518fe2db81ed0c69000e001863e92470f2460141c38f16070a466c7851f91212e3c5892285b31ea416c40418082212a273c5a909cd13263c584c88f071b1c3c1482f83d223323c4c789105d26963c48b4e81bf0ab406f492b8b5224aa434c09710d118ce2f68cfe803318cc00c46318c620062317c62f003118b631680188c6b18d400c41eb83d600620f7c1ef003107560ea801883b3076400c41db83b60062302c6050031178e2f180188c4f189c00c41ed83da0062310c621003116562ca80188b43168400c459d8b3a00622dbc5b7003118a631480188c4b189400c462b8c560062286c50d0031145628a80188c47188c00c45118a220062287c50f0031187e30f80188c3b187400c460d8c1a0062307c60f0031182630480188c0f181c00c460b8c160062285c50b003117ae2f580188be317c400c45ef8bde00620f0c1e1003107960f280188be717cc00c461b8c3600622d6c5ad003116e62dc80188b3f167c00c45ab8b5600620f3c1e7003116a62d48018930b1b2c61f49678f8e17b62f680188fbf13d427b87a30f5e1f7c55145e58bca00624adc0211515255600b8015001a21fa498c3d5062e2caa495c7650f621ecc27348fd906225f23a3c92b137e23f454f87a5072e0dfc1c8897d142a29142dfc7470b7d24ae47e8395153d23f647e879a8b6b16d400c48fd8f4a0272472c5191969238e57580188f4b00643d28a9f15d61e9454f897d07262bfc4df48d589ee13cc27886390d22117471148958c721a4436e469989ea13cc278805b0d32127444588b711be157c42ac75b0db9213e1ad8a3a907b1b745a4855e906303bc54547a5872229141bf8a15072e25f41ca89bf0f4a18e454b86371bee1aec5b686fb04521f9e3fe86648f4b1e941c88a448f4b)) (q (ReplayFast.packedGroup 6 0x19a672588208ccf198412087fd0062142c27746618012004c120464789c61bec3b186bb062e205c33245a795a6097c400849089c71bec15087b30f621d8c00a80171ade1ff435d866488f31bec278446f88de0a8411b87b30f6235bc2f88d7688df11bc1f182a108f2138c5be839f071225c2271c3891b45135e6bf851909ae341223cc46f073e11e4620447d83de2a5223cc3e3054208dc37d81a502a61f3c1f187b10c76402434c446f98820f8c15082371fb627345be898b08de0e1c511446f91961c5c0a942a18f661ec43288c9d034a0a8423787b30f621d8c33586670f9e1af42718fb688df0a843b187c1165d0a8633487b5054228ec23c86d3007e1ebc3d987631cee270452989cd0cd6199c23784dd09c6169c1fe8a23072611f44c545a78d560a844e087630f6639dc335846f150e115c2698479068606945f18669139a1b4c55787b514761e8c5f3808b007e294c4b08a7106460f9c1f289ab13d203b410a834b10c2218c43a8e71074e0f2c0b6816b05322b9c03e8057102111e615087b30ec611e43b38b8d05421b4c01f8b9a88f335345978a0685431ebc3d987b10ec61e4423c870905423534605866b0cce11bc35d89b1071227b460584e309ba3cd44b7847d83da191a150c7b30f621d8c32882a1002a005c006844f0b4d0a863a586610e121d8c383866b09ba138c237847d0cce0a846fb8d128cc31d8c6fb8ce285431ebc3d987b10f6a1d943b38785012e02540f482a7054219841b942a18f0a07a404a87670ec6049c22782a104151e163b38a9506de0dc40958127014a0984227474d932a03b450c46478e9a04ac097864685430dac150474d8eca1d9c1b88373081a198674486608cf731c433d80488e97252c384c4790cd21c243a3cf59136d1c2633484791f111aae1de8be68cd31d8c6fb44798ece0d6423c8763034a19a46fb89c28cd31d9c1aa83e308f21d8c36980211bee26da23cc76308f21c1c333866b09c611bc26e86d304da00dc3be87910f5e1ecc3d887b50eca1d9c3b1839b073e0d545df83e312ea3f54079844f0d52098c1308e8909261d0418e809510d219860248647819618c223cc7b30f621d9c3b18015002e0034227866b0f820d520d2c7b30f621d8c3288479034a169e64e866a834b19a43d887b308f21d9438481a50bea15643a3874d0e96169c4d886471f1226da2d3c6ab0cc206942fa85a70f9d1d3611680fb0981169e3a387b10f6611e43b281a50bea15641a9874b1eb21ec43d984790eca06942fa855906a619a41f385a68e971b4c503803f0c8e294a3a3c6b70d5506963d887b308f21c2435586610da6005400b81a511f2191c60583e30bda1f3a384c7b30f621d9401a800d0bea156237bcc01002a005c00681a48d571ec43d984790ec6384a334c7b10f6611e43b186bb1c25191e3d887b308f21d8c3288c9d0cca1aec3d887b30ca2327423c87630cca1adc334813f1756191a334c3430cd1169e2f685a70f621ecc23c87650ec617b42ac8bc50d661c1c33587cf006a0f9412046478f621ecc23c87650ec60d0c37d866b0c8e156466e80350d660902334c7b30f6211e433486b70dee1c242f686aa8e131f0c2d3c5ad0b4d1bde3d8898b15362ad435546698f661ec43b186650cd21c1c38486dd802e38f2355c6fb0f9d1a66465871709f5191e2f889c1072e297a31dc6471541175e39784ba8b33173c2cc45d58baa175c3b745a392da03bc4eb459187c6155e18b843e8a8f076c05244f78a2207bc00c44f5826e0d62273c9270c5912ee30787f68973123c2ce84aa896f08dc80144738a4637821fdc50b0bd618b20a2c51514f502f631780bd0c59022e27b808b153e1e6434684728117279c5228145011617b427a895b1546023e3058db88117279c52281450116182c551895b13ce291427b83fb0f4a24bc4fc408d89ce24ac51c408b89ee279c0a283fb0f4a27e4317862d017a143c20485790362022c2918ba90aaa041c0f8408b89ee18b42878a7907f61dfc4f38a45097612e425b808f011a022c545858b11aa25644ad8e0289ef279c52281450b42165447e44f58be227d2279c59f0f3913c62f887ce88e72a7c1fd87a513f205142d18a7909e613c45ab8c810f3a2d4454b897d0afa2a2c31c845d0eee03bc46a8d57148a1e1437483e30da61f220a2c3fb151e1e944fc814508e629141f184f512aa2a7a27aca8f028a11cc52283fb0f4a27e41f184f512fa16e40f687a100321ce422244f587f61e2c25d84b9096e023c046808b0f3a15f42da85ab14f22a2c34c88d5137e37d44ac447388e62a7c3ce85b90b5623f2239c3fb0f1613d4279847315161dcc07785190b0225f42af88bd116e2244483855714f2143c27b85b70c5a00642f281d90b2113de3cb85470ff22a8a239c5ed09ee18ec355847315461b4c5e585ed0b1218b231dc5ed0c5a1fe455186d30bf32f2c2c4c72d0fe113de2d6887e828b17e40a28aa3151e162452287f908e61aac4ad44738ff20fec3d289f909ea13dc1ec895b145a17b41fb87e5123e18ec5cb8a79125616a43e386e9111211cc2ad8a9708ae18e43b8868f0ca51aae2f683fb0f1613d44f187cb14f218ec3ef4589828a0fec3d2858913f117e60a28aa307f61e944fc803f148a16261f1846d88da1f2c06581b50bf111b62f2861f0bf218620a2c145153e) (ReplayFast.packedGroup 6 0x7640f580a50e42203c4e186d30702286454687f2901f1b1c60d47c3827e1aac524804b1562150c53e850f0b6e006430584950c1e18d42e585f10fbe1b4c22f87190e821c9463287c28e4b0b8439247c397a605923dec10302451aae2a18a7d0a1e16dc0f686350032172c1f185f10f7a1aaa33ec6c7062e2c222a1c5430c2f29241f186118d561ec43d987df09e2117a2a1c399155e150c1c28a188a8719f4553832f092e10244448ab10da6185c1f683d90a861f1c2f2860b1b72205a2a1c7df0f8a184429485d91dc2150a30bc3550f921f7c37986168cfb125c1cc8aaf155618e42c287c3065e2254558889f149236b4207811b101e092c41988e7113a19f42fe8c7e913f1f0c44a8ab1065e0e64557881907360e744e189811ece0c6403481eb0a2a030436984bf1e46022444cc7010be21f1a44ac7c311130e645578889112a0e7452448958f86222409f881907c62a8423e84fa911326040258a4907c618ea3e1c399155e28641c487c31385118611084610cb11f0e50c8399155e0e141c58a490f8626021ccc8e30e12292457f89c30732260243fc41314f62f340f7844490db2a540f7800690ab05ac0b6866889f734f421f844103ce076c27d8bcd160920f636d867f085120c6117825f0d5e0c3414548298e420292410c60f0fe915360ed81ef153229ec21f42d78c1615ca168c3eb168502c616b82d1016206cc2a6481987d61c0c3e487cf0f621ecc40bc5f108bd20563b886550c6e08f23ddc59d0c590f5e1eb87bb17150c4e18987409017076c0f780a4900b1b4c43647e78c0e030a3f2c39d009502ce0598c488fbf1c0461446ab8f921f2c27486f30d551f0e1f18ff48f7b1ec422f47a58a1e12ca3d0c51500311e261f180b316b11c265b487088f0b07b422147098e961c244c0462b8a2a18ac602474b93fa0f8c3cd86c513861d2c21f844516d2260423e87848e971e6c36289c313fa27743c48aa10e9628623c4ca9103ae06c44c08b350f0b0e1c50c474b96d20e1c4c0473f862e0f4a38bc5e50c611c2657f83931385153617380a487a71b1c2a6430f87a60c3c21f81ef080d1bc62f285f10ded1af606a8acc8d57179422f429d89a21b2c7a18c390de21ef4373829d0cc207f43fe46a7825e298a057c095015d198e0f58a628b4f04bc0f681630d0e01ac54a88b289bb143c15044b987c2079c550438d8a1e1a8c2ce848f054212e431a84b319ce39fa150c1ef03b6271a11fc3e114e508f6197876e81271b2c04941a587c60d7206acb5701670a840d286d300920354059822d045228dc10bc02113fa0e344e140d58da60124150823f047228dc7c4803e81671ec43d986d300921bdc37d87b50eca1d9c260821714a602cc353823d136e3d647ea895d024e12fc07980d506e206f40bc423d8092294c37d87b10f661b4c37b86a7054208dc4f8837f0b4e2832059c049042e294c3d887b30da61bdc26086fb05421ebc3b38763016626dc11b89f106fe0e5c5068975024e0dcc1b8827704f619bc33284dd0e7d02ce024821714a63d64150823d00921ec43d986d30dee1bec3d785f10f9e142c1f689410cc613bc04180b30d33025c2498740842f1b4c15081a5007e085c1cd86990d4300844fe4699846e00844e1408b8116248a33dc08b1009000e04580028cd3022c573450d81162062226c08b0899138e0458edc823b022c08e44d3811620a2223c08b088d12f604584bc88df022c44f44278116202a048c08b012109d6045889884e3022c40a421796221b4a024c7b30f6211bc2718049138207a61ca8c0a80b33d6c557404988f2138c2378059140e0d242378059140e0a841f287b10f66138c13686dd0f861ebc3b38049042e225c0f48233812a14342138630809306942378be300b2281c3da8a3b06460a8410683bd07ce26ac55780ed0696218445b87b10f66138c13683e50dba1f0c3d787650ece08cc56e8a870812012455c842f03da17f42858630846711bc02c8a0709c6085e1c9898a80b31ec43d982a108de138c13683e50dba1d8c56b846f07ce069427187b304da0f941ca899313a227f43d787650ece27dc1c48f3513da25bc3348409009227fc24682331172085c36987b10f660a8413683e50dba0e544fb81a513fa1df4350838913da19a43b387650f5e102402489ff091a08cc45e88911092083437d87c313a2162c02c893513e61ed44f784d304ea1d74195832d0ffe229441982711b5d19a615083e50cc21bec3d787b30eca1d9c3b18897012a19a4248812f0cf62a143f346698cc2208213ac9f70f5e1ecc3b28767081209d424689ff009322cc206804884eb022c4fb83e713260f944e881a513fa24d44f987b513de1b4c3be87670466230445e88b710f6224448389230bc21a643ec8e34846710240d289fd13ee162c369877d05420f9433087c30df61ebc3d987650ece08cc33481fb04d108ce04f840b009208cc7a94059814e016417b8a95112e22cc1b78f5313fe092c08d848d04ea3234665466993ee0dcc638811b092219a44ff469987e60ff41b789ec8ccf183431846478a1618d2271c1a508de2f8c3b184e308f2191c4e68ad705420f9433089b10f6a26d4191820d077a06944e183e7131e03b41a58861116e1f0c37d866719c60a840fd81a5138626f42c581bb0df61d9c1cb8ab518e20dcc24889c50236))) (q (q (ReplayFast.packedGroup 6 0x9f45d14937851224be2fd892780d23012491c5950a460b5a490c1eb03b20292485c0ef0a62170c06a804a91fb0ab41f848f383d60292288c511014919ce0cc81f088371fc43fa8a8d08360bbc33948e58c6218bc28785c091ab186431848bf8b52143c31a48a58986142c31881c10c3106862f785ad02022c8c317817d03410c962f283248b2f18cc2cb48958bda156a1a2c5ad112906961f18b7d131e0d14468902b0206069244fc5b71a1d097618386af04ba0a2a181c30317b922260d0802f0345220612c84ca90db26d44b98a27132e0c5c618481992de26c449889f0901326dc3c489c890070f641f18a268f7b01bc2d881648e9f25a4140898e898303ec08784c085cf0c5c436843e859f0c4471b82cf05ce10fa1dbc9ed076e26522b4c25f1e110bd6075846705ea087229ecb7d1aea2b84464450987ce17cc7a34425872a10944e744fb8a1e07842db8634884b0344504839106fe29540e98a2481ef3a6c55240d181a2263407b80ef15621094567848f8b561e72212c0f701a20e744c641258012004c07d84ff0ab216a424240f794aa03dc068812507c615a464d886d09f50f8654a8cef173904961f1812483e7143c584412596722e4c75b878d119103de068898d144a2bfc1c58ace81a3034454480f70afa10945588aff159e160455d81f30b8601bc36384b50a1e048c259800b0072040c2478dcb110103de0688a8901ee22c457c85b7024a01bc57f8acf03e62b242128ab10eee12d422b83e10dd20f4c55285c30f7a39a21f0c6c700de195c329820d0c7215244798317144a0e1452a40f781a22a2403780f708ae0f8425ac6c70a1e12d225fc51d0cd1063e629812f031d0f8606885b71511063e4348a6281ef034454480f70b6e0496037868d03e62b2457f8acf0d1e03fc401812504b231847348165025321a4052412595fe2b3c0f98ac90d1e1a340378b6b051e3adc55280f31cd103fe12e8be481ef0344544806f15fe2b3c07b89ad01fe29541c284bf144903fe6f280ff03e60f8465081df1a3a3adc0928bcc81ef034454480f703e62b242128ab10eee29d44b281290ca6063c6db412981a22a2457f8acf03e62b242128ab10eee234c45b812901ae03cc0818b870a7a232455d85170666170c444876f14aa08141c28c71144904a6037880315fe2b3c0f98425156204a455d85b71112058452a811b070a332c512848b12fe1b1c284412980de2bfc0948ace81ef01bc57f8acf03e62b242128ab10eee03dc29b85390a32035c55d81298b4a05840978129144a0e1440c8a548bc31bb437588d481ef1ba42128ab10bb6170c3e340d195fe2b3c2128ab103e62b2453a896508ba1a6c2c580f712122bb45cb85c301a20fac1f689eb135a10d437486ed0dd62f5c29a44358b161a6c22e87770ca63d040c7c6571b7a1d6c31e801f01ba14dc40485dd0bbe11ba07bc0f71112295207bc80315fe2b3c0f98ac90d36109455885e10b1610b41c28431086a289407b8c9b065e03444d689eb1e460f6451e874f114a227c375818e913f170c564889f0bb61f1c38086f31e2622fc12b8643161e232245fcc7106e62aec08d8c0c914b288412f81571191227e22e84970eee102464888db162e22920c7c5c30b16117424b877714ea259437487c70bb617c42f28f13113e063c20488a58a6e145c28c8c971575063e45a88b110362be40c78c26913f1abc12f8936831f1bb411082b9042221540c7474f8b1611743bb889f114a22fc29b86eb115622c445b88df10921d3a401caff159e1dfc3c0880304be31cc55d474f8b161a6c22e849712ca0e142d08a251576124455f8639091a10bc1f480ab0ce2332c0d682db0e9d14d63bb8aed172e14dc29c851b0a3a03ac29a88d5842219a245fc58b0d3611743bb88a50a6e22c44248af91922194c32b86af0c6e083445f825f070a2892452c5190b422aea44fc5c30b161a6c22e84970eee25942ed85dd0bbe168455d84910f8e1e04374889f11c222e44468385144a2afc31c848d08d630342178d57015619c40d682db0a19227e34d845d0eee2bb45cb8b870ca603ac06e844c850316b4140442583e610940838bed113e16b43ac489f884a3adc2d888958bda2c8a444c3e301a1109606881071b9628942128b3d159e0e141f18a54884b041c5f6900306b20ccc464842500c6372c0f986af081204f62d68555027a059430f8ef083e71aec56284b703e6222406288c8911308dc37d81f30cda220446448199d6e069240bc5b916b5203e2878176832f12ec0cb46178a1e12b20f2c1e5014917a62f48d6289770e0437d84bb15620e045e785f110320e0430b84bb15621f242f2845f0e97191438c86e7169629043f9461789761ebc55844bb87020d0c25d8381149200fc30b839b070a0e744e18a19130208dc35d80c52006305448646178df60e0225dc74b0f1111964ee843909750e6623284d287030e041cc8aaf0c2e0e6c1ce8385138626040258a1915620cbc3558af5025e0d323a8c5e5102d16460ed85438c1a00621c0c38113020e64557839f070226041cc8aaf1386150c3a88a490716286420785908a87270c2a183170ea229222a1c9c30a8629f4363850f0ea20f4c3a18a490db219bc2c847c386322e123a8c38113020e641ce8aae8d570cbc3a84381827e150c53e850f0d5629240258ab10f86) (ReplayFast.packedGroup 6 0x4bc19d828d00de198c629428d846a200412f852b0812168464b4283825e2eec003828311f20cec0ee4283825e018c2d0816083bb16847dd40fd932603f40ee4281851a0a2418c86a50e662a343b387f284f314540604235846a0a040038a4b04f2004c13e8fab062909e60038a4b07220a044ff832f1ece3c8c03481eb177a23aa11ac2350d8a2ae211ac281000e292c1b28f6700d208d41858291045e0a0c4ff423585023d9c13c840307320a047b38095154a01a44758b95024e08d2201c2811ece01a418c8bea873301a404a8aa501b60a421b2c32f13fe001c525828395fe28a213cc28104f2004c19c825704520a0c3524279800e292c13c88eb096e0d944ff427984f227fc0038a4b06cb205c5144315872227fa140c00714962aec09f836513fe0a040038a4b083a041c18a4365800e292c5888aba862b008455343038b4216ba141c06300d20a0c47542fd84b623ca17cc33b1792029420b837085030a04025423581e608d2153c2fd18450a0e19c8f6684fb0ce417c83191ecd09ee31a85f31a4909e6081897e81b70c640f580da846b07ac0ad41418672095c1148d2d0b060b74552830d02560dd420b8f43054d001e003827904fa0a0c0a78926800f001c09785a10281001e003827b03fe2f340f68a0f0337147c3c286190b962a5428a8634800f08d4003833b024e36b413d819b06e908d65f9827b03fe2f3413e800b044a283c3c2862b152a333c2758c310111001e5f9827b03fe2f3413e8007125e036e28a8030800f001c1a18bf304f607fc5e6828f04fa2a7421b400797e6036c47783e3000d036e2be827b0232036c2df877f04fa083411a8239006a27fc5018937023604ac1b28bcd17de27da13dc27d04ee09ec1b58784806300c4499427b8606103c12d8bdd062a058a0efc5f10357179400a40db81b6210c5ee827b03be06ac486833b024e058c6d6831506060dd218ac5a103350c0e181827c8357036c421827d006a24dc09581aa84f709f40fd8ba317d507fe206893c83bf16b44218bdd028239ac0d5cbcd014a0a3c1b58c6281b71b1c06d419d965a244c4848867172e1c5449c8a030596269a06dc27d04f60a1406d819d035600d401881ed0f0a059454a862b199d06ae13e827b050a24340ff822518e2283c0f68785152a074c28a895b105d067619d812710022e941ba8dad17ba066c0b140db833a077c21c831501b6283c46440db823216fc204889b098e1a3413e81f5044a08a41138b2d141e259453a89eb1592282431d83bd035628f406d8425135906ae13e827b1e11036e2df863902321614246877f04fa0834216835f04da0c8c0d5886111a60d2c38a8c251e2a035c06d845b0dd624dc334811b073106ae1918639091a21d446f83e90ce20b6c129884d10fa23c438987ab05320e9c5ef81ab0805131e5078aba862b10e43e881df0b7e102444d827d050a07b42d683151cd6040426384cb0c32147e0f687850f422a52263c1ed04fa0a141128785152a14546928634887309f401a831487331eb428f8846862b07b42d68164833b09f453e81df062a230c11a823903390c5613e8229044e06760ce89f683bf049c07a8936833b16fc08c8a0f15122a0c31c87750812226c53f8a57128a09f413d868d041a3c2451583230f5215140ce81df118607d41128c7d13b60fcc54a83c5014e074c4ce85ad098e035c536834b10c221d45cc8c1d1ce219ec28f8299052a05a41cc41df84fa09ec14280350c76077c1b78a95087616b43c741df84fa1db41b3875917e6110a0cec27d177624dc01a88c282832e94625411995fe046413e819d150e05043c18f74828304640ef819d113e2a1a08cc26d04fa10e48178a071eaa2b1c3bc85bf0c7206745438bff157201bc10689ab028228ec08c8aaf19d614640768937059621845cc8acf081e0c5208cc27d033a2a1c298879f0f0604623cfc19d150e07b43de414188720674543827d0f3e23fc4b180350b623be40a0496384fa10e4202826d205e0674543806f19d60c5449bcba517ba056a3cfc27d033a2a1c3c1c1fb0f0510e60ce8a87024e2e945ee894a85970c8c616419d833a04bc5d2827917ba16840b1419d84fa08342df82cb0236049c0ce857d08722ae45028f55158e17ee1b285ad155d10e62dc819c86cb12346658ed1050f18e43488eda833b0a1c0f6819c850f09f40158069050e2a543cf8d6114b10676165819d152a0c520cec165059604ac5e68127062a0dac14782e70d8a14546078635033a349218ac12b179a1e12165cba517ba09e40b1827d05960dd4181c2770f090b2e2dc827d174a2f7413c815b006a35846d6819b952a0c5413e8ba517ba09e40ad803505ce18ac66782cb0336256a13cc27d04f201a454a837484fb0d941818007126e095c2fd827d02c6056c21c831708862a542d0862b1bde333c01784eb07ca022221cc9630606001c2fd827d02b6058c6628439152a066c315882e92c709f4181800706ca17ec0ad8163198a10e454a855d0c56333c0178a9d12b70224275c4eb1149256635d8a0292ab0f2c33d494b80de16dc0b145fb926e096c2fd49378606001c49b8bcd087224f22fdc12b06d6318c0524303860617ea1b2c3651ece103c631492f952a1e120a0cbdd098e05040af436584fa0c5c14483650f09046608c8aae86db0db44cb427d925e)) (q (ReplayFast.packedGroup 6 0x1b7c5348490810327a44e686af04be007c4c58a0701020e3c52980cf062e0a2c76180db18ea1244569824681b71654357825f062e0b9c40089891d862d9421d88ff06e60f844af885b0ae20062040ca0703761abc12f898b12c22abc5f1805901de294c2b480cf062e28ec5438989051e0a2c7618b65078a0c8c2c68373009a083403983f3081e046c1a580a7159e218443287a910ea246c41f8b1707520e9c0a381a9052a0a6421388cf11ee180c3f484d708d1007e4e6801f04be1abc114401f810227340e0855d092a05045638a050232294c01f8acf044a2a1c00f80db1ece0dcc03483190a2a046c3528161041a15f42fd40db8232294c01f8acf0ece3584031828101b62a341ba87f3025620a2114c11914a600fc5678b191ece2a346b083751d8604ac55242258d8e109200fc24b158e07042ae8a0513d20464529803f159e2584538848d07d223844738aed172e22741128f67063214540b0857d0b5a2abc5f0851908d611740bd8287085e1bb437585371eae007c10885c70cd1089612581c107d223845cb811914a60cbc6b083690066018c114821f050e2aba0a0c6bb045a096c49081410ed60cec6b083691eaa018c653815a828308b412d89210d76050408c8a53007e2b3c7b3822500d20c6428a836b180e1d140608f770dfa0222116c6bb02820464529803f159e15147aa88ff00c60a02112c6bb0232294c01f8acf1ece0dc40348319024e3d541484081939a0894040822d11fe018c11882a7124108b64e680810232294c01f8acf067607ac7b34081844a0464529803f159e08b419d81271ece01a40ad80f30101089608c8a53007e2b3c19c85bb044908b647f822d1efe25fa116c11914a6018c040422580260ce412b8c0f1ecd07763038716837b2cfc33f86a303671244345419f86b206762d6834505f1053619781dc820b0dac17580a518ca0c5207ec32f1f3103d635580f5007e238c56740f582560cbc1b8810501ea041c07e40f58366041407a812b065e04fc1ac81bd02b6057c03285b10042012c116890c820b1aac59840fd804212ea07ac12b012a0cbc00480f301ea056c0af85b700e903d604a8a62810300cc04081eb03b20e4405282a70462096c2de803f01fa34fc54685451191020604080f5007e03f40b185b9159e3d9c5468767104234fa07ec127025602942de82a70462238c47f40f5872200ca040c03301ea0e442dc808104be151460740818b7216dc54385ad155e02542de81c11766020456388ff024e15140ad824b01ae135207ac365024e02542de879d1952020618580808067041401980f5033a0d9207ac105012a00cc30981eb00d203f409f80f5009628240e089fd140615742db89f7033a056c1a68515029a03020cec069012a16f430981eb024e23bc040c08104f100ce08281eb00d2025407e813f01ea012c50481c113fa1464501855d069a2a9428a84950f1618e40608033008a27dc2bf8691091a05840a6815b0236158c60688bd0dd2224461d414d8382035c0a6802f09aa2eec477824b0a8905860f5827a820b03f409f80f5009628247b38a8d0ece1fcc3fa860f105103d62d68161044a052407a85150bda18d207ac2250256058408280f511de095c0e0855d014a067432583b905de240a0cec1c101fa067c0b0810501ea23bc112812b0b7a04042ae83391ece0abc50480a5007e100c2f687f904ae035c2d680071df229641f882e1051208340ce845716a6154a0ceca03033a1e1c5e34225833e058408280f511de0ce42d6836514c6058a0cfc161020a03d4477833903ea03f450189f3038215741af826d009a01bc034814b13ee3d9c54282af141218e4348848d007e1fe459685850f0e233448389110bfe237c4498d390ce2126c388870f08b6094c429846e82c316b40b08069033e029409581d902bd067e0b0806300de16b407e819f047208944778527056d089604f861304b60ce4112829b04160b4c6ed419f80c601bc2d681e10bde057c2ad8327090a067c77c84c318f108e60b080fd00c601bc2d680070bda26ec2ad8ef9090a0fc427287cc82c316b400381611cd2059409381e103d6029411c88ef0b7a17b44dd8ef91cc908e62d68161024e002c11c82f98ffa225211cc5ad1cd205940f580a504b62a9414442298b5a04140b040fd81fa08e403180090ca2256420b841d02560764745815b0b5a00dc11a866d0842175a07ec65101fa049c0958959083903f607e82290ca225640a088ef06761a842d680f50a4e2d9c0af855505f207840ec85e302f1109603785b70f4908a61b285ad0d4103f6504822904ae23bc19d812717aa3d9c03481eb01fa05fc28a8aa51766109404480c0884b19444ac8aa50dfa1d12114ca090ca215144778959067208a473d8f66883b2a9420bc141180e23ba201c25b154a0a3a1ccc045007202a217ec16d02d2134a146c75d0eae0ea211ac9fd004228220e0c28d046a04bc2d082fd1eba31c412d825f06ca298c052894b03821024688436580d20c560f5816285fb08d42d0828d025e0bf4745428d846a04bc459876d0b423d742ba8e8b0c1a07ac69f4283846a16840038235025e2eec14688f90506018c0b1831505fb19740d982fc862b04bc45987230eda102464b428380c6314c14185a5006a04bc18a88b30eda15d40da80d2862b2a442a4428d846a) (q (ReplayFast.packedGroup 6 0x177429b41b388ba162c29c88b51162206c57c8c271922088410886ed057221540c841a183aa07920bec64b04c620740d940db81b629241f3861082030d0c79a8d13131503e61a18eed19f6262a058c1010bee02c40f085ad068a05f43ea8e4881b717dc06d83e701f225d408085ad1c3626ec085cd5d12cd03e606d83e709f20f9c1f689f1072e294a06dc0db168a17dc6ca8d9281b717dc0bf81e71072165c0d087650f621ecc06d8017002a298400685ab11fe245c0868813072e042a06dc5f70f9e137c4a184ed0c6203e40be81a2806b036c4e9803504960dfc4e8424b84a6092a157c32907fa1ea41d48d671349094e01a80db0716274a125c25313ae0f8c01a80db13a625b45be824b071208aa125c25313ae0f8c1ae83550206092a153c62d0c0a023214dc80b0c5e18d43078510850317b426e88be84f7133c68f42798a4616542aa42778e321b9c1d887f284df03bc025425381b6274c1c2803484970ccc80a42398b6e12d2116c34701aa1f22070cc6518a5036e06d80e1045a102c206823881b7038406d83e313a108e640589dd088908c60d880a4845b0384064c43f0882076c4ee405980b2097c35880c881b7036c0704205801e202c31841cd8fd6183c4ee8740833b1edc3fd418b8ce219d416d825281c3275c01a839101c1034e10680d281ef148c293832f173e0d640838c7515b503864eb89d101c2277c01a818b065e041c07b8359044e06720d4c32f0ede17b44b381a915b6073432f855883530cbc00982051699062e1ce896c820b16dc08240e193a2275c07080f7935e0e6c01a40e18b460cbc4eb826d004227ac7628f671e4601a407080f7200609f446240f784560d4c093892102b503865be88ac81b700d41ca839701b626ba04dc47d10e100d64f480e1013600d44f481a901c203dc4d7818b027e0e4c4e88c55070e17cc4e98121865e0ed201ac9e9045a16ac2cf81210352038407b89af031604fc3b387af01aa1ec43e087b30f7e299c1c984e113a20d5c1aa846d006a2c1431881e7022504860d480e101ee26bc0c582310f621ecc533812109e108c60d480e101ee26bc0c587c902430f8c1c989d081c327a40d4818b024203843e483e313a20e4c57f89ae81c327a40d4812106b6275411685ab13be16d44ed818b01aa1ec43d989e51f4a299c31c869109e23bcc1de83e3132227440708aff18ce0c8c53641218dd227a4116859f13c216ac4ef85190b6a276c0d4818b0242274c3cd868d068e279431c8c690b0e035c07189d11d5e2642090c6e913d208b42d589df0b6a276c2cf89e10afa062c0908387181a26bc6fa89e4845b1e744f441d39a6207265b9879a835327a40c5813f0b46123c4ef418b92da238c4f441798bce1ecc2928a16828f179c61e41318bda285a07bc26f13d1036e003896c816307842d685ef0c5d020603e807900530ca44aa401f939a03dc08c89cd005203dc06d801f081e096c018406d859628ea00fc9cd003e020406d80f70052096c018898b00da051c54a406d959e281c12d824b12c229c4563877905ce0ef41f383e507aa26ac4f48a3b01c2087c3d482cb10c219040368a8700b200c2036c0e10ef2087c165886315f22194420886110ea0c8c31c86910ace009411686eb09b221541d68e7105660fcc728818a80b31f0c54a403182f2151c221402981ee036c040801f139a04c45038029155e0164018836f080a28ec1918a9500da32fc56381d3150e18e4348845d135608b41e389e914da2a741f28703041a02c2018c1310052281c00f8059155e273407b80db01020c7c19b8d6114763b0c34681c9150e06a454a80310d7608c211bc3e7088606c44bc81750c0a1762118ca870d1a2b1c31c845d045a33744f4422d878a08a610f8a6c83530cdc51d8d61063e06a47838d2f158e27a4106863908ba0f14536403186ea3584761833b0eda110c0188978839335843638ec28063189c30f85730d8e1022014c131139a03dc06d8081003e262c018836f06760ce46b082f10bda00a20d4c33b1ac23d54697417983de110a018c031140d01b635d86fb10b61d12018c40514760c8c2078a95081a0b9c0f785ed077a0f9c1f289ab13d2038403682890a2a18d406080310b2a256a036c5ed017201b431a8631150e165406589670dd202cc5638779043e2bec2b34161948e37542aa41478d7614543a187450db219ba0a0c375088625e40f781b10012004c123828901a601ca098c9cd01ee04661f182e681f71934372876e81ef007c4c58a53007e03bc1c78acf155e281c197899b01ee072474d81191b9603ec6a4882d02ea148c3d786ff0ede19345178e7517950466529803f159e273400f898b071e281c0778aaf065e020411b902f044e149c3d7876f039a259a07bc9cd003e262c529838f140e0cbc0778aaf007e2b3c12b882d12fe0d641c18131139a007c4c58a5301de2abc1c78a070dea00fc5678081046e40bc1a9852713360cbc3d78fd30ede1924267817917020dac59940db939a0c5c00f898b139a294c077838f155e281c19780f704ae09dc4168dca8053358448e8035005103262068a95179a32f2040c9cd04be007c4c586af010220c41868a07071e294c067828f05163b0c039885b061a0b9c166874481032734357825f01020cbc57a8e9b154a0a2c81780c910021294529803f159e) (ReplayFast.packedGroup 6 0x2ad20a3c3e312de39e41de897b130224a44bb81b3156a261c086c6bb02ed03e607c810d027a1bcc38c8c470e7a02fc30e86250e4a02943fb8799082610840a3410d8f5e1f2c07c810d0f36262a086cbcb0e021bcc4098607041208144ba862d03ba1ebc0618703189203e41c28971021a1fc43fa897b0e422a342d4859d034202d424a8aef095e0cbc7588c35006e0d62104c7010de6204c30387af0b11051e4c5814712e1073e3798bca81f303e43d78bcb0e021bcc39588130c0e1fc207cc5ed027a26040478983039e25ec2bf80f913161adc362809d1b72261c4b589a9091a17f43bb845d041103e60e7897b01f204344b840f9827a1bcc07c8147870a25d207cc791028e315c07c896e839f04f438c86f30a1e1b0c363874113161c944a78975101611945e1413d8bca04f2086c497021a10243d781cf12de08a44c3826708ba26044b389230de61c0456f81a884cf051c4ba81cf12de08a44c387af092e043420482670e061bcc38080351026000430385e50bd2260c3fa82ab1dc214a45fc88f484cf0b445e580350bca17c40008813011e260a114c7af0fa22f3c37d88050bda17942f887c90e96204a0e7c1470d7d067631c845d0451051e0ce8c7f0f5e181c44c8812821b19fc24b87af1762043424886df12b904f62f88812821b1ebc30580c281ef1bcc38086f68047008c52f870100461ed44b980f7171e00fc06a89870ee21fe456a892b12f61a6c3cb83f70f46241c48d87e10e1a1f8c2fe8913110a297c2f6810d006a0f0428587410c620bcc7f1410d95aa2c444b785ed193d008e56a85ed1b322b542f680f7007e1fe45c7842d0ca21dc4011896710721bcc38083bd0dee1494588896f055625cc3d483f7073625ac357810d12f605e434d85950f2e1244483887512360abc3f089710e1a097c344410d95aa17b44b38b1112de10b437987010dee1494011803f0b5213fc621838512e1008e07b8b8f007e1dc43fc868f0f2e24245cb8913110a241c48d88df116e21d431c8ad50bda14c4216897712ce20e437486f30e061c041de8c250ca600d437b80230422115c1c882190a4a31640a3896f021a16a4133885912d225ec4b9883307ee0abc0e782b881ef00fc07b839112dd03de56a85ed076a1b242be803f0f222b543e8842d0e4e02cc4c383b9070a25c409e892b0a1e1f0c07b862d03e21824046413d876a09b43648ad50a6200fc4bd858502790ee62be8635117e142c2398948876b253c01f43b18bda0ebe5ed8034871f27fc55c837f14350dae2d485ed1dc90da63bf8b6e864f143c193403380b6281c1ce896f00b6281c1c28f89006627b21b2c5f517950d362f889850bca3dca1a3cbd900690d16287863e8127203c04941f78f72181c0fb43338c961152193c921003101766c685610a420172187c32907fa3072153c5ed0a46143c15342518bda38843058b27094218b202dca6b00b6123c4fe405b8f361b144d88b571406016c10c830e80b709445ab8a0308ba1ddc471896f0b1a1e6c36289b100b618e43488d59091a304c4ff430f8f220bc4504803f13e200d418888e312de09442c6879b0d8a26c45ab8a0307de038c609830f13fe27bc1c387a9038627b2185ca9d006909464fb85b504a10be63c5848d116e237c6ec842e85e31e7417889f111c61ebc57f896f1d5226c4405838703a627b2178c8e312de03bc2d589fc85cb0c4401a42e38de63ea216dc48d0a32391c33841d7812a075c0df8b7485a72a341b742c785c21fca128cc0913ed07de27b89ca82871ae406a85b7163e143c3e387450e7617942f882e3180224847a18719130a00641638143063a0294212860d0929050e35c8095137218640a1886e834b1b8415182e50d0902ae1368b930155062e1f2803483030e5c1bf8969000e2652055cb3920561e34468409187160dfc4b481a51325010e60e8181075d007640c89ee800312342c286390efe1dc434d80430002088416682d31ab2234c46e8b9700ae00741c288df10be24240c583e90ce21e5c42682db0ff210c447882bb05821b443894043891a161431c877f0ee21a6c02182d30cb2234c46e88db172e0e141cd839d11be217c449890904a63d941f486710f2e07dc40f82510ff210c415e88871e31010e24685850c721dfc34d82190422024402188bd10920e141ce8252812312342c286390ee21a6c47088e7172e224c329849901561bb41ce8505104a3d92021c211043212342c286390efe1dc434d83e90ce20b6c02180ab111a224c5cb89110cb61e5c3fc83850e261d840c5404387d21a6c31c821104320e14246877f0ce20b6c021858503160ae4428844b089202440d684c885a718e43bf87710d3619645cb843312121e1a15bc9670f621ecc37b86d284af27144b5889b138504f62048651070a0e441ce813d04ae099c0e085a11389099e4c08595130504f64d98971143628644f685230b36041c13382b70279095e20482d303820bc44c0898312de148c1978dcb164e1e9c302825701f6204c28585eb0d4a173431a42f1838226044c1896f201e148c59b42d3938a25ac57b89c2859b1dc434d846085731dfc246867105b6010c0c5804110a214840488563035a1c72159c5370a3a146c334425383163d94411885084971bb43758aed0ee21a6c22e8da70a6907961e487a91ce20f2c42a41d58a36))))) (q (q (q (ReplayFast.packedGroup 6 0xd9411740678f5e0ee44b3400f8f3a019c178800f0b722c1a033c8e3001e13e400d80ef091e12ea007c7af001e0c6c4ee8a7b1041003e007806703922bfc4de41c99d520722033cea900ce072636185b5053607dc0f94067801e3aa440581d3142609b400789bd10160dec1ae8bc2801f1ebc00782f10f361e74033872b0fe2186c62a4067801e315c178400f801e2d5c033831b14f61ebc3f987330f35003e24b84f30922003c136821b16c20d3c1c18b130e120e6450d840f03921e121ccc5b91ded0e0e1c1834f092e13cc248800f04da2d8431c869f0436260c4b881d3091e079c384896901da0fda1c1c4f30726003a1a7c4f306f6003e57f8497092227145b0834f1366238c4b5848f03a61c2400785190dd2161a1a7c34f11c625aa1a7c35f1dd5019e03387af1d5200c2033c06701e32bfc4e4406781e2261c207806681e30d3c3c280f1081e272450f837b06bb0f8c17840f194d61b1435a4045812a03c402283991d610d461cb8aff003d08be00b822e800b03b407180eb01ba0e840028872866b154401b8e2686231c1c184c5f117950bee2f28c00854311d42d485ed0aa509ee28e80dd0a7508fe11f8dce8477283450c80ef12e1039623380e5192508be00a800d070624020efc5190c72117417c8fe080ab01543ce85b9091e12ec0ef87d10b86006c07782a083bf015419d843707e901563ce85ab0b7216d417d830909e608ec11781df00aa260c1c389c483bf0c2417d85b50b7208ec19d842106a2077c46183eb0bca17c400641df86120d442dc85ab047e077c13d423b867610841ae835704760cd4115838712010bee3ce8309067613cc2d585b50b720c4450d8a1300aa27641ae823b05f50c46184833b09e6232c202831086130f5c27c42cf80ce261a144c1ed07e101561eb84f9059e0154117c33b045e155c184844510161734175828880ab0d4402a827b0bca17c46b743518f62107213dc33b07d60f7c62a8113078209ec1df42cf8036167c1368311067610841f7833106a20e1c17d802f059d0fbe19d8355041a0fbc25d80d70f361a345358387143e18e41fbc77708ba1f72188c33b08420cbc1fb847f062235221ebc791091e1e742dc8a5c85a3104c801403585a200d2150c2a1006908261048034855b0f5c01a41a5855a06920a0c2ad02810ba61748034886f153401a4313862600d2219c53d006908061008034859f0b3c01a4121855a0482218c2ad0db91096156866088432b8401a441d98de00d220bc2ad1481104e1568b04881b0ab44d14405914600d2201ca770069037e06f803487f32f0401a43f7968200d21facaf300690fc66eb803487df215c01a43eb94de00d21f4ccdd00690f9615688d887c32efc01a43df96f600d21edcb8300690b26164803485870b0c01a4301860200d217fc2ff00690226156808886130c2401a4245855a0912120c2ad0481021e156808681070ab40414085855a021218ec2ad06390a9615682a485470ab41514243855a090a1e2c2ad15dd0f06382803487731c0c01a43b587b600d211dc23b00690b161628034861b0c3401a422f845e00d219dc3df00690c46132880a813b0f8c04e40fb8a5e03ea179c32f1d8903663d98f3e818f0cb40b580d90a42031c460856285a3035461b41c18382271459489b4857328340e089b682171ebc08542a987ea3042150c3eb05a21f2c2f286f884cf143c35c8744848f248432342378a1e16dc2f68107117e18b470d81d90c3108a625d89fc824711c409141cd81de12c429d80e3125a264a007c80b1d52003c31181cc84131c2c1f2831105d2337209ec3eb006903a63e180ce813b21fc2ab40618c0a18ba011c6050a5240642ec862f03b605d200dc0f9131a008c4ba809d04120184492897b027a25bc1ea897306461ea41f3896914d61e742be859f0b56260c4c08e7916ae006c4c3406181f226340118975013a04f44b780610201032e28786a30541018607c898d004625d418b809d0166262c09e896f19f6032c221805900c1032e07c898d004625d418b820907aa027409e8cdd03b607bc21d82671a7e1d9c3b6833b0f8e32cc11b900680c325ec07c898d004625d404e8cdd027a02cc4c5896f19f608a418b8035130e087c3ba820907aa25cc1f38969077a24a44bb86310c6a110c1f98a95081a029c07480cb0ad60aa412f86af12be0184123828a819703e44c6802312ea027409e896f19ba00d40598987043e262c613856713021ba42ca80cb12cd03a619188d311ba21d4433808b01d20d2a133c31703de10ec40583e104b60502114c3170a2a143c3158a95088600c45b2862304b610240a08ef107c1082604e8d9c828f33ec1738d12827b31541f183f8813b03e44c6802312ea17c409e8a5f0de60274571896e813b0274080809d131604f437980f9131a008c4ba831707a6051a04ec209027a1bcc2f689810be625a42f88a5f01f2263401189750f920d6c5b183e312e600d44b78e79013a08a44b587550d8a0c5c04f8b0284531dec10a82cb10c62be43cd8b570d86261c143897a813b02744c242098c4a08243ce898a8413143c0a3c97b027a1bcc36685ed130217cc4b485f114be176c07c898d004625d449489770f920d6c63783bd07c625cc01a896f1cf208240d981470c8a261a104c0f9131a008c4ba813d0de617c452f87c90746) (ReplayFast.packedGroup 6 0x13f404c832f085a257408180f300ca08240b240f38f22026427e842d12ba03d4197839d01e603f42e8812902063eec0fb89c50f020804104c1eb141508061978fbb0922026c434804b014a0d64132875906de1da4177868a82530cbc19988c7150a098c097836f138a12443c0868b133e0bbc09440fd813213f40b28bbd02c6041c0818333118e04bc4e18263092200844cf809a81e71e4404c84fd065e10b44ae80f300ea00ac66f40f38f22026427e842d12ba03d4197809700be03cc07e8fbb024e124419988c704c60dbc4cf8fd3085107de814835881e703cc0a58a85118d0386216895d0f22026427e832f141607ac04b80f500d603840b28bbd02060ccc4638263037907ce4f18e6112cd079e29885e51aee26dc13787e70135078e191832106da26cc1ea863a83af0f3c10f8779069607044328b1703ae001c2db83450b4e176c24189c483af1de41a58865162e14c43c886510686075c3478345071a176c241838e83af1de41a5886315f2219458b8ce3192601bc22b823883a7001c31d89bd077a1a6c0d241c1843e0f3c0e989bd0d360dfc0d289b30eba0c8c1fb81c083a70f3c10f800706fe284c34d81a51262209a0d2c45d0ef20d2c53688650eb62c5c785416f8b1605bc4de800706fe284a0b7c1ed0b0215f41a2850f0032172c33e89c50b4e338a0a3c09b028e0e54328853104de03b40b789b702fe14c41a1837f141a0ae42ae806f0b6e089424a825f0a0e24ec2a28cea82df087c521869b06fe28341ca89b7057215741fb849101e1051e04d80690ca214c4137821f0ef204fc0f085f309f6290c34d845d072a26dc1bf8a0d0572157428c849101e219641fb88d301ae2e6443683dd02de35743e740f18c6e18e400840c983da2dd40b18097016e00c40eb8444815718d47958018813702ac04d40618bca0182055c0c901560dfc50440c981e2273c51280ab1412032400388e314aa0e4456740f1813602ac1ca8a0881a3191437d815304461b2c08f829d0e52069416240ab813603440558b3114a902ae06480ab07c62df47fe40ab813603444e7814714aa02ac0e9839f131902ae06889cf1592086407885c301562a2404d858b08ba051c52a83e30d3a1f2c3e485db0dd2195c46d8b170a72035c2528389144903c60a38a5507c62ac4078898d0b5a3ffa055c1e301562ac20f1c14714aa0f8c44741d3867610ca09ec2010279051e04d80d1166102ae05580c981e22632055c5b1054e08da04dc00f159d024604d80c880d301a44d08091028e264c00789ab07c618cc3e580ab0ece263c617839f12d1024600789ab13320e4404841819246165412884088123264c00789ab070a265403489a1001e26ac1ce839b0e9d01a60488999001e26ac1c28091133200844d6800f135606044c980690736263a034c995012226640778969065e242c79182f31ece24840348bbd0822089c13e4181801e26ac0488391133102460488993028f003c4d583950302263a048c091001e1e22048c00f135602444c981810122264c00789ab072a263a048c0910f6a0f54155835b09d20c92048c00f1356051c0e98969072e264c0a3898f012210b449682e68123051c00780911355074e4c7800f1356001c048c0911329051e00789ab0a620e244ca81d3031604f40f381471325074e136800f1356074c1ca899283a710b449681e3094a18ec0e940038c7224245cb821d15da241c46f890f1b8235e46c1832b049a083c28d8c9309b2190400186ef097a23b20f3c18b06162f7420582ff087d04f61dc83af027a1f2436987b10de2079c144801a83cf079c1dc813d0f921ec436983af001e1bc4104839f1381079e1dc813d0f9208b41d8838112161ec43d986d30ece0ebc0f389b70dee0c3417441e784120fe46b741218c6a18c430285c081e3003c56780f1141203441cf89ce81e3003c5fd40e7861a0f4a06cc553148e1214261850b07f637ec31a409b880e07bc5f840558c561d12007c055124a003c50988e315fe25ec1c389bc801f03c4492805514d618e40078a8911c619440f984f90f221e7457f848f0b3e26f43848a7f1dea1ddc28c8a3b013603644ce81f700b6086c5cc8861059503660f383e70be603640648f47114a056204dc1f309f2123c3848055124a2bfc4de88e312f6038c073809a80ab1e7407881f309f2238c2d5859f0e12048402a823f003629ac0718aff138a26cc0bd89191c9908fe02a812103e613e42d587090b3e15f407888e3001e1e4400d8a6b15fe3bd407189cf138a28ec3d481c280ab04840f984f901e2238c02a801b04da194414d405581e21a7c09081f309f216ac384859f11c6006c535839301c618e402d805504320e1c1fb8a1a824308fc0f984f901e20484471801b07260e1c1db412184da1944471801b0726016c02a84b9024108fe535823f03e613e42d587090b3e15f407888e3001e1e4400d8aff1dea273c4e2898f147612e43d4805b01ce070a11fc1f309f2238c00d8aff131e26cc2f9837d1aee016a078cb5703e613e411f89a701e2238c4c3826d059e0a6e0fb839300b508fe1f380d90daa1f247798748813707cc27c899d07ce016c1c383b703c61294550809b047d07de0bf805511c604820f9c00f07ad075e1ea8d02833707b44ee873903ae0062057c1ed015e27740cd41d38826379a0e4c7d11e6e)) (q (ReplayFast.packedGroup 6 0xe4007850b179618742f28c7f14b60e2c6a240b781f2000462b800f1e0901ee00782050c6a182c2e04045860e3452000c045061201145e58039008a01ec0078a5b180200045d6810a800300e403d8001180208bc00a8017001a113c22880b70c1e18743d7804501860f0c0ac85db12ce117c3058e67001e296c2c0877308aa1a540ef8f73073632a46d08e0901bd030e39082c70e8102de05b85db0f5e030c01c800f00f6296c022896708be1dcc0068017002a114422a844f08a6300411780010fe203cc2b9872101ea0c9c490815900321a540ef87310cca3dca05bc045179501ee02285e51795011600080390f5e1c040818045016e3004303807a820700043d7800f020639d2022c701000200e43d78391070a00cc02281038c0e179403dc62f017a106a022c017001a0054208400180721ebc00780450c16181c30d8c4902061c041dc8d5d1cea005c00680151cce08bc22a84510b6e16b40ac87df000201ec085c39b1add040e022861b179501163d780450c4a17e2000ca5b00023dca07dc7f70e5a2f2a077c38b141901163d780450fe9019e1ec812502e901163d780c30072003c07d809701de02dc31881eb152206840228a4900ce042c0918102808b03e40078a530a62011420c80a3871608ea022c5310f5e030c0518039016e02545748bcb1aba01142ce852908121b5c47a4045812e003c24a85c1008a2542077c0fb012e1ebc061857d0072003c0a5853101de006c2db85a103d62bc431881dd0bb617cc2f880f514b6005c00680150ee61a5422a814f15d20d7c0ef8f730daa05dc35d84111f11053e00a80170f5e10646a2837918160cc415683d9054a3f720a5c0fb0072052c2d681eb0ea218c20a5c039001e052c0e4808e829703ec04b87af018600e40078701077208bc0ee81a10206106409184bb155e04a64fe837f1431048e41c83b31209040e3d78ae9011e20e40c08525035223f207dca8d0072003c08180fb0bca17c452d83851a8903ee3d780fa82071ebc01c80b701f7106c31840b78bca17c460040a380721ebc624831105f500e63d7871900721fc2000c45d0001023e5578197149100e63d786f312ce1c64047800f0c1e040c623874106261c9455280a5016e073c30d85f301f618543738d0d092a1dac3228b330f921ab425683351c4e00e405183590789028e37987af0e3203ec37381030e82183c3928aa50f921dac6868b3313ba108c1ec80a281f71b8c30787190de6040c3a08aa513ba1ebc392831312ce023c26787f30246255c3e48277082e108c009833903fa03ea091c1bd0142098c76a82a282071bcc30e8bca81fb0ef45298a3f127e200c0d98a4e81eb17942f88e6680b7016c50340f388a611442be858105ae23aa01fc03f14a5037e05a90291aca3c0423c81aa816b02d4035c06b01bd038625584b3024639fa06fc3e3136d02e64ee8784816b003c4e64099849610d2035c06b085a25742d0806b085a257404c85ad138502664e2806b0f220264216895d09fa008404d85b7137a1ebc06f80b51392117400080c303ce186c7dc8bca816b026c70183110c3617946dc8d6e80d71e4404c84fd085a257407a832f01c216cc03580b5020e040c4e188c70042026c079809701722714097892102c502e63c8809909fa0cbc216895d01ea03842d980b50206231c08389c30042026c07980d700d61dfc05c89c901fa26f4246812904d6120a094c581115622dc665811b062903f62ae849510dd02e6070855d092a1e4427e842d12ba02d408389c301320cbc07a85b30206231c010809b01e6035c0358651017226f428984ad066a12240f5864681e7029413082d2817318e434785810136070c0bd87a305f222aa05ac79109fa10b44ae809901c216cc035832f1f7605940fb89c5139202d404d80b9137a03cc4e1835904561d64000876508ae24842ad841f0c3e1fd2079c42d12ba1e4404c84fd065e3eec4e280b9137a03842d981f713923bdc22e820d00020f8205cc79109fa02646e58791013202d404d84fd065e10b44ae80e10b663eec24a806b02ca248420f88710ffa185a05ac0e10f2213f404c832f085a25742d981f713923eec4e2839d0fa2012c1ac822b0bda156c22b8001046e26f2035c0e10f22026427e842d12ba03d41ce806b01fa02d4204855d04ae0084181809a816b10b44ae8791013213f403580f3065e337c216895d0f22026427e80f500d603f4079832f118e01d405a80b90252041c0a589c30042026c1b880190fda21aa094c7910132372c27e40fd80ca319413088c681e707ec01588c680d71e4404c84fd065e10b44ae8c7106e60dbc0a581f700d603844e4842d12ba1e4404c84fd065e0dcc0a7814b06de31c44e2877f073a26f4356848d01e6026c16980b9016e1d0c3f7801881e716143fc804b0f0e2fa448388b7115101ae3c8809909fa10b44ae839d00d62a3404d8237009503863c8809909fa10b44ae80f5065e03cc07e80e118ca09940ab836f0666231c177872909521a2a070c0fd0f22026427e842d12ba174419988c7150a098c09780e1020e270c01081bd013503863c884fd01320cbc216895d0ba207dc0b280fd118e098c1b7833301e60e7449080e105de026c394868b0096128c44a40fd8f22026427e842d12ba0cbc1ce80090016040c0fb80fd0136067c02540fd8f22) (ReplayFast.packedGroup 6 0x259c571839513fe16044fb848d00aa046c093812b199614bc05c888306ce0cfc5014055808a1bcc3d88967001e2b8c5f1850900d2007c72b818b01860f54003802d072a00dc4fb89ff126a27cc00080af06be07b409f84c5013603444ee80b90c3218ac02a8a95081618c43a086ad0bb61c3466180c101f2017c084802f02b503e61208da08183029c24685190b021df4034800b03ea0224060804d01f203ac06e8afd0ffe229c41b80fb111622dc70f855f035a38ca07dc49b093a116428240f9891a16043be8483168e22ac458860111be212433b849b093a093c22c850c81a3001c04f809503fe09a4009800b00ea345a01bc00703da142437987b115c6259c000850f0b6e02ac04f812b03fe057c7458c3304d100b60f6800101361df428480690de61ec44b3800f15c62f8c4d889c3136a271407683230b0214640eb89c9189219142ed8483115622d445b8867059608347978da11f2a00b401b89bd05aa056a061c13f1cae062c1ea850900d21bcc3d8896715c6030c06889ed1366286450d80ed104e1cfc2c080e580a6075c50f40d18002026c37987b112ce2b8c0078be3018610b4068837f136200744ff873f0f520ca42c0851900a627dc3678a0281a31bcc3d88ae312ce0dfc4fe409d872a27b2027c6f3023e02844a9401f808a1bcc3d88ae300b6259c0078aaf01da0274027801f139a288c18b83a30e7e0c84543858d003607b44988a3b088a0f1c0c58053033a2b1a029c6f3098a1914086404f8afa05fc37987b115c6016c4b3800f155e09b40728ac7083a19140278457187219ac35c8425150e33ac2c6857f06f6006c55c8a2303da33ca027c6f30f622b8c02d8967001e2abc07680e5083a08545f1835b14760b2c431885d10ca2c5c420886110ea0c8c3e483bd0f8e176c56386450afa258453886cd085a000404d853f0eb6146428d851d1572013c068808b00a60ffc200825509a5034610a87b10de6003c05382f700f2064c15d81c503960a4c00d86e706921c6c3438b9c80a705a443a805b06460854136800f12c229c404583fd07fe0e94511827101a2060c57e404f80fa20440c8819300ae014c027816903a2164c450884481cb1bcc3d88ae300b6259c0078aaf01da06ec4b08a7117c61b34000809b04362edc51d87a906460f1c165886110ca218c43a8b1715f203943ad86390c7a047c14983a7075a0ffc200816d02d603d429f85df030a2154269804f102103d622e846308ce111a072cb990a66196204ec0450de6027442740df8a1e1a8c4c2409d808a1bcc3d88ae300b60f1c04e801b0646259c0078aaf01da25845388be30d9a1f1c20e85db01be2b1c10f834b034a21844328863150e2c5c57c850f01ca3604649827b038e118c2268ab90cd20e342ce829703f219f412689cc81bf0f1c19180ed001e191405b834b10ca2c5c29c845718721aec08040b7801e037a04ec0450de61ec44b3800f155e016c5f180ed013a2b1c20e8645016e0b2c06fc20d042a37dc4e640b78f621bcc3e385db001e219458b85390a76115c28b8519187223ec55c86bb0d7210242d08c970692273204ec0450de61ec44b381ed0d9a02740c582e508890276328805b0646003c55780ed17c62584538821f06960694430886510c62a1c58b8af90a1e16dc1a28d811926176c33e846308ce09ec29d89cd04ea2bf42268519052e07e455c824d0719011600780451cea296c2f884f11de602cc1f483bd07aa0f8c0348ac71476016c10f8323013a07b41a28647150e15f42d68aaf01da069204ec4f107c6016c00d807b801e0e4c08083511dd9011603d8045016e17c42788f5107c6037c04e40f3874e39c414a82fc81bf17c4285800103da191c31885a10c3222940df83710187030c1c489ec818709b467140b7808a030c3b387c907c602da061c00d002e01ec136800f016e0f8c3c4813d048a0d5205bc1e900f502761cf801a80f7011403d83e30f921f3c27887670be617b400680151ade0c5c5b8835703da044a03dc0450002003c03d85f10a1602744d883170e8a1d04357866f09260bb43c2801b1ea20dbc776409d801e01ec2f880b3008a3bcc03484f107aa0fa4285809d139226d46708323016e15f46718101068a16b44e180ed03a502de2f8864703da0e5c00d409d80020c5c3a287410d5e19bc249809f072e02e400d407b9ade302c1cb837f0036001c6a24045808a01ec00d40738d5e0c5c5b880cb101607bc03980fe80f71c041cb839f0716302c6b781190fb501160f68701008a302c1f18aa1088a1f6c18b83891add0116380837f072a1f6c0038d6e807317b42d68a608003003c3d78001008a00e462a807b0c1e181c4ee8e7505c60e5c00d81ed1a620dfc3ed407b80720004102814501f500e60228701000200e400785e51cea01ec07c85e5072e302c04e839f1add01ee02287c5000207b45e14045800200e40078c57008a142c5e5861d0bca31fc52d80b718150116000807b03da003c62b803903ba01142f88a5b1816030c1ca8d6e8187315c605800f14b6001c05bc37f1a890116000804500f61ebc0078c49040a0d1430789dd014a1d043a2867f0fde318c356407b8002315c3d78967001e03e405b80c3008a202c06f820500f6183c4ee83d31e05037e07c80c30002011440581dd18ae00e400785f114b60e5c60540c38002))) (q (q (ReplayFast.packedGroup 6 0x7c4f8813d07da00542ae802d1e46121c277808310d208ca016c00f0b8200d200ac7010002026c37887c70eca1f3c1f6800f007e3d442858a4b002a006c01a802d0c6218342b68aa50e82124c33782ed06ee03ba016c00101361bc43e387650f9e0fb44a08621094e06c401640358a161c04000809b0de2191c31681b5005b2a9434c81f0802b292c14185a116f2191c2bb8fb309e90046000809b001e00fc23b84c50d9a1bcc3d882b7001a1dc4047826f002228fc49f8a430d5a11742c5826d003e27c409e87c70f92176c1de8803125a03f43d480d701c603ac06e801b005a292c15c801505520ca402f83050e36234c46e88db11ae1d0443a885f0a02010c0f2808100a20ac426d402d8f52117431c85190d06384429b82110dda1784455802990aa009e2ff85c8803f000404d800f007e162c22e86390efa005c00e806901da007c3e785db0a7222ac45888df10922be41438f150d82084c09f837f04a6123415c401f81da162c22e83b506fe289c3d483970646006c0ae82b8803b17cc20140118002026c37984c5056e0034007803f08ee10241378a43002226dc7ac895d0de6131415b8001013609bc4db800f007e162c49f8a3f001a1ec4366813d0f8e1f2420685db077a200c49686831faa06cc28c80d7029a292a008c0010136003c01f858b08ba24fc51f86390ee21ec437986cd0efa00441ed87450e760c14386801713e21f1c3e485db077a200c49681b301ae038c00d801505b6292a00ac9210b422f42008c45d0002026c007803f0ee21ec437980150e7a2a9400887c6802f051c36040118a02162c2ed86250c3a00445258519091a3c6a00ac5150a02000404d800f007e162c22e86390f621bcc3be870d0e36388c052848d149618343e38625002315e4096813501de006a006ca4f04de2aaa005c00f00161a340068e7500220c5c39f8745150e142c52d89c10746259c3488053158d0046007800d1cea002c3468001139a004400a8ac70d3e2a1c28782810196037c1c6874514b627742f884f1068a3d4431888a507c6006c0df8f6306fa0dc45114015801a002c346800f0166012443b85ed14b6037c55640118d1a0004007869306c62b1c2878b2104ce0d6c3c480b3006a25046e383bd07ce277451d805b0bb617b461c80b700d20c8c5578be308ae03b41a58865162e14e429f857d0a32164455c400d80161a342168001001e003400a80170d1e1a5c38f80110daa20244e189b10a1e2c8413380b317c625041de83d507ce27742ed8f43187226d4034820d08ae0c8c076834b10ca2c5c5c38539138a15f42c840178016003400a868d001e005c3c48035009221dc35e822301be10c200bc00d0016005c2f8801d0d3a1a6c6b780df13790076346834d1392143c72e4017801a002c00a8001002e1b544e487cf1ea239741f1850f0196037c1c68345140618c47b988a5003618640df837d06e2287a00bc00d001e002c00a80010d3a1a6c6bb89bd1ec6143c06580df071a0d143188d6f114a006c30c81bf0e023d441b8837d13650056346800f0bda02cc00882811cba26f434d89c880231a3c34b89c8801b002c00780110bda02cc00686950d1e1b5439f8a82801b003c00885ed016610b429880db062e002c34683a30502005c3a289670f9e142c3b283e3001a0054530803902220daa00bc701003e3272008c00b003a0e8c0138701193a005c00680150666114434d88c30022089467d807311dd009e00e83a3062e002c346873f0e8a1af42858f73003f1a6c0ac401d862e002c34686950d1e1b5439f87451506142c02981588017011436686f30f62259c2848069003e395c1de83d50316002c00d801d004e1cfc029839712ce1cfc571822913e624d44f789f71406038c5eb81b2804f006c37987b1001e2b8c79a401d8de61ec40078ae307463cd2005c0450a1201a400f8e5707aa000437987b115c607b400e811f0746037c013851500161684014804f005a07b42d0802914a215bc064402d8b42081c7a883410c3a33e2014c687112d002e01380df074600040238625015e009c28a80df0922011c31286f30f62259c08f86cb074607b472b818b0a122b8c05086890e72002c20b87848017004c005811700ea0592013c3a31cae062c37987b115c6037c365811f07aa26143a0830703360a8c2d0817d004e338c1c489b0804f02744d9401d83da01142848069003e395c0c583d5077a1bcc3d88967098a000404d802d0b4200742878591003227743a0871b014a251c0138088803b01a437987b115c6102401b8055003a27b43a68827072a284c2c586f30f622b8c4f680e51365007609f86f30f622b8c2168b0d0712003c5f1837f126a27cc36689b1003a014c19483fd1406117402f88d311ba236c46b887510be0c3c04080b900a2088401481e50a060302028c32907fa0c3c04080b908ba1ea416080510052079405680c18bbe136a028c45d01d620340d980510bbe03ca05cc45d0f520ac437681e501e603ac028880c80bf117431c83290f52162c3be8c27059a324410882b10dda0c3c43c88af106a075425f40558de61ec45718128806f04bc5bc815f1d16045a016c0450a1201a400f8e5703160f5437987b115c6259c0618007005a00dc1ca89fc806f01142848069003e030c01b8e5707aa062c003802d0002026c3be86f30f62) (ReplayFast.packedGroup 6 0x2e54881af036217643b683708007000404d800b000603dc00c85ed056e259c3e7850b0ec61d943da8021005202ec01b8011004e005401683ed15a100b605d87cf098a3d440f8809f035e00bc2ac8b6708f6113c01688fd07ca0c741138259041500be2a784ef059200bc04140158c5a26ec0da8672802300a401080010136002c07b801912ce1ed42f687cf002a00442d680b1124226ec180810711f900de010802901762a44000809b001603dc00c85ed1ea2000c1b7837104ca08c201ac09f03e100a6000809b001603dc00c85ed056e142c7a886350c6216b42ca8619003622940df8371005100b61d78ad08053026c007803f073a03ba010c0010136002c07b80190bda0adc2858003001e00fc3a287410d5e1b6c010895c804f06c409b8279027500862d682468033000404d800f0016004400180190dee1bc42858021097609bc014801b004e1d143a086af0cf21b6c4db89210c6208cc05281bf1bba3f52013c0010136002c00880190dee1bc401084bb04de00a400d87c70ec61f3c1f6813d1ea2142c001800f004e26dc01686db05c20b7c39d868b0d4612440388fd4805b2484119831c804f142c7918319060a020c01384ef0b6e121a014c7cf07da002c7a8850b0006000404d800f007e04fc4ae86af0e8a00b45528667005100b600580010136003c01f813f027a000c05d81f1013e06c418e8af501dd00a600580010136003c01f8003005a2294014402d952200a657280ee804f142c27386468043002c007808f00160044000809b04de27c400c86f70a16003c01f800d000600844db86af002e0f6a010c00b0002026c0078f59007d00663d887c70002026c007800b007e0044001808f04de1ec400687c900321abc4db8f59001626dc3d887c90be601a42ed80010136003c01f800301be290c2c5845d174224fc51f86cb023e04f41ec802105460b743a085010c521894013888d093e01344ae8fa102c9009e2c58aed172e0262010c001001e002c001854103fa080c3548fd48033002c00880010136003c001808f0d96047c01f873d017e0b74161831d005a0f6458082a28023000c00580010136003c05986fb09a2054c2f885ed01261bc2001c0010136003c005803f000602cc2f6801100320e4411a40198df6000404d800f01661bc42f6803f13e21b040a180530e8d004600186fb01aa1f2400580010136003c05986f10c8a17b401f8b4b1c1212ec05a80210de20e24506895d018a16cc26640038002004428780030bda22fc2d4808d0c5a0a9c1e64003806a004428780010136003c005803f097609bc6ae80030dee1bc44a087cf1ea21b1c05a839f003616dc323862d03b207ac30c86a71fa9000e000809b097609bc49f8a3f001a18e4007803f0d1e1dc409e877d0d9a1ec43e387c90bb6200c4968003027e163c0138a4b12ba167407187c9077a1f1c2f985db0a1e000404d83d30d8e2a9439d81a70e1a183407080190916071433888e911c221ec40d8aed03260734403807f00f201f43af81e507fe134a013c0e30f5224fc51f86390ee21df428c81c7115622c458e8af9065a0cac014803902da009a001c01b0006089402284948007006c2db80010136003425d826f00061ec43e4892d10061f1c2ed800f007e04f4287806b006e010c28b804700930e245064047865e05345aa8fa08087006c2db800101361ea425d826f001a18e4007803f0ee21df40238b1d07120c7c50688b318e204141758042808f1dc44558795071214ec50680d7029900de20687a90d9a24fc51f86390ee2125c3be84951496160428c8389141a0cbc168803708ae118c23384ad00ca13340fa864d10aa011c455827b090619a43ff80d70bfe20ac41b83591172247c0fe805d0dce38cc38684010fd1011e28c87a9163a0cb401440378a32160429b8ba7129900a628c87a908c6119c01480f48007000404d87b10f92200c3d4892d0f8e17cc2ed86cd127e28fc31c800f007e1a3c3b8813d0efa00dc00d8047092a292c11285810a3202d43cb8911120e24240018b17172e36fc29b82b505ea03d442a8752808f16dc28780010136003c01f877d008a02d41c48a0d065e0534459818f18e205542a18104808b16dc1e98305154a010e3068326807324fc51f86390d1e1dc44a686530442178201bc3bd0ee21df4071858f0f2e241c489890910ea246c40d8aed031a360429c81cd08c61d7c23782d9122a109a01ac0350de6002c00884c5003f0adc01b80e7003d00de000809b001e00fc016808e806b004428780010136002c37b870112821b1c00a801e805b026c006826f002e27c200fc0010136003c01f808f04de1d1a00ac92b12cd0046000809b001e002c01f840900221bdc37887010f9e005404789670eca007c01a80d90b5a006c016839d01b500b6204800b0002026c00886f70de21c043e7800f002a023c4b38765003e00d43da850b12821ab447e830d0e82124c04b809f005900d62ca82791676191c0cc814902c1007e00580010136004437b8701001e005404789670f6a1d943b1850b12821ab43788f510f9e04f41f6801f0e82124c04b809f005a2ff42ca8034805b002c00080d90b5a07c446a401f850a09fc1f283590416130200ac00f0016000404d80110dee1c0428589410d5a09b43788f510f9e00fc23b84090efa14c4137800d1486)) (q (ReplayFast.packedGroup 6 0xfc0058015073a0062010c0030bca314200cc39713e1005600580010136003c01f80030bca02cc00d80210b9e00542018ca50031005600180210b9e182400d80130016000404d800f007e179405987b3002a143c0558921003e0ee400c8b2303e62e245238415029220ec26540198032026a00fc00b001e000c2f280b30986007a00ac09b001e00fc05987b30029008600d800b0002026c007803f0006179405987b30c5a143c00ac1790029004e00186050a52004c00d812f0b4215d2009c00b0002003c01080130006179430287b30a52176431781950f95004e04d8013007d008609f80030bca18143d985290bb2002c000809b001e00fc3e387cb077223f40b880130c5e02f40f840138b2a0e5c11a89f08017000404d800f007e000c2f280b30f66133c2f482ab0042002c30285290bb2009c19785d50052004c0d78135037201841bb859d0812193a009c32f027e0aac0ba80130266190c57a895c805315ec770813502e9009e2f286050f6614a42ec813f0bd2130c01380610b2a028a013c13f0f9606bc03380a28017008409f80010136003c01f80270052028c19780030f661794010813f005e17f4007802711ca00e40598001013612ec1378a4b0bd201a4071800d0f8e1ba4005803f15ea1a3c31c8c69006900be013800f000617940598001013612ec1378a4b0f6600842f4806901c6003409f800b007e0e2c506832f005e23944ae803915ea1f4c01aca430a1e00d201cc979036e00de29685d8806b0cbc3638af516061f0c01a402f8002000c00785e50166026c01f8021004e003425d826f00521824155800b005e1a343478ba116ca290c41e850f0e8500be00080030f66003c2f280b3013600fc3e386e90042009c00684bb04de292c2e78029065e18242f4806901c6163c005877d099e00bc45c8e251842122c08d80f115ea31a4521850f0d8e1f0c3a1866f1a7d00be5768b9702f620540698a42805304fc4ae4027804204fc00185e50f661f2c3e386e90bd201a409e80010136003c01f80b30986149409280270a1e22fc2d4862d171218241a981f1012e02a405a839b12a1009e04d800f007e009c1ce8a4e804f026c007803f073a026c007803f0ee2124409f89490a4a0ef43be87b3147e200c5258a4317420e2c506832f005220544698b9710ea22dc46f89090f2e0e7c4ae802701e22c2c2468369004a1c443eb87d90e3a0f2c2908040805308342068dcb021e31d4265402784be2d32010c00f0006179405980010036008429285ad17fa08dc06c40218036000c3d985e50f8e1ba42f48069055604f400580010136003c01f80b3001a012c25d8a3f127e008413680291496009c1068211200615245218ba1000a1abc148828b00c62202002c5810c7230342358c6906c20012014c6050a52168467c85d90c5e06bc0ba40278042000c2f287b30f96200c1de87c70dd217a4034813d0016000404d800f007e171452580291486089424a8026805324fc51f8ba10055009e357850f044a01bc3a18681051d0086000809b001e00fc00185e50f661f2c05a869d027a02cc2068803127e28fc1de87c70dd217a4034877d0b8a3f54168832f004e00844348029149600ac2c08a430b6e18b42fe85cf102a234c45b8c210236298a016c299030d00ae28c877108ba162c32b88dd11b6217c58b8b87056a14dc07580dd03120afc14b82990cd100a619786a6804f1a7449f8a3f0ee214042878a4308ba162c32b88dd11b6217c4498b17093e015c13982bd05820a5c14c807f056619a40c4851d1e15008631a86310afa16dc2d085fd0b9e290c525881508ba234c46d88b7162e30842178b87023608f406b815b066600ac6e5400b8002026c007803f0efa000c2f280b30f66002c013813d05561f1c3e586e90e5e1cdc39a86350c6215f42fe86090c0a2a9405a8029003616b42db800d009612ec72e87710432292c521802108ba0e2416f8657141a10a4469832f116e33d41b84029800617943d980270f96002c3e387370c62182455280b50002026c007839f007d009e000809b001e000c2f280b30052009c09f803f14661f9404d4029804e04fc00780030bca000404d803f0016130c15b87370c621824552895c804f002c00780030bca02cc3d9801b004e14942d688bf0261009e00d80010136003c01f80030bca02cc3d98015801a012c4f88a49028e0d1a005c0030bca1ecc3e580bb1522000404d800f007e000c2f280b30f66002c2f48015003607c40d781b1036a1764482876d097609bc1c583711419005600187b30bca002c3e387350e6e1cbc374813d1522000404d800f007e02cc09f8921060a0b7c05a80150c5a17f42e78605004e041c5c44027807e1df4006804b09761dc434e82191496160401080e10916389445c8b97102a3f52010ca4b0a321244521868908ba0f4200ac13f0b5a054402583750091002e54880010136003c01f80030bca02cc005813f1242078418082dd11fa00542d68019801a012c4f881471491005600185e50f66000404d80190776174c00a4019801e00fc059876d067a0cdc523804b002327c41bf8a0c8017000c2f287b30002026c0058011036a005631687370f8d0046007803f01762a940f881991c36085c519400b81762a4400185e50f661884568800b03e202940ca82df0bb20dd4294852d12f1) (q (ReplayFast.packedGroup 5 0x179400583e9001e02cc009800506fe0e5400a8007104e287c0088a18802b01a44e489c303c60042002c0030f6617943e380030bca002c1f487b318aa004c4f783c9001e02cc501834513ee1a6c00685a113fe0024114893513e610b42e280010dd200ac1068219042226c40028317000e0974357878505160a44215825900c618240dc803711dd004e00583d50121004607681d6801b000c2f287b30f96002c1ea800f00061794059800b07d21ecc62a800903da0d14030862f0c12277426186350a2a174c0068069002202942488be30002026c3c2840b05de0bac0098a03045227bc4ff89f713da1ea42c0851906520e24367854b1361004e034837f072a286450f874d02de0702008cbe3158e016c55c8a87155e087c076817b116a111443383d500d900361f381a311120212004c00b001e000c2f280b300120d142d681788013003400580030f66179462a801b001201ec02d400d801e000c2f280b30986165415384728013000400d800b00061ecc5fb85250bca31540078f351dda00242d488bf00b203a40b081db1a7d0026000809b00061ecc2f2800b18aa20e41ea801b072e27bc3d4800f1e6a0c5c4ff80b3140624d44f9800d0f261e547768b2d0efa0ef45fb806912ce1ba41f48179092227dc004862b01e22e94009802510160fcc54a8631014e17f4008865311a621d445b891b01161fa43af870d09921abc5ae4011804a171422b8c59002a195446988750796022c008831f15e90056106821100221abc12f803c80231ea4246884b023a159406388bb005a138a006c00f0006179405987b30016315400d8bf70a4a133c006850f0b5222fc150862d1712032c35981110c8603342cc400d801e000c2f280b30f66002c62a8b2d0002026c3be883907aa0ef44b386e90a4a0fa40bc859500120044483890910ea246c5cb8397140627bc4fb869b126a0abc00689ed07e6004e00187b30bca002c62a800f1e6a0c5c5d2803080230e5c50189f70f0e27fa006c7a90b8a0f2c3f185fd120a059c1d4828d07560cb4329829909c5002e005800d0066000404d800f007e0e44006c00d001e000404d803f00160042006c00f000617940598001013600fc00c87e50002026c00780030bca02cc00c800d002a15f4009800b007e27c45248a4b002e0ee400e87cf003e01a41da85c10922290c076836d08ba1ea4191815d072a2afc4db40178002026c00780030bca02cc00c800d007e002c4f880171491006600a800f0002026c01f800b0b5a006c00c8001013600542d6801b001e0e7401f40098b5a149426181b70012182448240098b5a351c09c800906d5005600780010136) (ReplayFast.packedGroup 4 0x100061ecc2f2800d0f9500060048011001e001400385c10016000404a851503de02aa006c0070026001400d80030f6617940058c55001e003454a8eec80270014004800b0006179400789dd087a1824472400d800e001400d80030f6617940058c5507d2003c0598013101600540068f34802b001400d80030f6617940058c55001e3bb2009c4430015001e002801b00061ecc2f2800b18aa003c77680070006130c2f2800b07d2004c28a80870a521ecc30285d9001e02cc00480110902001462a8115002a0f540b88c770492029414f824300ee00ec0b940158026002c0108737000617943d980070c56008a009c0150016003c00880030bca001429487b30c0a1764003801b18aa3cd435784091dda004c01440158016003c00880030bca0024002812110161ecc00d8c551e6a3bf477640118006179428780110c0a1eea008c0050036000c3d985e5001631540078f351dda143c00280030f6617940058c5507d2003c0598001062e1b1c06780591606003612d8140800f000c2f287b317ea002a002c0030f6617940058bf5001a168400185e500160d143d98c55001e00245f183e9016601a40028ac700b62ae45438aaf043e03b40bd88b50026219c036400580d200342be80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862554 : (runProg 6 (evenMask 217) (s1862554,get4 s1862554 0) p1862554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h120 h122 h123 h126 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862554 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4027 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1569,Z2401⟩,⟨⟨Z285,Z3614,Z285,Z285⟩,⟨Z1006,(R Z4107 u48 48),Z1006,Z1006⟩,Z1759,Z2639⟩,⟨⟨Z479,Z3839,Z479,Z479⟩,(R u120 Z1212 120),Z2011,(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z658,Z3951,Z658,Z658⟩,(R u28 Z1399 28),Z2226,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z4045,Z883,Z883⟩,Z1598,Z2468⟩,⟨⟨(R u71 Z331 71),Z3674,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1062,Z4127,Z1062,Z1062⟩,Z1845,Z2667⟩,⟨⟨Z503,Z3883,Z503,Z503⟩,(R u57 Z1239 57),(R u57 Z2080 57),(R u120 Z2841 120)⟩,⟨⟨Z701,Z3971,Z701,Z701⟩,(R u28 Z1415 28),Z2256,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3456,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z4066,Z911,Z911⟩,(R (R Z1655 u92 92) u128 128),(R u57 Z2503 57)⟩,⟨⟨Z386,Z3724,Z386,Z386⟩,⟨Z1102,(R Z4150 u48 48),Z1102,Z1102⟩,(R u101 Z1890 101),Z2689⟩,⟨⟨Z548,Z3910,Z548,Z548⟩,Z1282,Z2143,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u71 Z751 71),Z3989,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1502,Z2273,(R u126 Z3193 126)⟩⟩,⟨⟨⟨Z179,Z3563,Z179,Z179⟩,⟨Z954,Z4087,Z954,Z954⟩,Z1728,Z2580⟩,⟨⟨Z452,Z3786,Z452,Z452⟩,(R u71 Z1163 71),(R u101 Z1934 101),(R u101 Z2742 101)⟩,⟨⟨(R Z596 u92 92),Z3933,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 Z1349 28),Z2193,(R u57 Z2929 57)⟩,⟨⟨Z797,Z4009,Z797,Z797⟩,Z1538,(R (R Z2353 u48 48) u62 62),Z3233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4033,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1582,Z2412⟩,⟨⟨(R Z298 u69 69),Z3632,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1017 u92 92),Z4113,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1763,(R Z2645 u123 123)⟩,⟨⟨Z483,Z3859,Z483,Z483⟩,Z1219,(R u120 Z2049 120),(R u126 Z2797 126)⟩,⟨⟨Z670,Z3955,Z670,Z670⟩,(R u28 Z1403 28),Z2233,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3384,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z4052,Z894,Z894⟩,Z1603,Z2476⟩,⟨⟨(R u7 Z340 7),Z3696,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1074 u69 69),(R Z4133 u48 48),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z1854,Z2677⟩,⟨⟨Z523,Z3895,Z523,Z523⟩,(R u57 Z1248 57),(R u121 Z2102 121),Z2858⟩,⟨⟨(R u7 Z707 7),Z3975,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1470,Z2260,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3483,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z4070,Z916,Z916⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z415 65),Z3739,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1116,Z4157,Z1116,Z1116⟩,(R u101 Z1896 101),Z2693⟩,⟨⟨Z573,Z3919,Z573,Z573⟩,(R u28 Z1302 28),Z2150,(R u57 Z2915 57)⟩,⟨⟨Z761,Z3993,Z761,Z761⟩,Z1508,Z2299,(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩⟩,⟨⟨⟨Z184,Z3574,Z184,Z184⟩,⟨Z966,Z4091,Z966,Z966⟩,Z1734,(R Z2591 u122 122)⟩,⟨⟨Z457,Z3792,Z457,Z457⟩,(R u71 Z1171 71),(R u101 Z1939 101),Z2753⟩,⟨⟨Z602,Z3939,Z602,Z602⟩,Z1381,Z2200,(R u121 Z2942 121)⟩,⟨⟨Z801,Z4014,Z801,Z801⟩,Z1543,(R u126 Z2365 126),Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3334,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,Z4037,Z871,Z871⟩,Z1588,Z2420⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3656,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1022 u92 92),Z4117,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z1813,Z2650⟩,⟨⟨Z487,Z3863,Z487,Z487⟩,(R u120 Z1223 120),Z2055,Z2824⟩,⟨⟨Z677,Z3961,Z677,Z677⟩,(R u28 Z1407 28),Z2243,Z3052⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z902,Z4056,Z902,Z902⟩,(R u28 Z1619 28),(R Z2485 u128 128)⟩,⟨⟨(R u71 Z362 71),Z3712,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1083,Z4139,Z1083,Z1083⟩,Z1868,Z2681⟩,⟨⟨Z531,Z3900,Z531,Z531⟩,(R u121 Z1268 121),Z2117,(R u120 Z2891 120)⟩,⟨⟨(R u71 Z736 71),Z3981,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1475,Z2264,(R u126 (R u121 Z3136 121) 126)⟩⟩,⟨⟨⟨Z154,Z3505,Z154,Z154⟩,⟨Z930,Z4074,Z930,Z930⟩,(R u101 (R u65 Z1698 65) 101),Z2541⟩,⟨⟨(R u65 Z424 65),Z3763,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1124,(R u101 (R Z1904 u69 69) 101),(R u37 Z2710 37)⟩,⟨⟨Z579,Z3923,Z579,Z579⟩,Z1322,Z2161,(R u57 Z2920 57)⟩,⟨⟨(R Z783 u48 48),Z3999,(R Z783 u48 48),(R Z783 u48 48)⟩,Z1527,(R u101 Z2316 101),Z3211⟩⟩,⟨⟨⟨Z188,Z3585,Z188,Z188⟩,⟨(R u28 Z978 28),Z4097,(R u28 Z978 28),(R u28 Z978 28)⟩,Z1751,Z2615⟩,⟨⟨Z467,Z3821,Z467,Z467⟩,Z1177,(R u37 (R u7 Z1962 7) 37),(R u120 Z2780 120)⟩,⟨⟨Z641,Z3943,Z641,Z641⟩,(R (R Z1390 u92 92) u123 123),Z2214,(R u57 Z2948 57)⟩,⟨⟨Z805,Z4019,Z805,Z805⟩,Z1547,(R u126 Z2369 126),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3338,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z877,Z4041,Z877,Z877⟩,Z1592,Z2434⟩,⟨⟨(R u71 Z322 71),Z3665,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1032,Z4121,Z1032,Z1032⟩,Z1839,Z2657⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,(R u120 Z1227 120),(R u57 Z2067 57),(R u120 Z2834 120)⟩,⟨⟨Z690,Z3965,Z690,Z690⟩,(R u28 Z1411 28),Z2252,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3425,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,Z4060,Z906,Z906⟩,Z1634,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z367 71),Z3718,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1095,Z4144,Z1095,Z1095⟩,(R u37 Z1879 37),(R u120 Z2685 120)⟩,⟨⟨Z541,Z3905,Z541,Z541⟩,(R u121 Z1276 121),Z2139,(R u120 Z2904 120)⟩,⟨⟨(R u71 Z745 71),Z3985,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1498,Z2268,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z160,Z3515,Z160,Z160⟩,⟨Z947,Z4080,Z947,Z947⟩,Z1723,Z2565⟩,⟨⟨Z441,Z3780,Z441,Z441⟩,(R u7 Z1145 7),(R u37 Z1911 37),(R u101 Z2729 101)⟩,⟨⟨Z587,Z3927,Z587,Z587⟩,(R (R Z1338 u92 92) u122 122),(R Z2168 u122 122),(R u57 Z2924 57)⟩,⟨⟨Z791,Z4004,Z791,Z791⟩,(R u126 Z1533 126),Z2325,Z3220⟩⟩,⟨⟨⟨Z261,Z3593,Z261,Z261⟩,⟨Z999,Z4103,Z999,Z999⟩,Z1755,Z2627⟩,⟨⟨Z473,Z3830,Z473,Z473⟩,Z1196,(R u101 (R u71 Z1988 71) 101),(R u126 Z2788 126)⟩,⟨⟨(R Z649 u69 69),Z3947,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u28 Z1395 28),(R Z2221 u123 123),(R u57 Z2955 57)⟩,⟨⟨Z833,Z4023,Z833,Z833⟩,Z1560,(R u126 Z2375 126),Z3271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3322,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4028,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1578,(R Z2404 u48 48)⟩,⟨⟨(R Z294 u69 69),Z3615,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1008,Z4108,Z1008,Z1008⟩,Z1760,(R Z2641 u123 123)⟩,⟨⟨Z480,Z3840,Z480,Z480⟩,Z1213,Z2024,(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨Z659,Z3952,Z659,Z659⟩,(R u28 Z1400 28),Z2227,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,Z4047,Z884,Z884⟩,Z1600,Z2470⟩,⟨⟨(R u71 Z332 71),Z3689,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),Z4130,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1847,(R u120 Z2674 120)⟩,⟨⟨Z514,Z3884,Z514,Z514⟩,(R u57 Z1242 57),(R u121 Z2093 121),Z2843⟩,⟨⟨Z702,Z3972,Z702,Z702⟩,(R u28 Z1418 28),Z2257,Z3105⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3458,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z912,Z4067,Z912,Z912⟩,(R (R Z1657 u92 92) u128 128),(R u121 Z2516 121)⟩,⟨⟨Z387,Z3727,Z387,Z387⟩,⟨Z1104,(R Z4152 u48 48),Z1104,Z1104⟩,(R u101 Z1891 101),(R u120 Z2690 120)⟩,⟨⟨(R u28 Z549 28),Z3914,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1288,Z2144,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z754,Z3990,Z754,Z754⟩,Z1503,Z2275,(R u126 Z3194 126)⟩⟩,⟨⟨⟨Z181,Z3568,Z181,Z181⟩,⟨Z958,Z4088,Z958,Z958⟩,Z1729,Z2583⟩,⟨⟨Z453,Z3787,Z453,Z453⟩,(R u71 Z1165 71),(R u101 Z1936 101),(R u101 Z2745 101)⟩,⟨⟨(R Z597 u92 92),Z3934,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1367,Z2194,(R u121 Z2939 121)⟩,⟨⟨Z798,(R Z4010 u48 48),Z798,Z798⟩,(R u126 Z1539 126),Z2356,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z4034,Z859,Z859⟩,Z1584,Z2414⟩,⟨⟨(R u7 Z306 7),Z3652,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1018 u92 92),Z4114,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z1765,(R Z2646 u123 123)⟩,⟨⟨Z484,Z3860,Z484,Z484⟩,Z1220,(R u120 Z2051 120),(R u126 Z2799 126)⟩,⟨⟨Z673,Z3957,Z673,Z673⟩,(R u28 Z1404 28),Z2237,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,Z4053,Z895,Z895⟩,Z1605,Z2479⟩,⟨⟨(R u7 Z341 7),Z3707,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1075 u69 69),Z4134,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1865,(R u120 Z2678 120)⟩,⟨⟨Z525,Z3896,Z525,Z525⟩,(R u57 Z1253 57),(R u121 Z2106 121),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z719 7),Z3977,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1471,Z2261,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z4071,Z917,Z917⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z418 65),Z3746,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1119,Z4159,Z1119,Z1119⟩,(R u101 Z1898 101),Z2697⟩,⟨⟨Z574,Z3920,Z574,Z574⟩,Z1313,Z2154,(R u57 Z2916 57)⟩,⟨⟨Z769,Z3994,Z769,Z769⟩,Z1512,(R u101 Z2304 101),(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩⟩,⟨⟨⟨Z185,Z3575,Z185,Z185⟩,⟨Z969,Z4092,Z969,Z969⟩,Z1735,(R Z2592 u122 122)⟩,⟨⟨Z458,Z3805,Z458,Z458⟩,(R u71 Z1172 71),(R u101 Z1940 101),Z2760⟩,⟨⟨Z605,Z3940,Z605,Z605⟩,Z1384,Z2201,(R u121 Z2943 121)⟩,⟨⟨Z802,Z4016,Z802,Z802⟩,(R u126 Z1544 126),Z2366,Z3251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4038,Z873,Z873⟩,Z1589,Z2427⟩,⟨⟨(R u71 Z319 71),Z3658,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R Z4118 u48 48),Z1023,Z1023⟩,Z1814,Z2651⟩,⟨⟨Z488,Z3864,Z488,Z488⟩,(R u120 Z1224 120),(R u120 Z2056 120),(R Z2829 u56 56)⟩,⟨⟨Z678,Z3962,Z678,Z678⟩,(R u28 Z1408 28),(R Z2248 u48 48),(R u28 Z3070 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3394,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z903,Z4057,Z903,Z903⟩,(R u28 Z1624 28),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z363 71),Z3713,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1086,(R Z4140 u48 48),Z1086,Z1086⟩,Z1869,Z2682⟩,⟨⟨Z535,Z3902,Z535,Z535⟩,(R u121 Z1270 121),Z2119,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z739 71),Z3982,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1476,Z2265,(R u126 (R u121 Z3137 121) 126)⟩⟩,⟨⟨⟨Z155,Z3506,Z155,Z155⟩,⟨Z938,Z4076,Z938,Z938⟩,(R u101 (R u65 Z1703 65) 101),Z2562⟩,⟨⟨(R u65 Z428 65),Z3775,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1125,Z1905,(R u37 Z2712 37)⟩,⟨⟨Z581,Z3924,Z581,Z581⟩,Z1331,(R Z2164 u122 122),(R u57 Z2921 57)⟩,⟨⟨Z787,Z4000,Z787,Z787⟩,Z1528,(R u101 Z2317 101),Z3213⟩⟩,⟨⟨⟨Z189,Z3586,Z189,Z189⟩,⟨(R u28 Z987 28),Z4098,(R u28 Z987 28),(R u28 Z987 28)⟩,Z1752,Z2616⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,Z1182,(R u37 (R u7 Z1971 7) 37),(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨Z644,Z3944,Z644,Z644⟩,(R (R Z1391 u92 92) u123 123),(R Z2217 u123 123),(R u57 Z2949 57)⟩,⟨⟨Z806,Z4020,Z806,Z806⟩,Z1553,(R u126 Z2371 126),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨Z879,Z4042,Z879,Z879⟩,Z1594,Z2462⟩,⟨⟨(R u71 Z327 71),Z3666,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1050,Z4122,Z1050,Z1050⟩,Z1842,Z2661⟩,⟨⟨Z493,Z3880,Z493,Z493⟩,(R u120 Z1228 120),(R u57 Z2070 57),(R u120 Z2836 120)⟩,⟨⟨Z695,Z3967,Z695,Z695⟩,(R u28 Z1412 28),Z2253,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨Z87,Z3427,Z87,Z87⟩,⟨Z907,Z4062,Z907,Z907⟩,Z1635,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z368 71),Z3719,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1097,Z4146,Z1097,Z1097⟩,(R u37 Z1880 37),(R u120 Z2686 120)⟩,⟨⟨Z544,Z3906,Z544,Z544⟩,(R u121 Z1277 121),Z2140,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z746 71),Z3986,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1499,Z2269,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z161,Z3530,Z161,Z161⟩,⟨Z948,Z4083,Z948,Z948⟩,Z1724,Z2566⟩,⟨⟨Z446,Z3782,Z446,Z446⟩,(R u7 Z1148 7),Z1931,(R u101 Z2732 101)⟩,⟨⟨(R Z593 u92 92),Z3928,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1339 u122 122),(R Z2169 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z794,Z4005,Z794,Z794⟩,(R u126 Z1535 126),Z2329,Z3225⟩⟩,⟨⟨⟨Z262,Z3596,Z262,Z262⟩,⟨Z1000,Z4104,Z1000,Z1000⟩,Z1756,Z2630⟩,⟨⟨Z476,Z3833,Z476,Z476⟩,Z1199,(R u101 (R u71 Z1997 71) 101),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R Z650 u69 69),Z3948,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u28 Z1396 28),(R Z2222 u123 123),(R u57 Z2956 57)⟩,⟨⟨(R u65 Z840 65),Z4024,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1562,Z2377,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3324,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z853 65),Z4029,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1580,Z2409⟩,⟨⟨(R Z296 u69 69),Z3619,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1009,Z4109,Z1009,Z1009⟩,Z1761,(R Z2642 u123 123)⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,(R u120 Z1215 120),(R (R Z2035 u48 48) u56 56),(R u120 Z2795 120)⟩,⟨⟨Z661,(R Z3953 u48 48),Z661,Z661⟩,(R u28 Z1401 28),Z2231,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z61,Z3359,Z61,Z61⟩,⟨Z891,Z4049,Z891,Z891⟩,Z1601,Z2472⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3690,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1072 u69 69),Z4131,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1851,Z2675⟩,⟨⟨Z520,Z3885,Z520,Z520⟩,(R u57 Z1244 57),(R u121 Z2096 121),Z2847⟩,⟨⟨Z704,(R Z3973 u48 48),Z704,Z704⟩,Z1461,Z2258,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3471,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z4068,Z913,Z913⟩,(R (R Z1658 u92 92) u128 128),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z389 1),Z3733,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1107,Z4153,Z1107,Z1107⟩,(R u101 Z1892 101),(R u120 Z2691 120)⟩,⟨⟨(R u28 Z554 28),Z3915,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u28 Z1290 28),Z2147,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z758,Z3991,Z758,Z758⟩,Z1505,Z2276,(R u126 Z3204 126)⟩⟩,⟨⟨⟨Z182,Z3569,Z182,Z182⟩,⟨Z961,(R Z4089 u48 48),Z961,Z961⟩,Z1731,(R Z2588 u122 122)⟩,⟨⟨Z455,Z3789,Z455,Z455⟩,(R u71 Z1167 71),(R u101 Z1937 101),(R u101 Z2746 101)⟩,⟨⟨(R Z598 u92 92),Z3937,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1378,Z2195,(R u121 Z2940 121)⟩,⟨⟨Z799,Z4011,Z799,Z799⟩,(R u126 Z1541 126),(R u126 Z2358 126),Z3235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3330,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z4035,Z864,Z864⟩,Z1585,Z2415⟩,⟨⟨(R u7 Z315 7),Z3653,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1020 u92 92),Z4115,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1773,Z2647⟩,⟨⟨Z485,Z3861,Z485,Z485⟩,(R u120 Z1221 120),Z2052,Z2806⟩,⟨⟨Z675,Z3959,Z675,Z675⟩,(R u28 Z1405 28),Z2238,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3386,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z4054,Z899,Z899⟩,Z1606,(R Z2482 u128 128)⟩,⟨⟨(R u7 Z344 7),Z3708,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1076,Z4135,Z1076,Z1076⟩,Z1866,(R u120 Z2679 120)⟩,⟨⟨Z526,Z3898,Z526,Z526⟩,(R u57 Z1254 57),(R u121 Z2109 121),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z723 7),Z3979,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1472,Z2262,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨Z921,(R Z4072 u48 48),Z921,Z921⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z421 65),Z3756,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1120,Z4161,Z1120,Z1120⟩,(R u101 Z1899 101),Z2700⟩,⟨⟨Z576,Z3921,Z576,Z576⟩,Z1319,Z2156,(R u57 Z2917 57)⟩,⟨⟨Z770,Z3996,Z770,Z770⟩,Z1514,(R u101 Z2311 101),(R u126 (R Z3209 u122 122) 126)⟩⟩,⟨⟨⟨Z186,Z3581,Z186,Z186⟩,⟨Z970,Z4093,Z970,Z970⟩,Z1749,(R Z2593 u122 122)⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,(R u71 Z1174 71),(R u101 Z1941 101),Z2772⟩,⟨⟨Z609,Z3941,Z609,Z609⟩,(R Z1388 u92 92),Z2203,(R u121 Z2944 121)⟩,⟨⟨Z803,Z4017,Z803,Z803⟩,(R u126 Z1545 126),(R u126 Z2367 126),Z3253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3336,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4039,Z875,Z875⟩,Z1590,Z2430⟩,⟨⟨(R u71 Z320 71),Z3661,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1025,(R Z4119 u48 48),Z1025,Z1025⟩,Z1817,Z2655⟩,⟨⟨Z489,Z3866,Z489,Z489⟩,Z1225,(R u120 Z2057 120),(R Z2830 u56 56)⟩,⟨⟨Z681,Z3963,Z681,Z681⟩,(R u28 Z1409 28),Z2250,(R u28 Z3071 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3410,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z904,(R Z4058 u48 48),Z904,Z904⟩,(R u28 Z1625 28),(R Z2487 u128 128)⟩,⟨⟨(R u71 Z365 71),Z3715,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1089,Z4141,Z1089,Z1089⟩,Z1870,Z2683⟩,⟨⟨Z538,Z3903,Z538,Z538⟩,(R u121 Z1271 121),Z2126,(R u120 Z2898 120)⟩,⟨⟨(R u71 Z740 71),Z3983,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1495,Z2266,(R u126 (R u121 Z3138 121) 126)⟩⟩,⟨⟨⟨Z156,Z3508,Z156,Z156⟩,⟨Z944,Z4078,Z944,Z944⟩,(R u101 (R u65 Z1704 65) 101),Z2563⟩,⟨⟨Z436,Z3776,Z436,Z436⟩,Z1126,(R u37 Z1907 37),(R u37 Z2716 37)⟩,⟨⟨Z583,(R Z3925 u48 48),Z583,Z583⟩,(R (R Z1336 u92 92) u122 122),(R Z2166 u122 122),(R u57 Z2922 57)⟩,⟨⟨Z788,Z4001,Z788,Z788⟩,(R u126 Z1530 126),(R u101 Z2320 101),Z3214⟩⟩,⟨⟨⟨Z190,Z3589,Z190,Z190⟩,⟨Z993,Z4101,Z993,Z993⟩,Z1753,Z2618⟩,⟨⟨Z470,Z3824,Z470,Z470⟩,Z1193,(R u37 (R u7 Z1973 7) 37),(R u120 Z2783 120)⟩,⟨⟨(R Z646 u69 69),Z3945,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1392 u92 92) u123 123),(R Z2219 u123 123),(R u57 Z2950 57)⟩,⟨⟨Z811,Z4021,Z811,Z811⟩,Z1554,(R u126 Z2372 126),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3341,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z880,(R Z4043 u48 48),Z880,Z880⟩,Z1595,Z2463⟩,⟨⟨(R u71 Z328 71),Z3668,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1058,Z4123,Z1058,Z1058⟩,Z1843,Z2662⟩,⟨⟨Z497,Z3881,Z497,Z497⟩,Z1229,(R u57 Z2074 57),(R u120 Z2837 120)⟩,⟨⟨Z697,Z3968,Z697,Z697⟩,(R u28 Z1413 28),Z2254,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3433,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,Z4064,Z908,Z908⟩,Z1646,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z369 71),Z3721,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1098,(R Z4147 u48 48),Z1098,Z1098⟩,(R u37 (R Z1888 u5 5) 37),Z2687⟩,⟨⟨Z545,Z3908,Z545,Z545⟩,(R u121 Z1279 121),Z2141,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z748 71),Z3987,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1500,Z2270,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z162,Z3531,Z162,Z162⟩,⟨Z950,Z4084,Z950,Z950⟩,Z1726,Z2567⟩,⟨⟨Z447,Z3783,Z447,Z447⟩,(R u71 Z1158 71),(R u101 Z1932 101),(R u101 Z2736 101)⟩,⟨⟨Z594,Z3929,Z594,Z594⟩,(R (R Z1340 u92 92) u122 122),Z2170,(R u57 Z2927 57)⟩,⟨⟨Z795,Z4007,Z795,Z795⟩,(R u126 Z1536 126),Z2336,Z3231⟩⟩,⟨⟨⟨Z264,Z3609,Z264,Z264⟩,⟨Z1002,Z4105,Z1002,Z1002⟩,Z1757,Z2633⟩,⟨⟨Z477,Z3835,Z477,Z477⟩,Z1209,(R u101 (R u71 Z1999 71) 101),(R u120 Z2791 120)⟩,⟨⟨(R Z651 u69 69),Z3949,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u28 Z1397 28),Z2223,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z843 65),Z4025,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1566,Z2382,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4031,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1581,Z2411⟩,⟨⟨(R Z297 u69 69),Z3620,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1012,Z4111,Z1012,Z1012⟩,Z1762,(R Z2644 u123 123)⟩,⟨⟨Z482,Z3858,Z482,Z482⟩,(R u120 Z1217 120),Z2048,(R u126 Z2796 126)⟩,⟨⟨Z665,Z3954,Z665,Z665⟩,(R u28 Z1402 28),Z2232,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3382,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z892,Z4050,Z892,Z892⟩,Z1602,Z2474⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨(R Z1073 u69 69),Z4132,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1852,Z2676⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,(R u57 Z1245 57),(R u121 Z2100 121),Z2850⟩,⟨⟨Z705,Z3974,Z705,Z705⟩,Z1469,Z2259,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3477,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z4069,Z915,Z915⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121)⟩,⟨⟨Z410,Z3735,Z410,Z410⟩,⟨Z1113,Z4155,Z1113,Z1113⟩,(R u101 Z1895 101),(R u120 Z2692 120)⟩,⟨⟨Z568,Z3916,Z568,Z568⟩,(R u28 Z1291 28),Z2148,(R u57 Z2914 57)⟩,⟨⟨Z759,(R Z3992 u48 48),Z759,Z759⟩,Z1506,(R u37 Z2278 37),(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩⟩,⟨⟨⟨Z183,Z3570,Z183,Z183⟩,⟨Z964,(R Z4090 u48 48),Z964,Z964⟩,Z1732,(R Z2589 u122 122)⟩,⟨⟨Z456,Z3791,Z456,Z456⟩,(R u71 Z1169 71),(R u101 Z1938 101),Z2748⟩,⟨⟨Z599,Z3938,Z599,Z599⟩,Z1379,Z2197,(R u121 Z2941 121)⟩,⟨⟨Z800,Z4012,Z800,Z800⟩,(R u126 Z1542 126),(R u126 Z2361 126),Z3236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z4036,Z868,Z868⟩,Z1586,Z2418⟩,⟨⟨(R u7 Z316 7),Z3654,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1021 u92 92),Z4116,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z1799,Z2649⟩,⟨⟨Z486,Z3862,Z486,Z486⟩,Z1222,(R u120 Z2054 120),Z2817⟩,⟨⟨Z676,Z3960,Z676,Z676⟩,(R u28 Z1406 28),Z2239,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3388,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,Z4055,Z901,Z901⟩,(R u28 Z1613 28),(R Z2484 u128 128)⟩,⟨⟨Z360,Z3710,Z360,Z360⟩,⟨Z1080,Z4137,Z1080,Z1080⟩,Z1867,(R u120 Z2680 120)⟩,⟨⟨Z529,Z3899,Z529,Z529⟩,(R u121 Z1265 121),Z2112,(R u120 Z2889 120)⟩,⟨⟨(R u71 Z733 71),Z3980,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1473,Z2263,(R u126 (R u121 Z3132 121) 126)⟩⟩,⟨⟨⟨Z153,Z3503,Z153,Z153⟩,⟨Z924,Z4073,Z924,Z924⟩,(R u101 (R u65 Z1692 65) 101),Z2537⟩,⟨⟨(R u65 Z422 65),Z3757,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1123,Z4166,Z1123,Z1123⟩,(R u101 Z1901 101),(R u37 Z2703 37)⟩,⟨⟨Z577,Z3922,Z577,Z577⟩,Z1320,Z2158,(R u57 Z2919 57)⟩,⟨⟨Z772,Z3998,Z772,Z772⟩,Z1517,(R u101 Z2313 101),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨⟨Z187,Z3582,Z187,Z187⟩,⟨Z973,Z4094,Z973,Z973⟩,Z1750,Z2594⟩,⟨⟨Z460,Z3818,Z460,Z460⟩,(R u71 Z1175 71),Z1957,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z635,Z3942,Z635,Z635⟩,(R (R Z1389 u92 92) u123 123),Z2211,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z804,Z4018,Z804,Z804⟩,(R u126 Z1546 126),Z2368,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3337,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z4040,Z876,Z876⟩,Z1591,Z2432⟩,⟨⟨(R u71 Z321 71),Z3663,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1028,Z4120,Z1028,Z1028⟩,Z1818,Z2656⟩,⟨⟨Z491,Z3868,Z491,Z491⟩,(R u120 Z1226 120),Z2064,(R u120 Z2833 120)⟩,⟨⟨Z685,Z3964,Z685,Z685⟩,(R u28 Z1410 28),Z2251,Z3073⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3424,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z905,Z4059,Z905,Z905⟩,Z1630,Z2488⟩,⟨⟨(R u71 Z366 71),Z3716,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1094,Z4142,Z1094,Z1094⟩,(R u37 Z1873 37),(R u120 Z2684 120)⟩,⟨⟨Z540,Z3904,Z540,Z540⟩,(R u121 Z1274 121),Z2138,(R u120 Z2901 120)⟩,⟨⟨(R u71 Z742 71),Z3984,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1496,Z2267,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z157,Z3512,Z157,Z157⟩,⟨Z945,Z4079,Z945,Z945⟩,Z1712,Z2564⟩,⟨⟨Z440,Z3778,Z440,Z440⟩,Z1128,(R u37 Z1910 37),Z2722⟩,⟨⟨Z585,(R Z3926 u48 48),Z585,Z585⟩,(R (R Z1337 u92 92) u122 122),(R Z2167 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z790,Z4002,Z790,Z790⟩,Z1531,(R u101 Z2322 101),Z3219⟩⟩,⟨⟨⟨Z192,Z3591,Z192,Z192⟩,⟨Z997,Z4102,Z997,Z997⟩,Z1754,Z2619⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,Z1194,(R u37 (R u7 Z1974 7) 37),(R u126 Z2784 126)⟩,⟨⟨(R Z647 u69 69),Z3946,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1393 u123 123),(R Z2220 u123 123),(R u57 Z2954 57)⟩,⟨⟨(R u1 Z823 1),Z4022,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1557,(R u126 Z2374 126),(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,Z4044,Z882,Z882⟩,Z1597,Z2465⟩,⟨⟨(R u71 Z330 71),Z3670,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1060,Z4126,Z1060,Z1060⟩,Z1844,Z2663⟩,⟨⟨Z500,Z3882,Z500,Z500⟩,Z1235,(R u57 Z2076 57),(R u120 Z2839 120)⟩,⟨⟨Z700,Z3970,Z700,Z700⟩,(R u28 Z1414 28),Z2255,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3437,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z4065,Z910,Z910⟩,(R (R Z1654 u92 92) u128 128),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z370 71),Z3722,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1101,(R Z4148 u48 48),Z1101,Z1101⟩,(R u101 Z1889 101),Z2688⟩,⟨⟨Z546,Z3909,Z546,Z546⟩,(R u121 Z1280 121),Z2142,(R u120 Z2908 120)⟩,⟨⟨(R u71 Z749 71),Z3988,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1501,Z2271,(R u126 Z3192 126)⟩⟩,⟨⟨⟨Z178,Z3534,Z178,Z178⟩,⟨Z952,Z4086,Z952,Z952⟩,Z1727,Z2573⟩,⟨⟨Z451,Z3784,Z451,Z451⟩,(R u71 Z1161 71),(R u101 Z1933 101),(R u101 Z2738 101)⟩,⟨⟨(R Z595 u92 92),Z3930,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1341,Z2191,(R u57 Z2928 57)⟩,⟨⟨Z796,Z4008,Z796,Z796⟩,Z1537,Z2347,Z3232⟩⟩,⟨⟨⟨Z267,Z3613,Z267,Z267⟩,⟨Z1003,Z4106,Z1003,Z1003⟩,Z1758,Z2636⟩,⟨⟨Z478,Z3837,Z478,Z478⟩,Z1210,(R u101 (R u71 Z2000 71) 101),(R u120 Z2792 120)⟩,⟨⟨Z652,Z3950,Z652,Z652⟩,(R u28 Z1398 28),Z2225,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z845 65),Z4026,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1568,Z2394,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862554 ok1862554)
