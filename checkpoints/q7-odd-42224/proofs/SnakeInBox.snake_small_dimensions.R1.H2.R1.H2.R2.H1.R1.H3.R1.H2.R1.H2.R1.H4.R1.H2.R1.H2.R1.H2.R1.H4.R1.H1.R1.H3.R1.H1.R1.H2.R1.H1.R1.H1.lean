import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (lf 123708011454617) (lf 680003) (lf 127008828350631)) (node (node (lf 24740957921293) (lf 15435874311) (lf 24740957921293) (lf 24740957921293)) (lf 128104447385737) (lf 647239) (lf 2056403)) (node (node (lf 117110136283283) (lf 14362001452) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 53332287348809) (lf 141304358969569)) (node (node (lf 10404369013426501148690) (lf 819267) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738221977645) (lf 53332690034775) (lf 3457325))) (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (lf 12013887651) (lf 116561655931074) (lf 128108608430249)) (node (node (lf 1695889) (lf 13892780056) (lf 1695889) (lf 1695889)) (lf 12483674283) (lf 1008921229322158224) (lf 17181909224)) (node (node (lf 1237015) (lf 12080414772) (lf 1237015) (lf 1237015)) (lf 103366241173668) (lf 136903762043033) (lf 3227907)) (node (node (lf 85837127663781805736280084) (lf 14227767375) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956091) (lf 140202699579551) (lf 3211577))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 98967322140834) (lf 99135754527527676485877768) (lf 17114718383)) (node (node (lf 14026940553) (lf 116558702215196) (lf 14026940553) (lf 14026940553)) (lf 16040468655) (lf 102762089264516544363790356) (lf 17249034461)) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (lf 100617260679318) (lf 9150593986187708924056) (lf 3293455)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 123710025179297) (lf 3408201))) (node (node (node (lf 40133852274697) (lf 12214919222) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 8560262142083443753096) (lf 1153052362061512880)) (node (node (lf 29139004465171) (lf 13892911144) (lf 29139004465171) (lf 29139004465171)) (lf 12953460911) (lf 103367511405016791359471638) (lf 115457101795695841518534718)) (node (node (lf 119307817394325) (lf 116561118134336) (lf 119307817394325) (lf 119307817394325)) (lf 94905178124558541550665754) (lf 1810525) (lf 3440925)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 8657575985) (lf 57731139264581) (lf 3490133)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624773784) (lf 1728707) (lf 1044962122311188646)) (node (node (lf 9664831620) (lf 17046757502) (lf 9664831620) (lf 9664831620)) (lf 1044931881915957384) (lf 1695943) (lf 1728691)) (node (node (lf 99516071190661) (lf 2031660) (lf 99516071190661) (lf 99516071190661)) (lf 12282388643) (lf 53332287332377) (lf 2105593)) (node (node (lf 120409073901723) (lf 2031683) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187765) (lf 69825498701855) (lf 3391797))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (lf 55528088969251) (lf 56630687899719) (lf 136904835670185)) (node (node (lf 1695903) (lf 10201366552) (lf 1695903) (lf 1695903)) (lf 11068316686594672508964) (lf 5704933395) (lf 2056315)) (node (node (lf 47832446984211) (lf 102266795671606) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 136903762026697) (lf 3350935)) (node (node (lf 121508719730837) (lf 15033172047) (lf 121508719730837) (lf 121508719730837)) (lf 69823216705591) (lf 9371950412022486253726) (lf 3440955))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (lf 1368103) (lf 128106595147973) (lf 1958097)) (node (node (lf 7674638256168252833928) (lf 126454307012636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 102762974726248130400518164) (lf 1810621)) (node (node (lf 7896026205551422750854) (lf 116560715481146) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691421737) (lf 8255168603) (lf 3277077)) (node (node (lf 14966579355) (lf 14362116182) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 9445746397716005191840) (lf 3195211))) (node (node (node (lf 92918464454789) (lf 1597575) (lf 92918464454789) (lf 92918464454789)) (lf 6715398561535624495238) (lf 876635) (lf 958547)) (node (node (lf 29139004497941) (lf 11275108392) (lf 29139004497941) (lf 29139004497941)) (lf 12953460881) (lf 122610110881943) (lf 1153061709118554334)) (node (node (lf 7969714099905612644488) (lf 126456722931776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 138001528627387) (lf 53332555767885) (lf 3522847)) (node (lf 123705863954589) (lf 141300197744829) (lf 107598678058756990325784612) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 87650737709102135901454371) (lf 55530505183301) (lf 57731273498697)) (node (node (lf 385041) (lf 98966247473176) (lf 385041) (lf 385041)) (lf 32438613270563) (lf 53331750395977) (lf 7852433461)) (node (node (lf 117110136348821) (lf 105565196386356) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 119311441764553) (lf 2105537)) (node (node (lf 981886983952629915) (lf 13893173320) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107381) (lf 123710025195735) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (lf 29140078370853) (lf 8486430125394151096454) (lf 69826438324327)) (node (node (lf 5435957261) (lf 92369446043676) (lf 5435957261) (lf 5435957261)) (lf 3288719399) (lf 14698586323) (lf 8255266875)) (node (node (lf 87421443301523) (lf 13893025846) (lf 87421443301523) (lf 87421443301523)) (lf 93696104730988573316399126) (lf 123709622395033) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 15436734566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691405495) (lf 70925010329633) (lf 3375425))) (node (node (node (lf 1368199) (lf 10200743943) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 119310502125705) (lf 17248936113)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 990910679573217428) (lf 70927023824991)) (node (node (lf 84628054144109948558278664) (lf 126456320278586) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3691323417) (lf 14832853203) (lf 3277079)) (node (node (lf 1318945) (lf 15033204832) (lf 1318945) (lf 1318945)) (lf 7084410014100092207262) (lf 1859683) (lf 3440973))) (node (node (node (lf 92919001391241) (lf 14227767303) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 14631420098) (lf 974899)) (node (node (lf 46731190509573) (lf 12080021548) (lf 46731190509573) (lf 46731190509573)) (lf 3959857203) (lf 999917878962176150) (lf 1148555359906676926)) (node (node (lf 972865490711117960) (lf 13423370312) (lf 972865490711117960) (lf 972865490711117960)) (lf 9224227823600260169882) (lf 15101305051) (lf 3522851)) (node (lf 88521223381137) (lf 869299194305052832) (lf 108203214782563847118798918) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (lf 15235063971) (lf 55531042086981) (lf 16712016103)) (node (node (lf 9961593105864873607174) (lf 10201096216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831861283) (lf 15101206729) (lf 7986798679)) (node (node (lf 7822230220957885309074) (lf 13893009460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 93091568025196665124454420) (lf 136904298930391) (lf 141303956119745)) (node (node (lf 51129237069845) (lf 13422592072) (lf 51129237069845) (lf 51129237069845)) (lf 12953559197) (lf 123710025162911) (lf 3473719))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 55528894341157) (lf 57729796874311) (lf 13503516619794991923246)) (node (node (lf 82209907429036952849055752) (lf 102265050841116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449600047) (lf 8043744303020015894674) (lf 2056379)) (node (node (lf 118208171548823) (lf 12214632502) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 8265118743802991411352) (lf 3162383)) (node (node (lf 4228112407) (lf 17047347326) (lf 4228112407) (lf 4228112407)) (lf 106115691372719) (lf 106390194929471084095537184) (lf 3522881))) (node (node (node (lf 22541129293829) (lf 11275395112) (lf 22541129293829) (lf 22541129293829)) (lf 100616656707747) (lf 7969930299079227113608) (lf 2105521)) (node (node (lf 14161207443) (lf 11274838056) (lf 14161207443) (lf 14161207443)) (lf 35737416605713) (lf 1761367) (lf 115457138711704186634747966)) (node (node (lf 88520954929289) (lf 13087801408) (lf 88520954929289) (lf 88520954929289)) (lf 4362412057) (lf 16846151899) (lf 3522841)) (node (node (lf 53328528777241) (lf 15435874404) (lf 53328528777241) (lf 53328528777241)) (lf 9371806279240076607646) (lf 7181492323) (lf 3375445))) (node (node (node (lf 7379382255801213173892) (lf 15033171975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 92919941079177) (lf 6241755205) (lf 811091)) (node (node (lf 86321931657363) (lf 1597484) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 1777753) (lf 2105599)) (node (node (lf 32437539397651) (lf 14362001475) (lf 32437539397651) (lf 32437539397651)) (lf 35738222026781) (lf 15101304989) (lf 3424553)) (node (lf 123705863938193) (lf 1153027620231053472) (lf 108203214782563297027211302) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 811075) (lf 131407143297191)) (node (node (lf 24740957888517) (lf 15436144742) (lf 24740957888517) (lf 24740957888517)) (lf 792726454291169416) (lf 778319) (lf 2056371)) (node (node (lf 86321931657349) (lf 15033172012) (lf 86321931657349) (lf 86321931657349)) (lf 12148170915) (lf 53332287348761) (lf 141304358969537)) (node (node (lf 87421711769747) (lf 1597540) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977629) (lf 69825498701915) (lf 3522861))) (node (node (node (lf 1409359877) (lf 3539307) (lf 1409359877) (lf 1409359877)) (lf 8338730055520019054755) (lf 109964384813188) (lf 16712016073)) (node (node (lf 1302663) (lf 116558433779736) (lf 1302663) (lf 1302663)) (lf 12483649698) (lf 1728595) (lf 17181909208)) (node (node (lf 47830433718291) (lf 126455917625396) (lf 47830433718291) (lf 47830433718291)) (lf 103366241173652) (lf 123709622493385) (lf 3252619)) (node (node (lf 85837127663781805736230924) (lf 14228774996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956087) (lf 8265145767599913156766) (lf 3277113))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92370051022980) (lf 99135754527527676485861384) (lf 140203773452463)) (node (node (lf 11879587985) (lf 117658213859356) (lf 11879587985) (lf 11879587985)) (lf 11745452199) (lf 102762974726248130400632852) (lf 2056413)) (node (node (lf 118209782210711) (lf 13087752250) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 1794139) (lf 3326223)) (node (node (lf 14966595743) (lf 16644735060) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 123709622460577) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 12483354682) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360931) (lf 647245) (lf 974965)) (node (node (lf 46731190509587) (lf 116559507521576) (lf 46731190509587) (lf 46731190509587)) (lf 106114751733905) (lf 103367511432038939215052822) (lf 141304358985919)) (node (node (lf 119307280490633) (lf 117660629778496) (lf 119307280490633) (lf 119307280490633)) (lf 94905178115550791936065562) (lf 53332555817045) (lf 3490077)) (node (node (lf 53330676293649) (lf 17047683198) (lf 53330676293649) (lf 53330676293649)) (lf 96718788228421268288176160) (lf 13134604255219359170628) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (lf 8265006124671624773776) (lf 1859779) (lf 1071984270166769830)) (node (node (lf 10470162573) (lf 85772107743256) (lf 10470162573) (lf 10470162573)) (lf 1044931881915941000) (lf 1827023) (lf 137454121795762)) (node (node (lf 117108257235077) (lf 17046683692) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 48933972287513) (lf 17249018081)) (node (node (lf 120409073868947) (lf 2031811) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187741) (lf 69825364451415) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (lf 29140078338083) (lf 98530627489893313900199942) (lf 7449960547)) (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (lf 11068316686594672508940) (lf 6107619411) (lf 8523833451)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 4228309031) (lf 119311307448473) (lf 3416479)) (node (node (lf 6936696433977169445004) (lf 819279) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216705583) (lf 1843297) (lf 3522875))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (lf 30239321546787) (lf 110514274869385) (lf 1958065)) (node (node (lf 1204243) (lf 16644276252) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 119311307530389) (lf 140754267373756)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 3691421721) (lf 6107586587) (lf 3162391)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 9445746397716005126304) (lf 3244363))) (node (node (node (lf 92919001325701) (lf 13422362631) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 1007735)) (node (node (lf 46731190542357) (lf 126455112319016) (lf 46731190542357) (lf 46731190542357)) (lf 864788446912512144) (lf 119311441649815) (lf 1153061709118554302)) (node (node (lf 972865490711134356) (lf 16644571200) (lf 972865490711134356) (lf 972865490711134356)) (lf 9224227824150620029098) (lf 53332555767837) (lf 3359011)) (node (lf 106113677910169) (lf 106115557105825) (lf 13134604253569890156580) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 55531042054213) (lf 57731273498665)) (node (node (lf 647185) (lf 100065759117336) (lf 647185) (lf 647185)) (lf 58827831877675) (lf 53331750395921) (lf 8523800679)) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (lf 3557187621) (lf 136903762043093) (lf 17248821441)) (node (node (lf 981886983952621714) (lf 116561655005256) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107357) (lf 140202833862875) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 8486466157489704943750) (lf 61030076833839)) (node (node (lf 2214731785) (lf 10469343260) (lf 2214731785) (lf 2214731785)) (lf 7449485359) (lf 14295916691) (lf 8255135803)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841255) (lf 136904298930329) (lf 3522821)) (node (node (lf 1302559) (lf 2031695) (lf 1302559) (lf 1302559)) (lf 106115691405487) (lf 70925010214945) (lf 3408193))) (node (node (node (lf 1630343) (lf 10201653272) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 119310502109321) (lf 2105577)) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (lf 35737416622125) (lf 972894631594852500) (lf 70927023726687)) (node (node (lf 88520954929301) (lf 16644522042) (lf 88520954929301) (lf 88520954929301)) (lf 4362510377) (lf 16846135515) (lf 3375385)) (node (node (lf 53328528793629) (lf 126458870415456) (lf 53328528793629) (lf 53328528793629)) (lf 9371810785588751548590) (lf 6913040483) (lf 3457357))) (node (node (node (lf 110511187435657) (lf 14228185172) (lf 110511187435657) (lf 110511187435657)) (lf 2751782921) (lf 5436448837) (lf 1007715)) (node (node (lf 46732801187861) (lf 12214255660) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 972895731106496662) (lf 2105473)) (node (node (lf 1269787) (lf 1695939) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 14832853205) (lf 3211559)) (node (lf 106113677893785) (lf 1153027620231151792) (lf 108203214782563847118798886) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (lf 11476983971) (lf 46734412128261) (lf 15638257865)) (node (node (lf 1187975) (lf 13087473688) (lf 1187975) (lf 1187975)) (lf 10994736881380318601250) (lf 123709085524113) (lf 7986798647)) (node (node (lf 7822230218758660702340) (lf 116560312827956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915996995749) (lf 123709622509721) (lf 3187075)) (node (node (lf 51129505521685) (lf 126457259802696) (lf 51129505521685) (lf 51129505521685)) (lf 12685058205) (lf 140202833862815) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 55528357404677) (lf 99135754527527676485877828) (lf 13503584176538449985582)) (node (node (lf 11879456909) (lf 105563585773596) (lf 11879456909) (lf 11879456909)) (lf 11879702699) (lf 1744981) (lf 17114816731)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 855784546461073558) (lf 9150593986187843240088) (lf 3211535)) (node (node (lf 86441664369572614550798358) (lf 117661971955796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691372703) (lf 106390194929471083827036192) (lf 3547567))) (node (node (node (lf 40133315338245) (lf 1105964) (lf 40133315338245) (lf 40133315338245)) (lf 127004935774371) (lf 8560226109437932765320) (lf 1712305)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215841098488869093392) (lf 103367511432038939215151174) (lf 115457138711704186634616894)) (node (node (lf 119307817394327) (lf 109964048269376) (lf 119307817394327) (lf 119307817394327)) (lf 1405152774043533336) (lf 14967070875) (lf 3195163)) (node (node (lf 35736342732817) (lf 2031716) (lf 35736342732817) (lf 35736342732817)) (lf 1581121) (lf 6913024035) (lf 3391829))) (node (node (node (lf 7379454313395251101828) (lf 15033491552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447402149) (lf 5167947789) (lf 679987)) (node (node (lf 99516071190675) (lf 13422362668) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 53332287348821) (lf 17249067233)) (node (node (lf 50031738724379) (lf 14362894422) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504365) (lf 14832803997) (lf 3522857)) (node (lf 123708011454621) (lf 1153027620096835744) (lf 128108608413863) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (lf 7084274890716363292816) (lf 1614019) (lf 1071984270166999238)) (node (node (lf 42334217805837) (lf 2031623) (lf 42334217805837) (lf 42334217805837)) (lf 1044931881915957412) (lf 909391) (lf 1859795)) (node (node (lf 99516339658901) (lf 819244) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 48934106505241) (lf 17249067233)) (node (node (lf 102815008792731) (lf 15435874371) (lf 102815008792731) (lf 102815008792731)) (lf 35738221912093) (lf 69825498701911) (lf 3309873))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 116561454579844) (lf 16712016041)) (node (node (lf 1433735) (lf 117657945423896) (lf 1433735) (lf 1433735)) (lf 26941055131661) (lf 5839167571) (lf 16712007896)) (node (node (lf 47830836387863) (lf 16644472884) (lf 47830836387863) (lf 47830836387863)) (lf 99517749035156) (lf 136904298930389) (lf 3260675)) (node (node (lf 121506572230805) (lf 14362001487) (lf 121506572230805) (lf 121506572230805)) (lf 69823350956079) (lf 9371954918371161129118) (lf 3359035))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (lf 98967120789636) (lf 114912455614661) (lf 1144045712428351662)) (node (node (lf 14027071633) (lf 123155772080156) (lf 14027071633) (lf 14027071633)) (lf 12819226795) (lf 102762974708232082422267924) (lf 2056381)) (node (node (lf 6715326495144419672198) (lf 109963645616186) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 6376104027) (lf 3408145)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 141302345375905) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 12885426183) (lf 40134926082057) (lf 40134926082057)) (lf 127005875298467) (lf 745551) (lf 1007733)) (node (node (lf 46732801122323) (lf 117659019165736) (lf 46732801122323) (lf 46732801122323)) (lf 12953460905) (lf 119311441748119) (lf 141304358756543)) (node (node (lf 119307817394313) (lf 123158187999296) (lf 119307817394313) (lf 119307817394313)) (lf 94905178124557991190806554) (lf 53332555816989) (lf 3522845)) (node (lf 88521357631641) (lf 106115691421873) (lf 13134604255219359170596) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (lf 8265006124671490523280) (lf 1613893) (lf 1071983720075411622)) (node (node (lf 10470137988) (lf 92369177608216) (lf 10470137988) (lf 10470137988)) (lf 1400875) (lf 1958095) (lf 7852564565)) (node (node (lf 117110136316053) (lf 100067638165556) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 53332287234073) (lf 17249018049)) (node (node (lf 837756402579759250) (lf 17047249022) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953559227) (lf 69825364418591) (lf 3473717))) (node (node (node (lf 78582687194285503361908741) (lf 3482023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528357404707) (lf 127008023060679) (lf 13355992209000575549482)) (node (node (lf 927837191354318982) (lf 16644243480) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068316684945203691532) (lf 5839151123) (lf 8523833435)) (node (node (lf 84022336846697872777953286) (lf 13087719478) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4228309015) (lf 136903762026649) (lf 3449251)) (node (node (lf 8117414157133615939732) (lf 1695844) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705567) (lf 53332690051153) (lf 3244351))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (lf 56627600613411) (lf 119311039013063) (lf 17248936169)) (node (node (lf 1812127763) (lf 139648446742556) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 117112149942421) (lf 2089087)) (node (node (lf 13745439023113) (lf 123157785346106) (lf 13745439023113) (lf 13745439023113)) (lf 4362526761) (lf 104576584825608357357961242) (lf 3211543)) (node (node (lf 14966579351) (lf 16644751446) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 9445746397715736690848) (lf 3293515))) (node (node (node (lf 110511187370117) (lf 13422878792) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 1794255) (lf 974947)) (node (node (lf 46732801155093) (lf 16644374568) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 122609976533143) (lf 1153061709118423230)) (node (node (lf 972861642219094152) (lf 139650862661696) (lf 972861642219094152) (lf 972861642219094152)) (lf 9224227824150620029082) (lf 53332555702301) (lf 3391779)) (node (lf 123705863954585) (lf 141300197728433) (lf 13134604255219358924836) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 46734143692805) (lf 57731273269289)) (node (node (lf 647199) (lf 102264782405656) (lf 647199) (lf 647199)) (lf 32438747488291) (lf 53331750363153) (lf 8523800663)) (node (node (lf 6641530511650192507012) (lf 13087703092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187605) (lf 119311441764505) (lf 17249018081)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 106115557138589) (lf 123710025195679) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3473779) (lf 13221568645) (lf 13221568645)) (lf 55528894308389) (lf 1646665) (lf 69826438324271)) (node (node (lf 3288473609) (lf 98966515908636) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 14698602707) (lf 2089211)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 105015642841239) (lf 136903761928345) (lf 3547567)) (node (node (lf 2214846491) (lf 2031823) (lf 2214846491) (lf 2214846491)) (lf 106115691405471) (lf 106390194929471084095537232) (lf 3440961))) (node (node (node (lf 1122313) (lf 10470088732) (lf 1122313) (lf 1122313)) (lf 88858040197222780681601030) (lf 128106595131529) (lf 1908945)) (node (node (lf 14161191059) (lf 102265856147496) (lf 14161191059) (lf 14161191059)) (lf 35737416605737) (lf 990909030104334484) (lf 69827243663455)) (node (node (lf 84122774184073) (lf 139650460008506) (lf 84122774184073) (lf 84122774184073)) (lf 4362510361) (lf 14832853147) (lf 3408153)) (node (node (lf 53330676293663) (lf 16644833376) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588751548574) (lf 7181475939) (lf 3178833))) (node (node (node (lf 110512261177481) (lf 14362001415) (lf 110512261177481) (lf 110512261177481)) (lf 89464347790445215167578120) (lf 6241787981) (lf 1007699)) (node (node (lf 46732801122309) (lf 12482723884) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 999917878962077846) (lf 70927023611969)) (node (node (lf 17044376608787) (lf 14227767363) (lf 17044376608787) (lf 17044376608787)) (lf 35738222026805) (lf 14832853149) (lf 3260711)) (node (lf 123705863938201) (lf 1153027620231151776) (lf 108203214755541699262988326) (lf 3342687)))) (node (node (node (node (lf 873787397950718084) (lf 3391851) (lf 873787397950718084) (lf 873787397950718084)) (lf 12013854883) (lf 55531042021381) (lf 15638257833)) (node (node (lf 1302673) (lf 109961363914776) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 14027399313) (lf 7986667575)) (node (node (lf 7822230220957683957892) (lf 117659824472116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996995733) (lf 136903762043081) (lf 3195139)) (node (node (lf 51129237020685) (lf 16644636744) (lf 51129237020685) (lf 51129237020685)) (lf 864795044787683484) (lf 140202699612375) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 99517145063587) (lf 99135164195684672269221896) (lf 17114718439)) (node (node (lf 10805715081) (lf 13087506460) (lf 10805715081) (lf 10805715081)) (lf 11879702695) (lf 46734814781461) (lf 17114816699)) (node (node (lf 100615985488019) (lf 16644489270) (lf 100615985488019) (lf 100615985488019)) (lf 104465887019174) (lf 9150562459341049888920) (lf 3244303)) (node (node (lf 10805829787) (lf 123159530176596) (lf 10805829787) (lf 10805829787)) (lf 140200686117047) (lf 106390194929469984315408416) (lf 3260743))) (node (node (node (lf 40133852209157) (lf 12080021511) (lf 40133852209157) (lf 40133852209157)) (lf 100617059377319) (lf 8560262138234951729288) (lf 17248886961)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 103366625961301253300994070) (lf 115457138711704186097745982)) (node (node (lf 119307280507017) (lf 12885549120) (lf 119307280507017) (lf 119307280507017)) (lf 1531963) (lf 14698569883) (lf 3375389)) (node (node (lf 53328528777233) (lf 17046683748) (lf 53328528777233) (lf 53328528777233)) (lf 8657575999) (lf 15504007331) (lf 3424597))) (node (node (node (lf 7379454317793297612932) (lf 819207) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318121824393) (lf 12249052440094493409292) (lf 111830139851395718072385586)) (node (node (lf 117108257235091) (lf 1695788) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 48934106603593) (lf 17249067201)) (node (node (lf 10404224882845128286226) (lf 15033172035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064504349) (lf 1008927827197329564) (lf 3195179)) (node (lf 106113677861009) (lf 565315) (lf 131407143526599) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 548869) (lf 548869)) (lf 8264866511433774596240) (lf 1630403) (lf 1071984270166999206)) (node (node (lf 86321394720901) (lf 2031751) (lf 86321394720901) (lf 86321394720901)) (lf 1044928033423917192) (lf 1712335) (lf 1859763)) (node (node (lf 117108525703317) (lf 15435874348) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 53332287332425) (lf 17249067201)) (node (node (lf 120409073885339) (lf 15436636262) (lf 120409073885339) (lf 120409073885339)) (lf 33538661785629) (lf 53332690001951) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 24741763391523) (lf 1630279) (lf 15638012073)) (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 90671650296583557193433100) (lf 6107603027) (lf 140754200363224)) (node (node (lf 47832447000599) (lf 139650057355316) (lf 47832447000599) (lf 47832447000599)) (lf 103366241058964) (lf 123709622493337) (lf 3326211)) (node (node (lf 103914386137229) (lf 14362992726) (lf 103914386137229) (lf 103914386137229)) (lf 69823350956063) (lf 9371954918370892693662) (lf 3391803))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (lf 98967322140804) (lf 119310502125765) (lf 1958121)) (node (node (lf 14027202705) (lf 10469802012) (lf 14027202705) (lf 14027202705)) (lf 16040452267) (lf 102762974726246480931749908) (lf 17248788669)) (node (node (lf 7895918115861830975622) (lf 13893058618) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362526773) (lf 6241869851) (lf 3490065)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 9445746397716005191888) (lf 3162443))) (node (node (node (lf 79790579942186610048679940) (lf 12886007872) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875364007) (lf 876623) (lf 958563)) (node (node (lf 15944596496389) (lf 123156577386536) (lf 15944596496389) (lf 15944596496389)) (lf 11879653521) (lf 122610110881991) (lf 140203773386943)) (node (node (lf 720660063086346376) (lf 12885721152) (lf 720660063086346376) (lf 720660063086346376)) (lf 105016045559963) (lf 51133398294557) (lf 3440927)) (node (lf 106113677910173) (lf 106115691421857) (lf 13134550210374361710628) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 46734412161093) (lf 1908841)) (node (node (lf 253969) (lf 10200907800) (lf 253969) (lf 253969)) (lf 32438747504683) (lf 1712209) (lf 7852564533)) (node (node (lf 99516339626117) (lf 102266661453876) (lf 99516339626117) (lf 99516339626117)) (lf 6863008549520194945170) (lf 123709622509781) (lf 2105569)) (node (node (lf 981871590655615122) (lf 13422420040) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 105784551419033653416149022) (lf 3506485))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (lf 55528894275619) (lf 7896134315035445444742) (lf 1957999)) (node (node (lf 1187857) (lf 139648178307096) (lf 1187857) (lf 1187857)) (lf 11068316686594672459788) (lf 14430150867) (lf 8523833403)) (node (node (lf 84023517438318590189256710) (lf 109963377180726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691307031) (lf 136904298930377) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 15435874383) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 96114251522628260181950494) (lf 53332690018385) (lf 3350935))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 114912455614601) (lf 16040927409)) (node (node (lf 10134659219) (lf 11274649640) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 990910679573217476) (lf 70927023825007)) (node (node (lf 1677910037) (lf 12483067962) (lf 1677910037) (lf 1677910037)) (lf 4362526745) (lf 14967087323) (lf 3227927)) (node (node (lf 14966841503) (lf 139652339056726) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 9445746396616225063072) (lf 3342667))) (node (node (node (lf 110512261111941) (lf 1695879) (lf 110512261111941) (lf 110512261111941)) (lf 1384489) (lf 1794243) (lf 974931)) (node (node (lf 29139004465157) (lf 139649252048936) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 999917878962176198) (lf 1153061708313116862)) (node (node (lf 972865490711134344) (lf 13422362691) (lf 972865490711134344) (lf 972865490711134344)) (lf 9224218816401005428890) (lf 51132995575837) (lf 3457315)) (node (lf 123708011454623) (lf 141300197630113) (lf 1892455) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (lf 12013838499) (lf 55530236715013) (lf 57731139051561)) (node (node (lf 647215) (lf 105563317338136) (lf 647215) (lf 647215)) (lf 58827831894059) (lf 12396576851988690042896) (lf 8523800631)) (node (node (lf 7822122132367603810436) (lf 109963242962996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557072917) (lf 123709622509769) (lf 17249018049)) (node (node (lf 15944730714125) (lf 123158724870216) (lf 15944730714125) (lf 15944730714125)) (lf 12953559221) (lf 140202833862871) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (lf 29140078338053) (lf 44535120453701) (lf 69826438291503)) (node (node (lf 5435957257) (lf 100066027552796) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 14430134419) (lf 2056411)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 100617327796375) (lf 9150593986187843240136) (lf 3293449)) (node (node (lf 2080595991) (lf 17046683727) (lf 2080595991) (lf 2080595991)) (lf 140200686117051) (lf 106389051217826615441096736) (lf 3506497))) (node (node (node (lf 13745036271621) (lf 11274616839) (lf 13745036271621) (lf 13745036271621)) (lf 96218610196643) (lf 8560262142083443769540) (lf 1908913)) (node (node (lf 10403111059) (lf 105564391079976) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 990910679573102740) (lf 115457138711704186634747998)) (node (node (lf 119307280507029) (lf 12885450816) (lf 119307280507029) (lf 119307280507029)) (lf 3557105689) (lf 14967070931) (lf 3490073)) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (lf 9371810785588751483038) (lf 6778806307) (lf 3211601))) (node (node (node (lf 110512261243017) (lf 14362402902) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824421) (lf 5436448781) (lf 1007667)) (node (node (lf 83417800140907063963435012) (lf 12885426220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959873587) (lf 999917328870719638) (lf 17249067257)) (node (node (lf 32437673631771) (lf 14228676692) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026797) (lf 15101305045) (lf 3309863)) (node (lf 106113677893777) (lf 9445602264933595480224) (lf 108203214782563847118569510) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3441003) (lf 1089541) (lf 1089541)) (lf 15235080355) (lf 117111478853765) (lf 136904835915945)) (node (node (lf 1433745) (lf 10201194520) (lf 1433745) (lf 1433745)) (lf 11678343330) (lf 15101206673) (lf 140754200363224)) (node (node (lf 7822230220957885309060) (lf 123157382692916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996881045) (lf 119311441666201) (lf 3219847)) (node (node (lf 85835946946058649289785356) (lf 139651399532616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1564735) (lf 122610245099679) (lf 3178809))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 99135754527523827993837576) (lf 16040911023)) (node (node (lf 11879456905) (lf 109961632350236) (lf 11879456905) (lf 11879456905)) (lf 12819243183) (lf 102762974726248130400632900) (lf 16846119099)) (node (node (lf 118208171532435) (lf 139650191573046) (lf 118208171532435) (lf 118208171532435)) (lf 104465887019158) (lf 9150593986187843141784) (lf 3260687)) (node (node (lf 10805829783) (lf 14227898452) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 123710025212121) (lf 3375433))) (node (node (node (lf 40134925950981) (lf 12080701492) (lf 40134925950981) (lf 40134925950981)) (lf 127005338443943) (lf 8560262142083443769480) (lf 15638077617)) (node (node (lf 46730922074131) (lf 11274936360) (lf 46730922074131) (lf 46730922074131)) (lf 11879702697) (lf 103367511432038939215151126) (lf 115457138711701987074490430)) (node (node (lf 88520954912905) (lf 13893107776) (lf 88520954912905) (lf 88520954912905)) (lf 94905178124558541550665770) (lf 9224371956933029675162) (lf 3391773)) (node (node (lf 53330676293661) (lf 16644882534) (lf 53330676293661) (lf 53330676293661)) (lf 8657575997) (lf 126459072495778) (lf 3473749))) (node (node (node (lf 7379454317793767399558) (lf 1106020) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 97318121808009) (lf 663631) (lf 2056419)) (node (node (lf 99516339626131) (lf 14227767340) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 48934106603545) (lf 17249067257)) (node (node (lf 10404368998033204142098) (lf 15033983072) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064438813) (lf 1826911) (lf 3440941)) (node (lf 123705863905425) (lf 581699) (lf 131407143526567) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0c0ca8121016602bc0128023004e00845678aa302de05b408e801701aa091414382bd015a07b40e18acb04c22b8c1a3893295c72ae435289d4959713c4219400780ae023c0018001120a26fc3488347000e2b2c09647bd8ea2209c3de4ae18d7a0dc2563c42d09e52a5e51084c4952707b40564a75942617d21f7c05b07de189c56349e989f22a8423443ef8242016c02a801f07de21a4029885f10da221c533853515450fbe02d83ef133a1e0638486a087df007c02a8021004e008c059812102e60fb41f78a97070a1e04555898b124a0a6c51e89f30d1a03ec0b680db09f22a4a3c0c9db0a6a27a40b643ef803e0154010802702420fb405a8025050e0fbc55589091316249414d8385147a1a3419280fb003a096c53a89de87df2aac4ed43ed80ae016c1f7889d0c4e007c02a80af00ae016c1f783ed06221e0444b4add8a5229fa1f6c3ed1159285e29486a487db227431488531136224451e88971142285c0568add07da09dc1cb870d15bf0fec0e083f287db0a2c19083ed0d412b7644e862914d2225a50bc2dd05120b243868a1695b7096456cc30906812b5e100853302dd2b561de86ea95a714ac5468ad1803a2b3e202840708b9280e50185e892e725cc2438489084a116a566c2c901592b2e41f874c951f262c54789c295930ed40564ab5901220b43ef43ef80b60fbc4ad8ab5158f18944ce4ac584ba0ee41a14abd82de05b40f580fd015a007412e830915792ad602d8121016602bc0128023004e008402a801f155a2ad44ce4ac384b20c2419d4ab591f6245c1c3886d13222664554868f05ba02b40f5816f0a5a14cc4c98ab9132d2ab64368971062228f455a43ef8c4e0fbc5564ac1857e2a9e0e080ac800f1d6c1c380b50166023c0128023004e00840018aa70a8e15bc0034abf85be02b21f7c62707dd2af61dc833a87df0154090801f0042009c01180b302e60fbc3c0c2e515510a9e16e825d0511001e0038181054e0bc43c083190e5e1e3255dc4870912117a55cc56b154f068c3b0872d0f161f7418c867b098d0fbe553862707dd1d9639a8764956f20b43c043ef87de1014203898b0a6a1172559ca3d15652ad64b8886d122e2ace1cb89ea95630b740564aaf86e627aa402c84110092aa6145828904260912264c23d06410fbe264805110ce0fbc44344c9947a2aa43468aaf047a27cc26480fb06e605b406d84f90a6a2a4e29884a3098a27543ee856b15252abe14582e5155b25ac555c535150d2aa65338aa513852a9e4ed8aa58a6a2a22551c42508b92a8625284c4952f23e442d88f1152e242254fc42d0c112a763a6883f0eb52a6e1cb832287df0fbc1444a99860a03ec1914a9793e614d407d816c87df14d435383ef02dd2a562de8a4d949a1f6a50dca1b10092a4e3968a918ec2068a546c52b15192a3e295801d151b03f40b6477d8c4e0a1a14dc92514ce270a003c091000a1df414d800695171ae4180836e951318a4543c7090d4d25de4bb801c950b1294346867c9507126422f4a63922e298c4c94a818e161a9a4f4c921130627a253fc70d0d4d29f629a852b138529ee43989a3015929e624c85ce94ef12cc06d4a758ba629ce15785eb14e31dfc537c83b100d250e4a18863003929b6298820102dd29ae38985ce94d30b941444a67821a14ac0b64a6394c614b44ce4a6592221c344924a63821a05b2530c9bd138a1c044e144698a6a147c4e6429b88d205ec14d40078f921d6c049808f000e000c0c0829308d51dd64138774947f210c1f149ff93fe264c3468998943f29143fb49ff92e226444ff8a1f147d297e0e4818e947f28fc4c889710d96296635b847094a3144c3514a1f94a2043444e839712b628fc50f4a53813211ac39d883f0f9129465298a51147e21b44b88a59125e0bfc1928a1913e6227452ec35911b9296e19e83410396051a52cca3f069e286444e4a578c321a7a52ac57b0d95294e1cb895a94a329444b8899113fd294608084b3001a25c421184d48ffb1ffc3fe4a4f8a5a1a92526c8410ff1292e25784f294630c140808322908728c442148139076204a3cec7350f3929262b581df0b71291e0b98360948b21144214a4385fe0cfa520c6b90d1528fe384899c947b0c14181801c9477071406b814494731a3c4cc4797909220ec3cb4a3789be28d642487e990761fa2519c4b10d1528c642287b08f231cd43c84a2f895e13ba516ca210f1d28ae07e84b309a128a60ff80ac93ef0ef44fb4a27905e19f23a1c2e503d60fe2394c0990e521d0a4fbc3c105ca02b403889f6944b0b9c0388288944714844ca4a218e621f8250fc3591416237250ec4a51329286e42087b2943314b43514a17872e0fca50ac69b0ba608cc12885e50be6284e401880f908a203a3c9c8450f2528460068a0f802e090a506c2190bbd282e31286a09413068c0d0808302f205dc503c00901321c7441f873a940b1ba44ce86470d411c8600487230e41280e3c68a01905a20223dcc7350f7127fe2b9847093fb21043ed49fb813a027c1e849f9801211ac39088390f9527de144828b042609b24fac49f05ce19823c4c8410f1127ce11e823f003927c630e8261051127be10a829e89930c84191823f01f60072260c4c10cd213224f6c5650b0216e24f5c321064627a607d8109047a00724f3c347124927961a3834f1121) (q (ReplayFast.packedGroup 6 0x262c44389b503ea275431386f50e3e278c2958a7d15da27a43f087310f1e1d6c18c834705da0bc449e895300070f1c19f400182fa048402a8af7003e0154057812102fa1d2c4928aed13861d6c02a812103ea275405b80b50166015c0578091011e00940118027003e000c0008347025a24f43a787230f5a29b427c846913d21f6c3f0872b0e621ecc3fc878f07c616ec18c858505e20eba536c98b110e26d43c5c16f02da079407c80ad003a095c56c474b8a6a18a40b68acf1576041c38f8acf00a62a8a0bec007024202cc02d80af004a008c013802100aa007c3a5817d0de625cc46589251526232c0cf87610e5a1e2c4658925159605bc0b68a6d151e0c6434789da951f05bc44389b505de0bc449e8b1b12a607041e180ac94db249444389b511962bb44e1811d06322ae406982ef05e2275449e895303da02b451cc25d07860cea4b9c6290a8d1d2e4b8899110da245c45f899d0e96256c56b899714da067c3b0872d0f1625cc4c9852d157a24bc1778a39063129b61c388fa8e970e0c572819f0c1e187c3b0899913361cb434785d3100e17a20bec0b300b602bc0128023004e008402a801f02fa1cbc090874b14da12ec295816f160e26d4443896b151e07ac05682dd15fd2c1e2958a8894db04845528aed138625ac53689d515722a4e1c389088e9724943148a650a8d05f65838007024202d4059805900ae02bc04780250046009c0108055003e000c000817d033e1d7c39587b307c60e7c196812d0e961c6c3cf835b159605bc0b68b1b023a004c00b80d3151226d45478aed127a2ae419d89d504ba2a4a58dc4bb1512221c5478acd958624f20bec385070623c2003c12100b2016c02b8055000e2b3446e88b1111a05f4468810511da14d40b6417d80b22b340be88ec9633188c34f417d80b2015c566888d00b6237429a80071162048402a816d02de041c0f988e302fa235a58ac6230a8d2c3e34284d0959b015c587801f159a001c58a888a962f03fc1914b1590a6226c51e8b1387360c8c19080ff13e52c461cf83e2961f007c02a805b0242001c5668b0b161b04140b68b0f0a6a221c4c58b0c961f25c44368b0d947a0e6c4f54b0b917e2c1e55288ca960715ec1cc86ca95df126429885ce95bb0e041ba88f4959b001c090805b00ae02bc0128023004e015400f8aef0e5e227442988a1112e222c44888ad0c522c0c56e88a30d222c1c57987e10e621e3c18c83730e2e0b9414483fb07e6079c5664b0780ae016c44e8897115a18a453f472f82421cbc4ce88cb12d6221c4c581f302ce03e400e82e515ff189c5824809877e0f04056472f82421cbc4888917116a14d40f9816e8e5f048457f897110da256c45f81f302de059c27c852d0a4203e44c98995003a1a4425284c50fbe1cbc4048b071613183c30f89991336174c2f44b0785ca2c16144821305152bfe0908afe96070bb417782f111262254580c3b1067d2bfe29a86290d4e2aec567871710ce1c7c45d4afd84ba02b2577c0070242016c02b805515de227448b88bf133a05f44c98af58a5a2bd257dc5d3140528b651684c495f30e0447d4aef80ae2bbc44888ad0c521a94294817d11452bce27c851d098a12944524aef800e048402a8af30c52276c46589250d1e2bbc57bc52b15eb041c0b64af3800e048402a8af30a5605b408386a511952bce579853515da2bba579c007024202bc02a801f159e2aec5798af502fb1a440be4af590be1c7c45a4af390e61c7c460475b8702242238fc16d02de03e40f2801d015a095c2a5c2df0511151e29a86a683eb14c40fa816e82fb001c02b808f004a008c013800300020d1c096874d0e3e1d6c0bf817d0a96151c1788375098e2bc6516831895df001c02b808f004a008c0138003000224944f3812d0e9a1c7c3ad817f02fa152c2a382f106ea0c643c787ff13861f842634aed924a1a444e143ed95c6246c3468920800f0fb402c800700b6237431188ec95d714d453f43ed80b2001c02d88dd00ae0fb44464ae990821d7a555c6ff0d3d0fb655588ec800f016c02b8007113a189c1f64ae7879e0cfa1f7c261050d0fb602b8007115a015c003805b113a02dc0598023004e285c0c0c8a30d4a13e429788a70ad613043ed872b0ff216f437986a0800f016c003899d15ce183c00383ed07de0e0c059805b00ae023c0128023004e008400180010c3e26640c0899a95cf016c00383ed07de02cc0128023004e00844ce8ae587062b94527899295cb1a4455c899715a714cc54045c58c7a1baa003c3ed07de0e0c0598057011e009401180270042000c00080070c1e188431489df13b606062e9868f0bd2201c404872d0e5e1d843c681a30632151c17782f103022a7409640078042009c011802501660fbc1f6838315960f6c0ca8121015e015400380530146221c22f816f04161714353400780aa00840138023004a02cc1f783ed07062b2c00f800707b6065409080af02de2b4c573820b03822b0c5724ae7803e0154090800715a600840138023004a02cc1f783ed07062b2c0b78abb062202bc0f680ad04ae2aa414382bf042e0cec572c6a5068e24f2571c68f0d2226fa565c5350a6229f44ea89738d222ae2003c3ed07de0e0c05980250046009c01080070d1e25cc29a853114fa2ae44ea497387de0fb4003868f003e01541888aa912e6) (ReplayFast.packedGroup 6 0x2b3c5514a158c2628525c0c4ff1701166e1e7859a969b0c1c19f4b398c4e2d32596c4b116591176295845c841b101c1064a39860e28e212ac04904a904b6023812c8c77121431d449788fe125a31cc4850c71163e241858e80cf0114033442b809610aa097c047025d2c8638a8b2093ff122c4ff407b809a01ea03cc04d00f101fe026807e8943121c2504147809e051a0a4c04f02910516027814484d70144135426980a209a2136c05104d9169624585a48973102425c4421880a1082211c405084528362058a0c8bbf102c2ef45a9891616a22d1c48b0b45169e24585a68867101c219442f880e10ba322c48d0c8910c6203843080fb013403e42c7858e0a7a531c04d167106960d28a628393122c0e44a3b809e28ea5c1c3bd0e0e0fe25c0c4a5024e137a39fc73f01311c7638e800896ff01a41414b7d882610fa3d5c7bb0f551e9642287a49583030c5604a2782820cfa1eac845144d0f4e1ea80a707a51f2623586390f9220fc4124b7b80e22d540b8803701192de60a1833e8b37166c5738b778d061bb25bac013009e002c026811d02cd2dce09d84f4969f251c5a745b5911a08d4454421d843a1a2a2c5c58d0b16294a25ec4bd097d10de2da843709b52dc604f809d07b12dbe09c859909e91cfe413873e8f8f18f43e38b4496db08d448245538aa615541b64955929a25542c2894a884b101421244bd8cf212f42f44b6b826a13c25b4c29306bd2d9e25284c296cb1234244860a95fb0cfc19e813715f92d8e12e833c96c300f408e4b5f87760ee40564b5d847208c44744b5b85c62ac25acc3cd079e02b25abc13b02dd2d5603880c896a712944b14b51894a13825a7c86301592d361738b4b80ea0a222c0c4ab0b02136a5a4c07705112d1e09084e0968b18f43024b438bba1a2a5a0c4f309ea12d42d24b3f8c321a9259ec9e10d3624fa59dc9cf0d3a24fa59cc0bd0062057c03c4b378c4a2a1a59ac033064d1f3e3e7846a96670d5c4774aaf8d222aba598c351127d2cbe2bd84d0965b15cc2af4b2b892a1102553c341067e0b245534b2989e2114427b433b867609e41924b27894a13f420984c5164b2ad42f14b238bb2176c4fc4b218c4614bc3534b1f8cea130a58ec24906812c6e2098a84962714643514b0d8e2e282a585c25914b51d6621485f48e6b1cd43ac473b8e760262584c11106452c1e15d82a095ff098419e4af9873e0fd23bcc83b0ef12bde3848a0a95eb1c2c4eb4af382820d023e5c7cb08d52a162e985e2905f174c2528699098a2a143ec8845105d2b9609d84f2951f035c5474ad981e62b362b58abc959717a433c84c4957b141c55e4ac988262a8255ec41309812aee29086a2957314cc3514ab382760cfa557c0ed09892ab60ac828294b31ad44c689b914b12a9612c833c952709242fa4a8f838a064a3abc7ff0ead28a60f68a2894db04ec1a049eb8ae627aa3f2c8450fc9091e18383b106d90906120800f048d298e0688555031d28f60fe82e307f128761c48301064127fe0e189f3818602b24f5c4b109a927a61cb86ca900f166409c84f08fc3164425a84ee8fbb12c426747db8216134a22ec06d083e11723e3c67f0dd5171635a85c48f5b12642e3478b85d20b84056471b8e361f1c23547638ba61792106c4330c4210ba104c209013a0832315c62b0bc507260e4855b0b491d7e25284de816f10fc05b843a8dbf092413089df0ba61a4c2f946dd8dbe19ac36e474b8d5e0d7a33bc6710cee1b6a160c925046a276a0c2c2cb05820a2202dc83b0fb901661bd88ce80af06141e2836c8003016402b8001111a016c46e88ed0e6314d4059c623150d008e16482888003015c000805b004602cc456472d8cf217aa0c0c42d09ed02ce44b889d004f18a4012c70d0d41008e02b8001003e008c01280af0166016c44e8027016e04840c088ac8e571f2423541818c521cac0c0872c8e5f1cc43b1418190a6226c51e862909760604589888a8e5722443958381111d1cae314872b0e5b285c451472b91221a44450885315122bcc3f087310f1e0c644f282ed05e2224c44a833f14720f14056472385fe0c8a1e5c10507360c8a1e4c3c9079602b238fc37b11ed0ebe37d85970dd90cb61bb88f08537041c2bd84af09a107d618383c5067d067e1d98ac882fb1c441f9408f8b0a1b6a010c3811165001e1c288f08003001c09080b50166016c05780250046009c0108055003e0004586808f02fa2ab44ad417d954a221c4c58ab312d5023e0908b0b0622023c4b8886d133a298c4ff8a3d13d60dcc0cf87610e5a1f74403817d0de607d427c8521143a13120fac9ff16121a9a0bec19f0ebe1cac3d9812107c60e7c196833f125d023e0908b0b06222a94443898b053628f40be819f0ec21cb43ee81f502de05b407d801d011e1bcc1d781ed038607044ea86f513c61ad437643af910e262c4f9801d136a02b412b877c83eb13e429884c10ad627520bec98b110e2aba047c121033e1d7c39587b307c60e7c1968acc8003048405a80b300b602bc0128023004e015400f817d032a1cbc0008917133a023c3798a0a81231894353408f95ea264c57c886d132225c43488347125e1e2c27c8521132a129426287db0fc21cac39887b30f1e0f8c18c839f05da0cfa000c01f00aa009c0118025015e016c0be81950e5e0484000874b124a))) (q (q (ReplayFast.packedGroup 6 0x1a843078059119e188c30c88e916ba2374475841315f60c625e4c41317920c625c0c3bb0f1503de07b88ad17022f561ab892497a70eb436d4b81915a2e045e8839706b225aa5e8c9b50d961adc46d4b8197020d644564bcf8d2a27325dec7cf024a1ca24c5c9e30df6275207bc98b01ee228c4998bbd06ae246a41bc011106d2ef6451870906b225841cb8bbc97630e6c36540f781ee0d5c5d84bcd82f20d8a4c6c95f13192f2e311894496db08c45b64bc98f1e28845574b9f973e13ca5d8c98b01ee1c245d88ae106b224441cc88f10d461a841f68921116a08cc27c860f0c46186407589171246019420985d30bd2202c3e28a21087e1304214856b123a146448f4bbb8526294a5d8c0f717762ec435186a109f2183c5de8397073623dc45d861901d6259c4b4868d0ba608cc5e1862312c6256c214806508262f1e21f85e9178b20143e04bc38d1a146428e896512b615ac55e8bc188262efe3ef8a010bd12ef635082ff0d96046c19186570d6e00f41fd824312be006a5ddc35901ed2ee640685e8976f251c47c4bb58d6e2e9a5d9ca010bc92ec6486886712552ebe35783a1011d27de48c89f697332e641924bad846617925d5c33d0682072c5d4c0cf028d2e9e498801b002200644114ba593fa13025d1c8050bc92e86164821304d52e7e0a185a509dd2e76164826a97371abc0474b99802e003c08b411b85fe0c8207bc89501ee1a44384811b114a22a42da86a30d4213e430786230c322274455842908261a642e985e91006202c40787c50bea2e5e139843e81eb184c3b140e581ca03d44fc4b95873206c25c9c6d715f328d426d411b8d221c24178831111420d4c44b888f0d461a841bd82310a3a183c44e88a90826186445585d30bd2200c40687a50f220c64079888b07322be408d4b91882617a25c7c5630ad21f3a07bc8950e1203dc45284a50d42183c35184f9171e229c297889d0c3222ac454869908521a3420985d3171a17a4401880b0fca1f1426d843b0afe123c2e54b8f8d422c4635185ab10b7188c29c40f791221a8430786a309f2146428e88a7113a186445588a90d1a104c2e98b8d0bd2200c406880b148a1ee43e28a210ffa03dc44b839710b503de3078891113e214444c80f7115e296436583730736191c447888b0dd60b540ef8b1081ef1abc1d086930db61b6431b863101ee1d2624a849116f903de2c484130d1a110c031805f0e7e2df43a48569157a12fc2de84a903be03da5c6c233111d023e34a808e97171a6c12886131713174c2fa4acb8c2e104c5654b87807206c247cc01111f1262e4c5835111592e160e381cf0abd236e00888da97031c444b54b7d8b061624529498b90de0d444c5492d8522176c3a342d785ae020415748fd91fa00444964b2d80321ffa593c4a909852c5e38686f712d92b8648c86cb0d6e27de00d80190022207a4c6c01b0032004441047978f2e1b624c5c89710ce0d2444849878d620d7a08dc3990d961aa435b836102e606b40d780370032046a433c70d10cd260e01c882692ff147434f497b860a2c5a4bbc61716f925c638489598c321a82496c01900361eea48ac01b003220b247cc01b0032250a41bc01b106d219e1cb886691b7006c00c8826917b1c34385896491370a3c503487b928221ce38686a290df0d341a7888c90d321a44598377117121a61bc838511e9219e012885b8cae0fea42ac1c501ae0522422c68109a11afe35f855e90830c1c1e38ae0907f01cc24e80c8907b01a4064483b8baa0f5241cc68909a9062e0c5846e906f00644184835877e27da419c69d1701007643d801c905b214c4164827910e209a411c861104520864338820903f217c40f483190e625da40ec8771039206e441881a902b215440a47ff90fe1ffa3f9c8890fe51fc642c87f08f77216c3dd47af90da1eba238c6b716590836244820c886721bc238440780a6101a218c489086510be244842e8857122421843ff89020ffc215447190d211c200dc01b08e10046008847080330064238401d92fe0072416c89b0039209e4c5801c904724b400e482192b2007240fc915003920764bd801c9037261c00e4815917a00723ffc98300391fce4c6801c8fe3236c00e47bb91f200723d7c971003911be237801c880f101c00e440988120072202c4050039102e205801c8e4f1ebc393446b8fe611aa04cc7f301311cde3f987368013209c004474f90721d3a395c83f0e551c7641f871c8e6720f439942118f7608420ddc7bb037500b63dd802c8ef71eec3bd47838f761e0a3e6c83b0f991dc642087708ed321043b4474190821d023d3c8410f4d1ce63ff87388fdb1ffc3f647c58ffe1f123b5c82d0ed51d9e41687668e8b20b43a247d3905a20523e1c82d0f851dbe422876e8a9b21142a64747908a1d1a33ec8350cf91f4641b867c8f9b20cc33e4771906219f2316c81f0c591dbe40d862c8edb208c316476b904218b23b4c81d0c5915363f8854c88fb1f4423e47678fa611f2235c7cd08d508463b882108e8f1dac10847458ede08423a0c76d042106ee3b481ba8e7b1d9c0dd40b98e8a02e239cc747017102663a080988e671ce404c47258e7a0262016c7330059002639280088e4f1c9c0044a0986fe282221bc501086d20be346882e95971a3456547c9890a1f22591c40316452b3e3468b269547) (ReplayFast.packedGroup 6 0x1a9264ec4af0a26134264dc09f00f1326638c8b128f8f18643e34c1586060c144a14b4590f630523e3c63d0f8e2d1430585dd059209a250fc6db143e16e264bc69b024e10a45a84c95820e135a649c6ff0d412f162f18bc50875324637f8a0a991f1c0455c4a7f8c4a29fa646c81113fa12fa645c703143132260e68148990f1c0c3514c858fa61f7a612c57f1849320e2948b1899030ef43c5864f18ff2b543778683039a2b9a63ec6ef0d76168a5bbc1bf03862dda5e0c5d3178131ee1d38a5298f300c401e828698ef00d4020828698eb187c3054c73859a0f5a4a3c9470ff131c628e8a88886f1ff421b84be98df04ec57284f50d121b9419f4b7796ee0cfa636c6530d9531ae62984e2823f1c2408f4c6989e613bc0e680cf02892d0627a84f316821a240e78b78946f0cf41a0839f024228dc36e4c6789d61822526ca4d097d31361768b1c8d5b1aac3564c11894a136a5f6c43b0be2203c3df497f895e133a356c6ad14a5255608283229297136c46ac6790be11f6e08584d3006a05b20a6c41f0fb5047e08f8941029a22541ac8a0b11a9251640785f090c7188c4bf40f5846a03d20a6c14d162a25120a6c14d12b22542072c5630ad203920a6c14d143225220a6c94f082605344a6850710c61a843518a0b0a4223544a5869908521294138895509b509c630885d304e12a1630f86a0928f27f4261411f9822047c0a68bed004a1c3431189470a721a8a4a3c947189a2a12608cbed112a00941cb890f0c4a0d5c46a4bed929e00945f688730a5a252429a894508262c3446a811f1296129427c80250c1e218c34c84290ba6304426d82718fce1fac40287c30fa617a421f82710be93046012811f0e1a05344aac57f12aa1ad45ecc6470dd1204e2f8881710261fb442484db0cea308a08fc70d023e2aec44a411f8e1a1a8c28e894514a22524012894f0c4a05344a6894711aa0d441ab8929121e319c1cb811b044a30ec2b08bd882330464006811e956331a46088b5f03ce2ac41f94c6983ee0b8c1fd4c6781ba03b44878c65872e1c8a631c56b094a130c26d887b93fa1f9a0a6c70b0d421c2c4a78b13129621ec4a48bcb0a5e25140a68bec97971c2c351487b979614941ed887a98b71c2c50c4bcb97961c2c350414d8c2205325e5c9410e16183c589894b18aa25244a78c5b12a22f2c0a6c5d3094a218c27e814d08261584630c5e318bf2ad425f4c5b8e16187c35188d50a660d6444a414d89fa10a434c84a510c6174c2098acf0bc6200c40587e50f8a138426d843b087e15fc247814d0b8e14cc44a4c558e1631725f6c61912a12a165f686ca91f31f7c5008a8490c7315462d886311f20404089894290c7218c4a94c5d8a4a1a8a431c70910c6235447c894f0d1e1a344878949021a225462e839706b2250262ec947189a006c35b86ca98b7243c347894e90c7218c4a94c5986062c2a431c6250d4a253c34689490d1e243c47c810d02260404623894306060c841cb8941112a218c289834f161624a2626c9471899315e35a868a91f323e462ac9490d1a253a629c7ed102d314637b86ea976f2e7452148f991f212c45db4c4f8e121a8a623c23f047a250a47cc947188e27ac47c4c4792a6251c623852909a231362b988f898970bfc19186c70d45312637b86a2988f2edc4a789530d1e243c2b986b708461344020852d18362254494870913d20d3c4a04c25984a1ba2622c16f02da07c408e4c438a2628ba620c2c905961baa61fc701162530f64fb835315f530ee34684130c2e2af455a85ec98730b0c10d829e957f0b9c55f4c37807a045a580c307160130d624c8460900f1a244034c33899e134401f842298630bfc1a04c2f895612b44fc41b9852206e2616c13b149530ae184830b080930a60928123140d309e33d84da984b18bc2f84c238d2a161436b4c21872a0c8a606c8c9021e303260fc8b7021e208a60ec10f0f5d2a8627f8aa098370bfc1924c1986a20d644954c17860a0c0c4134c1589fe2d9a609c7030d4130465af83f4981f016c53785ed0bc6089433c832701ba13122a6c17b0a99303646480ff1035302e2ea8bac904b209431c4c09821e03fc41842b385661f22603c6310be1301633c85f498071f2c2eb87209803186c5ffc5dd04ca181a31ac6350db12ff61de833e86cb0c1441141b9837206dc1b24bfb9356260443e8a5297ef1c445fb4bf9896a1a2a5fbcbdf13d12fd63f284e097030fec5c083f497e70bfc1de833c97e315fc36d4837934620da5f7c6cb122b1adc450801112292fb635b88f897d71adc4c64b2d935a006c0088b2c97d312642e54be78d6e27da05dc0bb07f5245645086b712292f962b185b897c70e5c1cd88ba97c31024205868a97a711fc24185ba88f3130c23c84c490cf10041fe84c48a8b129c2a284c28a9b129c2b185830a9903de357858917a5016607b88ed00b2234c437886697bf1adc57dc8e115f5219e02c88d3111a235c433834b11a12f7642587d30be12f6e3e6884880b32384471888d11aa016446882ff17ae1c2435086a30c1e188c30c88dd11d223ac34684130ba62f641cd88b1164a13e426284c1094a239428c856b11cd2f6638482ff02361b2c19186b7007a006c1214bd781ba03ac191839b11610166471888d00b20d5446b4afb8022006c00c87f080b30bc407686910e1a)) (q (ReplayFast.packedGroup 6 0x356c0564da184ca0cf26cfc3491279367634a891c99a33344488834d1219366e07688ac9b33148429a842e80c7018c5954d9786020c8a593c573174d037e06f8b269b1b2be40474c1f864e0c841818c1e976b2ed46c64d958d0633fa414c71107e90d961818364813302644144d9387f60fd417488089b2314cc3534d8f85ca234a6c6c71113d215d45d34b6b896e2daa162cd33067a088c16283d6871f04141c74a178c46285a6c5c71918b9362630586050cfe177456a8cb504d136062cb851b0b9131a62578a2f18d20734690800d02891afe2998a80830f061c35f4d5780e2059a0a7c699029d30be00a8c2e81eb1a3c07a44eb8c3e13aa51bc695146d346e3468d1a99ef33e467b4c818cba3202654c61d1951303e3468c0e9a6f1a646c0414f8a0a053a1fec3fd1a6d1d26241874899d31a5467445e38d1a178a614c0471851162e241858a97271a545c94b7d89062df246ac69911a931663428d56952b142c54a4c2f802e3162200c401185d325e1378058954f347c5534b0b802a2c2a5bbc4fd192d1f1e1e78b768d671bfc3e341b985f606e22a6c6b30a9924b617d892c9637184458d4cf58d2e33d267fc70719fd2ebe37a8bae97ab2f5447648078a36201a604c111181133660288cd888a3014c2284c1586023052106c053041910c602984308857014c2154d6b937200446b54d878a6230d210dc21b04d536162a785a8990b174c34684a5085213f420985f5190a13126c1c2331215360627e8429094a1a342e98611082617a4401880b0fca1f1451084e1087e1314090805501ba05b26bfc43b0b5a12fa6bec28b057a09b26bdc109047e0c926bcc8030bd135de2628d75862e17a26b9c80f171135c60898324965f041c5974d6f8a5a2cda540c6251501281e02f8a069adb05240b74d6b9372006c00c87f29ad3270c25789cc9acf174c30885e487670ecc4f7836e9abf0bfc1cb8323068203746af4c2d89f214342808507115a273461689c291ab1f9440788d509c13596185882680d3221c03a8069085634fc4134b7f85c62dfa6b1c239121134561d8830706792a7e1308621153e1a1c13086211a2935861c683f49abf04840a84d5d8d120cdc27b42a7854e097416e8d5d00660a126aac3b10d72355252dcd1f14b510be029842e9abb027c03c82a696f32d7c5bc80ac9ab70c1c12e83c3067935662ee840a9aaf133c268803f019e102a6aac38d060e091c0e2833e9aa71a242774d518e1a0e645584d4f85c601a41454d4d924a0d2c49e4d4b9a9224341a888d09a930d2c1ab88d2952b07642b58a951a8f03ac5664d45872213225c4c61117112c2e00b8b0a8edf0a4c3b74d438fca136a6a0c1c707ad34fe25b814109ed13ae27586a483c712540f185bc9a7b12542dd4d3b808220e23acc6110ba61d62221c495088534e619785f49a6f104420b89f89a6b104c34685e899d31614674867509b5053e21484130d1a18442e9814e9a231bd4688414f829e17d2699c34103960cf20a7c811102e27f43f68aa1029e2d42677c1cf09ed279667789e5112d191632286609a63284c2f84741869e24ea129c2f70ba61a6c1298291045a17d43a088109a5f1384696c7ed0fa134ae1fd83f3077e079a694c0350505349e3f6880a96371a3458d4d258966348c34483249a4708f411f84089a43108c2694d1f809e01441a04d1d84ba0f3419e4d1b8c22174c209805b14de2af42f480dd044a0c9268cc28500660a22585c30916152a961848aa4980b30142704d1784c20d020e2c0d703893456682833d051201d45af4d138d260e9431b86d8928f077c2b5894689930c0c264438f871e0c8a688c3730722047c5d783a1147d343e35c830107220db2686c3950e45342e38b89689a131c5c4104d0789a2133c08084049a0b013402882889a071fdc3f2875e9a030ec41f94cff877e19043754947928e16e267ec38d07e527964f2889299e715ac50f4cef99de33cc4954cef86aa33ba67dc81f06aa208267cc48d09161ba267bc0ad10120fe40e186ec99eb0bdc1d4833099e724441a5889699e30e441904cef93ca2432676c077051533ae03a828a99d31bd4047495387220e5c4a983a112d5339e2c289cc838b07140a34ce58f960a5c3924ce38b261aec3764ce18612337e132834099bb01ec0b74cdb82d600c40b74cd98bf610aa66bccd511ae0d544464cd586a60d5c44b4cd399a2235c1a388d299a30d4c1a4892a999f00d42124ccd8612101a665c285017e0a1a664c0f301d2228a63aca8504c2187c2fe8cc918e92bce1858af298eb194414444eb84c2187c63a860709d61a1c1a04cc9809a098430f8b6518ea182433f86870bba0d0419e8be103960b3403480ac998f1c24542445188a210ba409c4290d2a14042c288130ce619e45c949f3837a27ca46dc9b511b5331605480ab07b12fe635d8bf899870dfc1b04cc1803600640088433061e2f8253cc52314f1178e26286790bc532fe2b285830b71300e2ea8c02997b0b8c16e8b5f015a32ee09b8342997304cc5464cb7827614545254cb58c860efc3754cb3823e254a658c2d1195f189c1454cad826e05ba655c171037e05b2654c261051205c40b681bf157d171637c85c4994f01dc22f41e783ee079a652c13102cd079e0f380ac95bb2b744874ca38b2e1c1638286e89943301426d4c9f8a26) (ReplayFast.packedGroup 6 0x336c0b68aa7007a0a0a275c6510d7e13aa328c5591bb613ac290813b16821a9430f8629085513ae2ac8ddb1666187c13084eb15e6379c542865118ea37244d34de78ab224c45994ddb998a187c1308ddb126236646f2c6090c161a1c1a0813318e9378e3d2874a972319b43318b909b8b37146f0c96b1bbf0d4c4764b918c2e2e426eec4b511b536de09d8db7193d376e4578695114937664b6869512c5371638486a10d46371429086191989371638486a10ab218645994db7895e32dc3ed85fb199a29b2662ccc50d261a544e54b33915e1a4c455455996660c446a6855913c60d544b58dd91b6e372c1de8dc49bb32ccc1aa896b0ab21c1c4f14dd79aca289c4134db796660c446a68bd50ab2278c1aa896b077a09846db47ad8a2e165c37d87ac9bab27d454f47058d6a1c12106c60d041a181a6e7c61d1b9d374e67188da9ba3183c6e7c63d0c15250e1ba894295630e645584dcd8aea236a6e2c6b51b89372e4e6869913bd372634382610c1234646664dc78c7a36fc3744dc59b7e1bb26dbc33d0d0636da223c4d1088e13526e1c5a109e1370612e80ac9b7f167446d4dbd8aea1b2a666c30b199936ee0088019003620726dcc0190022006c00e4db78e0e18f456a4db58032006c008881a9b670ef42e24ca38c7a328a001c307000536c606781149b5f171c6d6c57111b536ae35a86f90d9536a620f84d69b4f006c3d74d65861235926c9c04f00a613ca6a4cc910d6a369255ac04f15692cce3848a0b16661c242ac8a5912e21a8c6c983571a92310c6d2c3bd0dda13a419f83430612368e620826a99030e646404d938296335a599c70914162cca55ac0510685246658d8ab5123135463238ad49a57274458d89d2966715645994cc5998a278267cc249073e0d0a662c699139d2bd637b8af49983270465ec6991375246628589189953258c34c89689903230c34c88c898d3266c34c899498cf319c46e861111d5319e30b86131335310e475869911c930f64e98c378d32271a615c9c90d3227625e4c9010d32241a5cfc4af18d213ca5b6cb5d16da233a050c0a11b452d6e0508b5a970302846954b798142364a4f9c0a113e52d960508cbc96bf02846a84b59814233025a2c0a116f12ac60508ab0968302845a04afd81423202563c0a11951079e05081e6957f028455f4ac181422e02008c0a10021006605080188037028400d4aaf81422d7a553c0a115812a7e0508b58879302841e4480981422022545c0a115f929c60508aa68f1702843c54a29814228a20cfc0a1033d20d60508834815b028405649b98aea26320c9c1ab036215540c949ad86f60c623f0c0350845156634b89ad127a1a4c4ef835711da098434a89cd0cde19c4331855901da26e43f0899d0a16276c48c87e30f220d544b58d15196629c453acd63063129c61bd8908937302842ac80ed0d2e26b449e869313be0d5c47682610d2a273433786710cc62754284861d137232cc1aa896b05ca2a7c142899d121208944ed837b1791156634986970d2a26b449e89df06ae23b44e683110ab20d544b582610c3a0b941428d19048a0c242ee89a6937326b434b893d0d26277c1ab88ed04c234541aa896a8ab326b436686930d2e1a544e18559086a35a44dc4a4f87320fea50ec4cf007e13424dccc33136b15cc46d49ad8d2626b41ab89b191d623843c049ad998e052c30c802519ad031e06080c7051124c630f86a48ab312ec4e689df133a14444988558934f319c1a047e1885a145c3f049a3807e1162498c42d0fc31f8446d455993be273449e8d6913862674563842d1262013c5178b9f0ab2153c34584cf09a200fc6154991938615ec46544758b7211d42dd495f860e0d02498c5dd0d0a10b42888ac7145e2e7c027854f18b124662098aae91c318944ef48a18c3e293a244c39b09111d561838ab285d708fc17544e58852136a1d9c3b306d9122e0f983f089130414391448789661022236c0dd18350dc62528585128d0bae084832684630484271422182660d0206bc391064502ae383848681530e5c08d8c370e4502864da89ad05d609bc050846d015602a438487810cae186431189b1132208c44dc88e101ae0bfc351822106e20e5c36283d714860cf41358017043e084c345832509ca132c25c43718d4613e417f826f091202ac054848b02360c8c01e824304260cf41a083d702ae0fec4508ba903a201946218d5f13461d541a2c8051635088635c839118da08841b740d793621a4c2e9826f08da246434780f5100624c465980d7076230f44af40d7860e1ae423680ab01520dac1b88393031e035c00b826b068924c635782f107aa0d5c35188a10a5a14844d184a5134d238649888e106922462470c93111c20d344af48e192621c2423680a9072e0fec1f9835111422a640f9818f04622a2c662448d8ba610a453a8b1a890f0ef437742eb968a2382118c6b50df233e2110c1a50645028623680ab051a23f459682a1053e30e41108215168a238450e8b65136208c40508d1512620d2453840a181560284243848d05d6198438489b494e30c8448c4a1d91c2195c3298da513622874118c373071a0e444af891901ea29c41184da58c3226d25a2caf7136908c616a8231055128764708b4512620d341a4895f143a24625a2c46d1a02257c08d8c3c90672d144194da39a66)))) (q (q (ReplayFast.packedGroup 6 0x221c1308ddb18a2221c29b80771ba204dc0f28ae702cd31461308d990c3e37925b2c97116c92ece37a88e511c622c42c28691176510de2528847109a27f43f6843694eb056c53a4c3d86a62492421c843175d2f3e49289c315da2ece2528558830f15ec18386b900ae169c46d84b1030d2d966f0892495cf03e40818d6519be209a53ac1f114e1072625b814101b6072469f4a4f847a08fc4134a2d84c20bfc2ee823d058919b626483230cda0c823edc5dd1bf519c6019804108b519be4e286951375198e080811317c1190e4b1835911c917165e789e2816f00bc6ce892680cf10fc05b806680e701cc376459b8276145465b87db080d156607989468583004400d8c50852b187463a8b41199a0d020c9c261068500be2ac8295187a221c45682c1005e372c4ef86930d36278c49e83bd02760cfc1a1868306121bb4620826b0b4228f4056411d826e2b9a05dc26116c900be1608559187a22b44438295005e1ad465a8c6913b628b449e869d139a2ecc08e84f908d2267420985c507820edc404859b01ba03cc52788cb026a0e6405d81928b370b0461e8887052a19bc3388663098a1f8c3c8834911da2d6c1fd837314e904761888295187a156445682c1005e221c35a8cb518d228b449e869d176612ec4e6864313aa276c33886630b8a0f044048d49026a36044768b5b0b360fec06e837307322424465811d047200f418c8d4f0f1e18845108ad91339360661e8a2d1b3d35262ac8c3d115a05bc0388c819b3e23b25d9c9cd1386145470145c58b8a00ba516c2951b6600ba336c03d104d01ce2d080ac805f0b042ac8c3d115a221c14a866f0ce2198c4f186970d2a24f44e6813b0e0a32cc6a4890913b60dec11c807309f2146c28a851f13aa270c4ce8413005e2abc5278a2d063101ce11c82950ab230f44568697127a1a544e6870519660dec09d8d49110e19b43388663190205bc0b58aaf00e2037403988ed063226743c686171765352644381fd155e33046404a4f81ba03cc0b388cb017e293a660c1fd03d6056c056826706852e466b28da1104d0b063888294805f30f44ed8559115a1a5c49e8695139a04ec14a8311067e0d0c6b2826111da0b045c8880b144237a456c802f03e6232a017c5610ad6232c1cc8103036200bc0b34c81910e0cfc1a18d6504ce336c634c1fd03d602b261ec2951b02352455c82951b0237f46e38d490a4230f42ac8df119163304012860f0a6a31a433686630d6a32046158413164a37a2640c5610ad632043654d498ab2371c6fa8dc31be235246fec5591b8e31246f8cb33157633126e3c6190049360638682948e0b04ec58046438b2e221c3828643145236b46c044eb8d761674374429589d61ad46fe8df1052a24f434e89cd0d36371c4ef4e03895e26d4619842d1b7e28ba6ffc13502d9377628a829a9b87224c34d88aa99cb14843534c51803220b22cdc16b02e204e403880ac899b1ad4628429589d615646f88887115a25ac6ff84cd0276166c4ef829506820d0c7028309153e13e428a851f0a36270c4ce8ce513a90a5614a825904ba156445684cd0b36277c09d888709f2145428f851b1386267421589d519ca37dc05685a11ab933962ac88ad0cde198c038875b150f232c079856b098628844058b1b13b51d6e0f8872f82ce131e08180f9104d0a5612e8559115a133409d8887098e01c40b7829503fe275214ac8870ab222b4266825d098e166c14a842b1bba2b92263c13b1bee02b43448dc2852b156445684cd027601dc0b7800319660dd40618295044a32ba14ac559115a04ec03b816f03e2232c06180af03a205b406e8259110a26244d9866f0cd619c433183190f0e1e3c3d2872f14421d6c4138dd7019603f41cf89c306c20d7c2b5817b02ee131c0d1847b0052339439082950532294a3adc077007a32ba2cdc13b110e09841a083431aca0f3c0358dd0899b13344ea8559115a372c44386fb0b3604dc3ad459b9b96221c2cd875b9c0601c46e844cd899a242411c89da899b15644568dcb0eb6221c2668a87026e381e0ae8dd1957e27c2543cdcb04c20d04343863d041913366e582610ab222b4443866d0ce2198c70281371c061334038899d085e276c6e88e071386104c2f4880d10161e44510831915b2037454388ca9c0f26d45a1cc33152f12c446d44cd910e15644568dcb04c2381409b8e030266273433786710cc6188403b8289018e030c2308171081a0374266831913861e3c27d8a96899b188435a82611c020cd420f84cd1686209a702c88706820d0c3288d649c0709846fb80ad0d0e190c1064e01954a0cf4413868918f2107c2694c958af632526ffcdf11bc137f637c84ea9bf709943044df189d632446f84df79a3e2a7c5454df189d637c46fb4df9813e082a6fbcdf71be6335a6fbcca906a6310a6fac8a50d3222aa6f9c521189137c630c8c9309d537be6f784fb0a0e26526f7c9bb0a02264a6f6c073150d37ae03980ac950f07c40b844eb89d62a1c4f18697127937a633786630826141c25f4a87950e2cf659e86930d2e24ea6f3c96d0d2e24aa6b5c5751ad52a1e30c85591b8a2cec2908a8696772cec34b8695126937164578697112513ae2ac8dc509d6278c44388ad0d261a544ef89cd04c2376e09d83411aca187463ac06b04c20d0c1a08dc918f22a9c0b3465180d6) (q (ReplayFast.packedGroup 6 0x14dc09d8ae7085609c427c875b08721a2418384f70afe24944658cb30742156221cc4bb15ce09c43ad843902c22dd40b180dd0a6e04ec21586f509f20cfc1a0839f049209644928989110a277c4ce88cb0042077c2b585590afe13dc69f84a30812130c01e87d90fc6016c4078a450f721d943fd83e3034616f40f182d108ee250c145860f11992e76251867517e213da21ccae704e21d6c25d8537027610ac27c84390d120c2c184830709ee15fc50d856b119510e657382710eb612ec29b813b08561bd427c833f068207241cf824904b224944c4888513be267441388cb004201ac0ef856b01e6059c53880af0ab215fc27b84a309861f643f1805b101e29143b287fb034616f423b89430ce61b5446684390bf1250e37a86d91a2618c45be48cd8ce61b542f945598ad6077c37a8a1f0cea15623adc4bb0a6e04ec3ad80f9020635941a0876384b2209a3adc4bb0a6e04ec21588cd12861a241858309060e13dc2bf89df0dea221c4138cb300d61abc1d081670eb61b6c0e881e5109e211c05687b9100a09741f182d105120a0c30782250ec6276a50dc6f5104e32cc03586af0742059c0e88a1e928704ec68f833f068229d40e482590592059c0358071081233bc05648cd919a0c1c19648cd8276347c19f834114ea072412c82c902ce01ac038894303ea02b2138cae71aee09c44eb89e1143623bc29a899f0c2a14b44e28521139e129427c8489119a15ac4ee868d1b06317a50dc9e304e32b9c27c827111ae25944b4896b0a4214d4296896312b625844d4c585094a10a426d896710f31a347044875973a30c2138c87519e614844e3852d137a129457389d30a6a265c21488e70c2a13e4481887913a21a342e98413046609c42f484db10061b4c4a2487999e621d429689bd10f21a344e8487990ea239c6bb8cf312060b546cc8cb30912231457389d30a42271c29a89970c2a14b44de84f91bea159c2b788791c1a306a43cc9d30852239c30a822510f221343f68b51024225f65218ba1186121e61bc83a10d5e21e44be89a91a261b6c36c858d0c62294c4e881db0ba6104c1f18a1b0bd137d66798d7710ea14844e3852d137a12944738ae713a614d44cb861509f237d4706c0dd02ae30c41248c8513a137d647389970c2a306c11289d118bf174c2098c5f0bd133ce4ea88759aee2b9c27c887511d623b429085350a5a239446e88e30b0a129421484db0fd221245d78d99196521d66bb8ae71c1e148429688750586386424488c111fe077c16a8d1090eb14d437a84f90912366465986af074221d42c28baf109a1fb45b28df503be33ca43acd9919660e8435784890a6a148437a84f91c1a21d44bc89cb132a230c0ef856b143e240416a83e30f621edc52287fd1a261b642de86310e91383e6bb8e0f091238544e18e03021a077c51f87229c330bfc191832101f6042408681571062084c6184e1786e60c8c08688c1070a23fa70ac9cd0a2a270a707c6f51aee0bfc57384f90912232c0ef856b1c1e16142528a3f06460374709c9471c231a344ed4e0f8912232c0ef89df110a26244d986f505fe13e44e684691c1a04ec4ce8d9918620cfc65982c9073e1abc1eb826b1a92083c06e890905aa0f8c3d887b30f6e291457487fd1a26078c5044d9985fe0e44191832102ae3662706c2ff06e60c8c190815718622e8419f4d999862084c6d94d7795ce13e46bb891112d625744ab886512da235c4b289690a4214d4296896312b625842c284a50852185434884db1b321f9a6bbcd77123e0d4c4734e0b8aea36e26bbcae709f235dc49289271246234429085350a5a247448b891b0b0a129421484db12360fb44908e09882609c2703c30712be2e7419f4d7795ce13e41a988ed11de23ac29085350a5a239446e88e30b0a129421487090d22136c35088e90fce183c2e9841313fa20146bb4e03919614b446045598d2215626fec393030e14da161c9cd0a5a26ea10dc2c3043537ee3a8812c9beb232421488be9bd701346f54de991e20e1445a4de5870622ca6f0c261186204cc09d82ff1a660cf468f8723064a0e4411e823f07ae376e2058dc7859a08326e1c0fb021220826a4cd49064936ce17f8d1f07221ae43918da181f604245f04b678ad603cc5b34d9d8206207a69ecd1f1a662afa36bc58504c2023c36b839f0c5e0cf4343820c83bb077469e4d9981ca259a5b2c58518210bd617a812c80430e0c0104acb8b4a13da072c413100a27f411a80e49287250c40f40e58bd212f456585d50bae039225ec413100a27f425e8abc83ab07542dc4add8aea2bea196cadd06ea0cb2573cae705fe2d941308c511862360609981571a9f293c1924b6595ce0bfc27c897113aa25ac4f186f516ca232c0ef8d4f08d229f42c2856b0b721fdc3f28a450ebe2ebc0908cb31862099466f80d69a9f2b9c4b889d512d62d9446581df13c623b417f8d4f138614540868323139a28fe1b986f512a60e444848cb305aa28fc5d74d4f85fe12ec29b813b18620cfc133826519be0c8c1928d4907220f5a6a4c09d0382059c019807a99bf03ec084882696cb12245734a358b0a2e6c51a875e95cf2d94628888712d62b9c28a852b196b10bc130861d0c121a1c1a08d331c0d2b9e62889e313aa1bd427c8ae7119632d42348585179d32d6628888704c2376c29b4ae798a2) (ReplayFast.packedGroup 6 0x1d545388aa7018a189c1458461007a10922b4c95f0ac60d0a02bc169019a01dc4ed8b1d025a2b9c5918057020e15ec64a84d1108a107c34484b102eb006c5f04057924a0fb403b8ae713be27344e185d3094a015c65986af05e22f6c5d74057860e356c35c839300ae02b40f88568819b05a40968329029610ac4f689250b3627340ba80cc8b37276c096842b13da24942cd812d192a103421586f50d1e277c4ce89cd1212174c61686110852161411c81c91af1166e49289df133a27344e18d631a6d08ae09d84af151a166a066c9b3131222144ef899d1966232c61680cc82eb161421586f504de0c1c4d98989110a277c4ce88cb185a10a40ba812104560cfc3328669073e3632591c13b0ef227b456d8103080d2c7602780510146029455a895f07ad2b9e09980f902d911ae4ce89c308d632ca54ec2ff14860cf40908a77849229d222ac48905fe347c352810d1896035c19284d709a201042598409042634cc19e83d70ac6027c0b8845500f508c627d8a4883931f9411881c894eb1d64280842918d5292e3848a18947f127422f416982d228e60968c4e946b1abc5f849ed82762d020b4c9d502d225aa4c6c5731319233617f813b0f0a2d0467080fb0f6b0424203416982d204b44ef88ed14360bfc4c189cd119a04343da48cd930627342c286f51386122446581df0ad613ec2dc87f7148a2ebc4668cb293070bfc09d878519c2337a466c2ff1b660e4435c8321002e003c2ee8215119a1a2c1b7855d0971233609d8b4119c2101a0b4c9d502d225aa3e5c47513da294a3bcc13b16821e140b687cb085505a63bc88ed02d2043461e41698bde04b40b489cd187a0bfc3dac323091228fc0ef88ca8ef3260c46686f511da270c6598779139a161427d8baf109a1ff452488cb020a30f23bcc98319660e8447686f5025a04ec50d82ff091230c419f88cb0492158c484886903be05bc16a805507c61ed44ed87790c2608cc13a4983919a037437a85ef025a260c4e689c30b0a13ec2528a1b0912384c4654a1b987a23b24c1c30702762d0468f8e0712be0cfc2158017001e098c10983c5015a37ac6788c44919b04b46ef88ed124a0bfc24487850646232c4e681df147d1f2e0368ccc8f0b04ec0b6816b017a29c20b4c13b02d1061e1c9818682d3292c257842b09e21344269854f089616940e181688ee72f3c465472f8b062f92138c689199a2b92096c27115ee04b44f146dd8c4e2afc58246ad826e01dc55f828905160ce419b8671093a2a2a32cc6250ca72afc14445f98d2203cc631412d825a2bdc1384563838237e41eb446b975e10a442687ed16c90e9e55f828a825b04b44ea43a5957e0a0a0f2c71d0ee609520e4ca4503c904b64b5812d05fe09c46c081c885770aec1924375847a08fc41842bb847a08fc40e41c9825a09c457382bb0392384453e42bb8dea13e40e48a7d0a5611a42c28489119629243fb8a45175e0aec65941c993be1bd417f84f9085626740e489cd0a6e161421484bb021a0c8c1928a4f121229dc0b984891c060e444a98cb317361abc427884d0f561fb46138cc283930bfc56d8cdf0392353a16dc23f08490aee1c887230992037407d8109102a20c4252894685630424192412d825a25aa0f2c7e5101e136c33a86790db633e42fa417f80d6040c1e1816703ca02b2096c27104de2b9c27c82bb124a26cc4c4888513be270c53e8515133a0b0c2148585025a048427187e910922ebc65981751bfa232a0bac4290b0a138c3f488490fca1fdc37a81df02ea32fc0ee84750cca308c36d8d130c6231ea096c9c30a2a0b0c2c28ae713be29f44ce8429110a26244d986f504e213e4194814b02fe380c0ef80cd196608ac332866909b62e4c3f287e90c6218dc3fb8849197e077423a8c7b0db503361c181df0b0a10a437a86af07422ebc1788a1f109e2134425856d0aca1ee43d587ed0ffa1f4c1f1836109c6136c0ee8177019a19e4096422b8b0a10a418382db109a212c3f687d309b619e4214822a825b04b43a687510e561cfc31882b10bf10b6e1838585085222144c489b30dea09bc194814b02ea0b6c1cf83a7074a0d0c124846b0ea21cfc0ee87f7101e0dd2235c429025a12b426d84398fd61f4c1bacb8913b50b6e2c284290dea1b6c67486730fd61f4c115c22b046f18444ed422b963a17d20bac1df0b0a10a437a84e30fde1f943fb8cbf03ba16e423a8175074e0dd20bac7910f720e0c36d86770dba0f8c355863708d6294c3e58785037605d416d8199063208ac11b872086eb0e9452986ad0c62308a0bfc58504e213e4194814b032a10e465986af07422ebc1788375109e21343d587ed06c2138c2c080cd036e05fc54e812c8873041c1e18a390d720e4c52a81f5015a19643298d04878701c40f8816683930c2c0e442bb8ab212ec37a827109f210e403b85630242013c099813702ae056c2348585179e1d7c46587e910922ebc65983070d720e4c2b480ad04ba0f0c1b5829d0576209c1418dcd170d15a603b8627157e20fc58289830515158e1388559087201dc25d86f515ce13e449289b3110a277c2348585094a2f3c465872f05da0c2c18483071aca32cc00f81030d5e0e841ba8baf146a286c42788470ad2158c3d5877106c20334591472f868229d412c872e8eb72ad46e083428ab312ec57644398976))) (q (q (ReplayFast.packedGroup 6 0x416c8493174a02e23e8c585139a15fc44289890fa20f8c3db87fd0b7a1d244ce80770ef91f461688283050a0b3c0388077015a187451f47a793ce208a0eac58903a916e64e185b912d51d3e2648a9905d620822dcc823074613e43bc8231110e279c4848b751196077c2b58b93072232cc35785b919ce287a2dccb93072232cc17b86af16ea232c1c2856b03be22144c483a309f2052c28f899d090e276c20985b90b122e6c5d98b9d04921e9c67a874f07c61ec43db87a5179d1d3e44289b305a20b64169828b0e4a18743a789df149a174c25f8a210fa11e9e3ca879b0f4e2f3e3fe874b0b7a0a3c1498748973b0a0c14382d1157e18741f1813913be10ac3d885d3148a2e741ea4bb382c601ac5d0cc1706492e6e1128a4f063e0c6c25b813501b605cc66187a90e5b016c537872d097d2e4e2648cdf064e0c8c1828a4e96eb0e6c082897b149e0c9a411c231025a24ac4998a37172624344118b750ad22cdc27c852107de161449a4b93946e08c409688f3166e24cc34884f90a4214d449a892f127208e420989711276174c21486110bd2349c5b24b8780d635ec14582831aa6189c66c482387220c0426480d71af603ec4114b75916e2dd41cd897b047a08fc4114b75916e0e6c4bd8c1e9683140430a84291941179e2f386670bd92a361b58a8d06dd2c8e2578d93021a1a8c64e84d30d8e0c9c5188323008229061818404861b0c345204a97936a2a5c2684ae78c721f2441584930e512b7654b8b2e95a3006c1214ac98ae62bea1c9cac9002e0e4a1f7c56b03be1bd450f86650cea0fba526c4a5095204ba4c8c7d9097d16e650f85b90cea2932118c23113212b2635c830107220e4c1908219042a1a2c1b5836f096a2a360e3818e846308c46274a7781ae0dac19080fb021208544114a3f885604e427a438f86020e3a072c50701c928e638486cb0aea27da51bc12d127926e62b98db8935309443ac4231846214b4476812d046214b43da4947833212fa1c9c3010d72368406b4231937213e411888d712c228dc290853512c6256c4b889a912d108c61c984f9025a1bd411888d311c622c41d1856b03be23b42908bb311ca23442c284a5143e19941f7c6af128e047c06e878884630e4c0968a370a6a148437a84f9069a334449988b7126a24bc2c282310fee1fe452289fd175e047c1c8830106460fbc49c4a37825a1ed21c9c393020e14b40968a3719a223b251bc57b07362c241938303107201041214393872626e64b2812d126e0d344734393825a26446698393122204144dc4393825a264429a852109f20e4c668834d020a24d4497893307360c8c180811f12722ebc30b8413181e21221c9c8d311c60e8c4b88709072526e61cd83230d061c244dc8bb0932304b4494c8ed0f6b25ac1a6893c8f130c0406b47798dea25aa3b9c2250bd11b5e1808a408727237447286f511d610a45b287e910922ebc047811f0d520e4c33bcadd0d95166e482841311f515a61d183a11251121e70889c288d704845fa420d9a420104269416986a625b2096ca390042278a066c5ad087500860968169166e0082050c2ff057608ac1c1402192d6008417f8169025a0334026806b00e20aec10688cd04c22a2c6188d33014204cc0568a2d1bb50aee03b806b009a0434192823d090e3482106c169019a01c401082ff025a083407d813314e205aa106c12d02d2033403b842b13da00844ea807700e201ac02682ff1bde08344ef846b104e0964050420d80d60bfc40e8adb02aa0aea066c02105fe05a4096822b070603341308b1d04190fbe06e8374870704340b683251af6013c11e8d23080a134a066c0cd025a05a4010822b163a0e0c21883ee8ac713ec4e143ef85fe189c0c38aa3047e0a2a1c1c13b0ef227b456d87b486eb1a3456440cd93aa04b40b4842b13da2c74010822b05fe033414ac187149e0a2a115c0fb026605b20c3cabf05ce04dc5388cac819b277c30789db139a16144ce80cd0456037407d8295024204dc53a8abf030d0a566188adb04923214418422b995605b455f8121026629d40c3c2490506089469b8374819b042411f8cab02da2afc0908a77050500860b48af70042275202bca8d0216101a010c96b030e04b40b48057163a033413086f5124a38144e688cb004204cc2c281df0ac608ac280899d00ee188470083ef0512276c1cf822505a22a9c34783e302e21ec43d980dd148a1e2433b8318845727342c282611c0a04cc09086f504561fdc2dc8561052a0cf45c8868914390a562dc856104c2381409b8dd100e205540568b0f1b8d08ae2c287e5148a137c33a86d6841b34cc6e84187825a05a402b8b1d019a09840ca8e05139a048409981370456270c4c88107165e061c5878689041a31cc19e422b8b0a098437a84a509f6137c3f48849175e32cc18380a1146e01c40f8862f02e208340818d58819b098409d829480af24940968169019a01dc02b822b0ad210c458e86f5139a232c0ef83830ee604cc09b8a3f19660e845d7884f0f720f8c16886270b3528fe58e8d5b015a21163138a3e8ee701dc56d816d151a1ab608588268b371ab45828ad08ad31bd44e685850ac7270c27d8772845705a402b813b025a033403b816f0ad2097456d8779163a08ac2b1833f1bae1a2401e84f113fe32ba115c07702762b6c115816f060e) (ReplayFast.packedGroup 6 0x1d161128733860233c2332c6651121032e36683db0976032a355c68d0d5519961ac877c83c712dc0a084f08197078c065866506b22bdc473472f807a283c08b46c186b2239a332c9d501971b040f180010dea14240f080cb07360e441048665023e1abc1d086770ad6287c2c2835915ee03ac1c880590c861b1c4b8878110c623ac30788dd11d21a345e08acc8cef0e6c1ac8af71161199636080cb07220e6c1b981e303c2142437a8001119603ac2b5834f06b224f44a98cb3121223b417f86af143e15fc2c289cd01fe0c7c24389db0cca00c408b80cf01aa2bcc69f8b2904c210aa332c887110a26244d983a5049209844ef866507c60b44658828b0a822674215860f09de128c62f46658d5e1ec43d98a45125a2ba46898a090102068a1d2cd33074903fe17f8325047e08f45278dd7028212dc57980db05923502065c1e30d820004065834f06b217ec391811b007a03fc0ca8117002e2bdc12140ff869e0d642fd8723023600f457b88b108e603fc35b801b0fe117ee57b88d286e31c8c06883708b1300f4109824288e722c4384867686e3046c58e803d042a2f82152c4c9064e0c8c11f83050f75075637a858903aa287c3fc89fd0cc9032e36081e301960e7c1d183a106b224f465988ed1a1e0bfc3c480d10cd9032e0f181e10a121bd436085fb1366262444288cb01d615ac1a78359127a23b417f866d1212032c1c2848713b60dc44e68af3049209844ef85d308e6213c423884d10961ee43b289fd0ffa0f8c0d184c303aa0b4c16c8083054a19ec39d87450e3911ce1c2856b0dea11cc1f187b30f6e2ba44fe87fd034613043328a4908f602044a14473870a15ac37a82d908e620043fc876513fa068c260866508f6250c50f447385b20e142b586f50e5e29240ea85bd0afe34fc21584350c6a02142398a908ccb199458f45fb8d82078c2fd834f12f624f417f866c8e5b1adc47e45fb8bf623b2355c617097911ce239872c8c6b125c3eb87d50e561ccc35586348d831b040ac85fb0efb2bdc46846c182b22492300cbe7147117ee1ac81e3800222b439f8001115a078c27c8c4e8b73033c5db8af283c700040ac8891114e1bd43d3800102b222441a6889305fe22b413781e30efa229c37a8321007a16e4104888b022e0fbc00b80cf01aa15fc2c28a430682229416484f704d618042fd86d70d161a843608c9683c71cfc3c4811f0d5e1df445386f510a222641a688930e460dcc1cd82091116223c64b81df0ad60b5462583e31a2213e43d887b7114a0fbc52287fd0a3a16f444e81e30922250c4a6c9711155208e579811686e31bd41b847d1873616e23d3c39b072208243648c968b7324542dc479d85aa223a3bec39f07460e84449811f05fe290c19e839101ae0c840678213007a20b215ac2b50be505660ac80010ef3335c57b896a8e9b12a41ea473f95ee22320acc00102b21ce657b8cd68b731c24249c6cb070715d4160415980020d544564001825a000449f896d02b20d3414dcaf711dd056600089e2800f03ec08487f28003000411880071ade2752003c23102b22cdc0034159800204b449b823109f2001c2908535138e056448f829b129a27444cb89bd094a1abc17b868d0586331c4e942c3885218442e987711a5e204469c42bb860a03ec19241dd8992077214dcd45072207761758a99003905660008965025a0d1c49b400793aa000600082311ade25ac00082311ade16e400086f5046204b400381dd0586043449e83a302b21e244d98989110a2b744e688cb196616140ef86af05ee2ebc484884f109a1ee43ce87ab0ffa0f8c3a5836105a20b64169829302ee1f2c280899d00ee299c31381210512092467a4159821a12bc14d84d309a215cc39c873f16d60aec1818d5309e2364c2028159047e05342498283085617ec14542bb85760e0a39fc1c30b491ce6086817102d6013403582bb026a2902161c12d0b72279c48641dd86e6077408683230d120c04597886883bb37a459784b113ed001e00086f5097608c409684f90a2a14ac49e83a30586161439c81df000e279c4d98989110a26745c98391121232cc35782f7175e287c427884d0ada15943dc87ab0ffa0f8c661874b03ba0b4c0bb8bba800f1ce40ca8231000212ec2dc837306f2001c0868e17064e08fc60a4739800212ec701812d04620004295893d13ce15ec083839b064e0c8c11f8423107116e600082311ade0d1c51b45af82da048467a449382e232ac061820a883704d452740f781ba0c9a000c00115ee08c2000c9c3000225aa05cc289050e2afc18f8caa800316e43bc8823046204b41d187a7110e2dd45c988cb06e60e440ef83d31966242405c84fb0a0e27344ce807701ee32c41f187b10f26000207bca4f063e37fa000c077139a0bdc35781df110a26244d983a302961e945228cc30e9603dc36d8179051e0a442bf85af16d6293c3be824919ea04bc3a687510e3a1cfc041800105b21ce43db83e281731abc2b581df17260dcc1d18a1f0afe16144e68b6b149e106c3c980b88837293c5c98373110a26244d9875d0f620f8c16882d905a62e1c60b8827064a083c06e8a08817315ac35783a303be287c2c285890b060bdc44289891366052c3d28a4519861d2c36c8179051a0a3c14882930c5e1f441248cf5025e1d343a8872b0e3a1cfc042841b01e2)) (q (ReplayFast.packedGroup 6 0x28a40b840cb86e6037466f831d06ea096c11180cb0fb11b6e1ed89288cef15a424d455d80da03442ae86770daa277c36d87b793ce24f23b0cd7d18ed1b6e44380df09761b6c3a8c99d05b701dc29886270f66361c21882db0c4e01dc298828705160af455f8a29027304e40b746db910e037c25d8435085624f44ed8487172628d4387839119660bdc36b82c3139a1d4436d857f09ea354c5b581391af6209c5278abf064a054c0aa85cd0506127c12b80ac8ea30d1442342c3894a13f416146d789f2146c4e684a505851b5633b86d70ab919de2b4855d80da0f6c24d86771251126e437889285eb01c40b8406d8aba126c06f86cd07b601b41308b1d0d7e0bd44ce85310c4201dc7028289026e2afa17ac3db0d9a037c35f8b1d04c210d417a86739c0a04ec0998137085e18746e887db00d6209a17ac43507b61b3406f8b1d05e7146c65a406d8aba126c06f806d0d7e267403b80df0a620bcc09d87b685e7221c702816f04ba28a2036c55d00da126c06f84bb086a10ac3b0892513be2bb411b82f50b1a273427e84290ce613f425d806d05e50bd625d806d15da249424d80df09f2146c4e684290ce601b406f849b0a36273427c84bb05e72bb449289db0aba09bc17987d9100628da179c5d308521294194880f148a0f5417a8b891a260bcc3a8877504a919ce51c8673101e1b540e44237846e277a51cc7d91006276c51bc5d3082635d41ba47a1901e174c5c48c4d07a9066e27e841303351636443813b15ca381456d84b7081209745148cda85eb129419487e503920f545a8858d05e91b5e35f80de833734dc18b819a8abb01b424d80df0412286a189c0f91b39066e189882e80db034424d87a103360bfc06f86cd07b628dc58e8209133a157419287b104ce0cf41a082cd026601b4600882680db037c03680410c36361a2aec2ff0d9a0f6c082810901f6337c5c88ce104ca177409b82c5063e08542ae83d7059a30022aec6b90dae2a342ae836e858b0bfc1624a378412277a3d8c531145205ac0b881371bd519fe33f85dd1af62f820cdc0df03360f6c36682ff0412277c13083410266293c6f08733145a337a162c7330589066e06f84bb0412277c47689db090e1ec4484823305aa122446583850c2e104c4e684a509fa17b4406880b0f7228841f184c5033612fa3d8c51b13051e8624d80d10ec21e8425d8a3701bd076e1c281db0f6128de14a899d121223b4298848713b6174c3098499128615fc51a86db108e20145d64a358e1e1abc6598391141f36b45e849438e1e36ba36ac6d50be11ec616c83e28f431ec4137876105fe0c4424d832901be0d6c24487a10f462e4c4658775072232cc35789a3128627324d1c2ff0a3604ec3c28adb19bd250e4ed84130c22174c25d84871366262425284fd0852250c19282250bd2317c401856f0ace203c603872a928713f406e8cdf06ea1d1410787d904aa291468947b18ec2126c06887b090031e14618833f0b32337c131c26307ad1ec6484848911da221c3d885ef086a10ac06f84bb090e276c2e98413046617a4401880b101e29143e287d51a6e27341c98b73146a32ca3eac4f90a3627342148b970eb11ede21887b38c4e2a0a14ac2ff110e267429880770c4e08ac14a47b18c2a23b23d3c13b16e630c42138a928ec319dc24d4739894a13f4272449b893622b2332cb1d067a34cc55f80ad059a198207bc22501ed126e1ed849b0e72224224dcaf7129a037c5e5852f113a1c2c58988a5111a0bfc2f783a3024222a4236ca4306820b24124826b0e8a084c23644398e2a25621d1c71516422c4c351889d114a13e4454842901af21e45a840d181be0f6c1d180d101ae27944868cd30d7e24f206bc3a101a232cc1cf83070cca0cf41cf83a1196619dc50d8755139a2ad406f824904b2098412e84310936277c4ce876104c2277c21484fd156a097451482590492035c413806b02ce048421c8b508ec303744ed87458c22321224dca29143614c403b8cad02e205bc05680cf0936268c41346778412037a332c3db1122335c2b4caf71159035e1838133067d03461d1839f01a215a4449830107221ae453b40d187420e7c06f82ff0cca0344104895319660bfc06b8cdf0d7208541b540d1912a1e241c886b91a1e00f41b580d1042a20b2332c2ff074219944a983208ccb047c1c8811a8c6b13f42148b5118a617da2deca4f11d9160e458823f10290fbe2e9861317590a36018803f186908262998bca83ab233c11e823f0f75037e02c880111ce2bdc4ea40cb851a378a02cc6cd07b60564000805901631994492405981961f5402c82090a12078411286f509760d3c3d38989110a26cc49e86af05fe0c94190890901ba0dcc1cd88cb0ad6075450f8583090e276c11d822d01be0f8c3d887b30f6e291457489fd0ffa068c6a385bd010a02c431a40df85a60b6439d8a090e3a1d8402d80de8413016436683db000222b202cc8010e8a1f54065822507b61b340008a0f069e17ec08d839b0412016457b885680b30d3c2fd811b15ee14241ed84bb0cee0fbc2c2856b069e17ec17f811f0d5e1bd446c80590c861b1c4b8886311d623744748d1b152a212424a84911285283e40083db0d9a000439f480181960f6c366800106b220023a2c74501951f563ea80ca90032e3445447d5874208943d3c7331965) (ReplayFast.packedGroup 6 0x55607584130a16277c11b85d3005a17a40aa880b15e628841ba89cc80bb052c36684bb00ba09840a7405d81d6104c285890902961b3425d89df046e174c0168155029d00b6041823b00ba00b45dc415582aa060e3ef8a0116350556209824902aa26cc4428989098213142b7856709520d1439388110f9e18c436f41558ba608b44968d78829f0bfc19e83411a66033c527866d0e660e6c1eb8117057e00c60188282827b189c55f80d104ba0a1206cc13d0306036a068c627157e33ac05640cb954a375a05cc06d06b20d543be8af701be0f6c0368359069e17ec5e5852f09f21c2c58982ff17ae190c46e84a512e223ac4748429029e0dd412487d908d60d02036c0df01a222b444381870db624f44f38b9302aa1874036899d0a6201dc12d80b880db03440c386db00da055406f893d13ce276c4568b93072232cc17b86cd07b60f4c51a87b5110e0f741ef86f3086a066c06c80cb047a0b3c2de40d98db6187425d893d13ce121c5c9839119660bdc1ed87b5110e146c4e6842f094a06742de831b13ea036412b86090ba21a143e680db0f52291a12bc15d0262194a06cc63f145209e42ff816701b21b14345419d8c3a0c945d986870516192c302419b927a279c36d8b93110e0c7c18e415581be03440c386db127a279c44388ad09761d440aa80d113be061c49e89e70db622b45c9839119660bdc5ba80df146a0f6c3da8887097610d421589db090e0b0c36b89cd16de2afc1a28795033606742de831b096e2dac09a85910322036a0cec32514720a0a0cdc24919ea04840b6806b04f22e820aac0d113be061c49e89e70db622b45c9839119660bdc5ba80df146a221c25d8cdf063e276c24382db133a10ac16186d7139a2dbc55f819b04ae0a0c0aa84f50b22236a0cdca29157e02b424f8b7a830f01b40688887115a0f741ef83e10de6037c1ed819d1436061c0cd82630a6201dc56342639436098444382f30ce5066e130861d110e31e46b283411a6605546e8418781a20f6c06f806d0de60f841ef83dd033a286c456818704c626740cd89da84c714c403b87b302da04ec218419b80da03444ef85d307b6037c37983e107be0f740ce892509762bb450d88ad086a08dc209819b08560c5c18a85e9100628043f28263139a146c2c64263894a1ce4368867c830f037406883db01be01b437983e107be0f740ce8a1b110e22b44ed819b133a14c403b8627051a35940c38aa8833701b406889df0ba60f6c06f86f307c20f7c1ee819d124a286c4568435046e10ac131858d139a10a40cd84fd06ea1b3c4a287d884c7174c03680d1115a037c27c851b139a10a41ba87d90fca203c39c86d30be1067619488ad0d9a0c44507839119660674137835b0f461e7c3ba8263058a3782131c9a3139a129413782ff121212244658a35065226cc4c484bb13be0a5411b84fd13b6121c2e9841304c60c941128c5f0bd215bc2b38a6f0e360a4c318862c84c7174c27e842901ba337c1ba8745041e1f6412a880f056e17c20cec6cd04c60bfc50782c5064a221c0ce899d0a62186c24c87b1074e18fc19e82bf0cc1067647682ff1212276c11984bb090e283c1628325072212244658887086a104c30b83a3130610bc4e684a509fa06741d3c26704ca28a4121803302e10e8e4ed88ed0c2e104c21a82ff121208cc25d8487141e0b141c88489119613e428d842f139a12941d1819d867a34cc1eb863f0c1a17442f4880b14422b3c539819d097d0e8e28d89cd09f2276c476861708260bfc48482330976121c192888704ce099451482430066059c0908137015a127c6d685cb0afe1d7c69385ec858b337c18f82650bba0b12131c9df11da283c1c88cb305fe242424488cb146a26cc4428989110e1b3425d89db090e0e8c2e98613046626742988499128615fc13187850f62273405384a50b52150c5d68803101a29141ea87830dc20bec17e82af0c62020c04289f884c7283c18f8cdf05fe14c424c89430d9a1ccc1d3813b0b3230c4131833e874f0bfc19081090a62126421886c915de057c212845887470bfc48489db0466184c2e984bb090e122444384130bd2200c405880f0f8a1f5469b89cd02761e9c1c9880081a301b437980df01a20e8c06f86f315710e8e57b849a81a30f6c1048b2115ee25c4589889d19ae223445588a9114a22441d182ff024211b2036c0d100da157433b86d50f6e1b6c1ed87b5110e037c5c9867f133a14c4310807704b60a1c14485bd063e0b7c1d3425b80ee14c412f825b1452337c0b8467f927a1b6c5c9839119660bdc36683db07a6276c3da888701be1e5c065823d0b7a0c7c167c3a704be18fc16f82a385460b3a1d3ca2902e205ac03881310159032e36d861d17260e44659888701960c741928c17100e01ac1d3431d8c3a2e4c1c880fb19be0c7433f825b04462c1c14240cb886a1b6c5c98887085e273406583250d0e305c51b8608819713f466f85dd01951e5e06f870f127a276c20984350db62e4c1c88cb305ee1abc4848b75119612ec24383db0f6a221c27c851b085e273425287970b7a0c7c4fa862f0db2213c42387ab13fa330c4a3837493eb18744fa860b04be09e45148ca501591e5e30e8b93072232cc3578bb305160a1c55f824904b607b466f832502ce1a1c090860519ea18bc3cb4a3980d6305a51bc06b04be))))) (q (q (q (ReplayFast.packedGroup 6 0x23b223ac0210163052c1aa80b0816f2bdc05b43718cd2136a05bc12d016e0c142f688e2860b00fc349897111d504b61ac8020816f0dc401080b719662974096830506b223a446f885711b22394473869503c21bd42c28baf109e21343dc87ed0ffa16ec23a88cf092a0ddc1f182d312e223ac6338429102616042718631177904b662a812c8bff0d4445b45fb8022108a096c14b025a14e43668b3f198a17ea096c6cd025a17ee01f835911c502e635b8836816f157405b86b902961b341ed83910602112408d8723163a2eac1098662816f1b3405c80b7007e0d5448d40b982961b3405c8b3b007e238c2fcc351126502e61808391023602e4391437186e200822f6c70914a10dc6224837115ee15722c6c4f71476157a2c4c1130202209a2b7c02106aa135c0658925138608fc6b84567946219b226bc26f00421b341aa803f124a1a4c2e282ff13be345c130861d09ae050416f85bd0509135e1378d1704c218740a0819d0b7a332a182c305132e0c14281899488ab0d4449b444987b60d3c1624159805e05621d3ca1d1a0d0e4e2898b9e860b143428289c683db0c9c1908303181104b638a843916263312036c0fd0d59008609680210f6e04b4456806d0042249401786cd07b600042bb85271456221c1c98305061a01dc41386dd03da32b21c9c021025a286a186c10b1b510c16010812d124a01b401786cd07b622b400085270aee2d0a179c041080900260048dfa80db04b40108925005e01b44e1412d804204b418282f3005e1b341ed830c85e70f6c36682f3061b316c00042f38d9a1a4c34b80b712460bcc4864305825a0c1401786cd07b60c32182c0210726246a118c5210a6602dc000412d80421cfc1a9889080430c441c986cd07b600840968231138624f408686970add08c609680210d9a0f6c182823118aa000434b8b3d1142234a118c12d060a14b401086cd07b609bc62a823116462cea182c311072604b401086cd07b624cc34b800103921afc47141c9869a24ca096c0210ced0286088857b07361344344832280430c441c986cd07b607241d3812d138623b405085150a4e1714010412d874e072418883930d9a0f6c096852d0142315422a412d8d9a238c182820913821a4c09643a783921cfc45641c985fe0c441c986cd07b609bc0e485671386221c08683250f1216244ef858d1306171400085771456135c5878041074e2e4469983d7059a18343038449085d163636685150a4e17141184589821a1b341ed86930adf00042938a968acf0724137831107261b341ed8567041208c42b7852d08a915be4e0866f0a4223322b3c6cd07b61a4c186c209000107261888393114622b44a68c55114e1bd444c885105fe1b341ed8693142e1c243c087d1113a1a8c528860f111622a427c88a503be16142148813153a072431886370f7e1fdc031846d03660c34191879d1a210c3617f81130202132c5d5882d043e0b2418683d687271b341ed803f0d261a5c2b38925115a171444389df127a04ec4c1851f05fe345c6708c31067e337c1338489072615ba2b3c03f0d2e1b342b389711666331429086a30d4a1c54311842b13d915be22c83d68acf371449e8b3d1676148459f455d86b20d5446844bd867e0c8419184c9156a050401e8be089371ae41c8830106d630e41a143a1873625ec33643718d9a0f6c1cf83a106e2047a0bac01102e90dc61c886b905fe343c1b8836a860b314449841d592aa041418281d5064d1236623832681cf23b44568b931249039634680e4805b039c01644038a0e100a1f0c61107c10f4e01783d2868b1a641a2431789f60c5a18ac4fb062911b65e987ca81cb185c072402d882e00b2235c48515cd0dc617f8370886f140421b4459839635221d2cd1f0749115e34c8b4088071a3425e43e18d1a317a1efc6990c690f762018c0287a713ec2fc43a38d3229d21bac00b0ca10d960058c7486b71c6455c43458c22123218ec70f141d05fe005817e862f1a445b343158d2a2d92189c69d13510bce2908db685b71a643a242cf8e0e2de206cc30b01b10b1660c85fa85871a6439c414d8a56053214ac07510890a3634c875884c707f46ab425b809e316212bc105062508ee2bb89b8846f0e5c26442158e323642102c2ff06c9063e24483070d720e44687872306d62a6455a873302120854237818f014e27ba0cec04f028602b20c3c4a50826174c346819b030e037440187731835066e252868d06ea1f640c3c4290fca2d1c3d0415589fa0dd206fc0190022369a05cc589175501be22b8ccf08bd01761a88938807f037c36683db00da0d541ac834f01722494476893d05fe01744ce870f0c4e1264507839b1196075c01f82611672199201fc70f141e0e6c46580eb12a612644768627146a0bfc0a586cd097600fc19285bd047e01bc59c8af3139a10c421284ff08b6015413f86610c8a18bc36480a7059a1d6c102812117d205442bf8753148a1b82037c25d04ee191201fc70f141e0e6c25d82ff110e052c18f813d007e055408b403f807e01ba0aac09d0e1e033c19f8a71039e1b245f4406f8932189c037828d08b6145c218405d80da02e41ac88ed06aa24941a7893d12120bfc443814b01be1b3425d83db086a1c3c50789db090e0e6c1c888cb1966017419282250b7a08fc0aa8261067a34cc6e88c9b07ad) (q (ReplayFast.packedGroup 6 0x25c44b446cf92e232a2356c0011bb2379c29082ff0f091a5e4b380dd020a22ec1048965159a1f7c5008971163625a233fc49d0cc119f62c284e28cef10342f346738ae60b02335c33d16722a7a12dc2ff04b62eaa0ebc1d70cd609020ebc1d70c4a25aa337c52d1891085e3bc891083af25ac3358911005e075c00b8213042e327c339852d0cde1a9a339ca5b13c9075e33581d68cdf2aac38580008cd70c7c335466d8d721b2a335c98d0cd21c244b5466997d61b2a332c00d002e04c412280fb02cd198e01089090e1a23da329c2ff144d194601a87608c9b259c47b823311ad190e2bd839b1b5518ee17f8d1f17c118d6378864d0dd918b60df81468bdb084c10b833c8b8b07fc63480008b070bfc19e4099890a026431d42c78d7a0b1c42043938dfe0e4a2b2c7ef1032252a2aecd730f7d144e1858a268a2328746b244f58b3a11c225ec2ff002e296c109821f1836132c62b44b985fe198c60d8243001a368c52d449b84c2373a1c9cc830a26295c215839288db09fc5d0438f8472359a1b6c70118b90716183836d097a071424d42a18542379447842a1870a0e0445a4069804201a42ae418786aa14420bac24d0e8d01a60a58175032a03ac0348359071e324423684b911ca13fc47284bb0dfe0a842bb8187087223a446e866b11d604b42148155024221ec5a844b980d20d640ba80eb192230fc47386ff10c6160c64988dd11d6183c474868d0ba62b341d7c41316490a8637f86a30aee14e214ac0eb03062b32111ca11183504b617f8a4306820f341358017001e084c08b8c1a80d31be41ac88ed071e0d5449282ff110e01a41308aff1a662a7c31e861d157e031c330406982ea0ebc1c78355124a0d640108a5911da277c17f8d1d110e03ac25d814b11b6276c2e98223078e2a7c150812d00d214ec4e68431052a26743088ace80d3221c54f83cf05fe23b40348bf9141a04f2096c59d0aae2c2c0964223954a1bb42ef84b880d30bfc47685410856078c27a84ef0b7a0ce434283a5044601a21d7c38f06aa249417f888706b223b41d7863d15fe18746ea43af871e05d407581950042296446d83af0862277c4e688870976052c2b8859319c6159424389db0dd20f3c54f86470c9202f448485c70a7a116c2068425154219c43ef813d14020fbc47643af8bda0ebc1e788db0ae217122f6c3c71ba5171625a8ca30b2e1eb42af842b1a7e06320bac1750dee0e3c1aa8359074105d61c7835506b2008452c83a1192211b445882ff02e90e8649288ed11960bfc1d045bb86ae239a2dcc1c107a101d603a845a8b07186464945778c46324a12dc25b04d515be1e3833c8acb2fa429e85c88abb0d64477852395ee278a288c46d124914166e68bd089af15fc37c86ec8973155c3454175976215d42198174892f005c10f84958d16155c25c4175803205d2113c227049a24b2246c56b034111d612482da88db32442ae43e389060f8a229c15510f60b0a224c343061209aa0c3c6a10c1e239446e8439188623ac0c388e887c7120460889a487af1a8442d86a2874f156c52f42c7858e1baa1c7c34f089224f218ec9cd1922239216cc2fb05221d2a0edca990992076c1c781050919076e45c85830e65075e01e8244829f189c33040b18026002c416405985fe2aca010c0b709ae008405880b700b2232c0a78021073602c202cc0b713b6076c23a80b7121202dc4ea802103ae0e1416c805883c3063407fc47111b5016637a83d7016e221c02c80210d9a0f6c1ac81e111da254c1c8862719661abc07f89cd0b8a140c2c2831d143e0b442b0846d047a293c25983a681ff0bfc44380ff0226040418f8827027a096469942d9816e0f5c02c8511139a161436685c509f20e1437a802103ae26cc4c4843506b20784476895307220c743138cb305a20b643578baf08da287c426884b149e0c7c2b0856d0aca1ff425985bb09aa125c22987d713e21cac4ef85d5052618c43b5431d8dea02dc4a9839107c6210c65941db804202dc1eb80590aee148c54b870f09320c7453c85c70386076c01080b7110e016418f813d09290f5e1eb80b709af24f41a7802087af02dc1eb89c288db0bfc1928285022604043b143d7816e00841ac84d711d90c1611d86ca85a7005c2dc425b85fe2eac05382c91752290a096c5df0d1502ce28e80b2816f2bdc05b8a1700b102de096830511c5016601080b703b602dc02c814f80420d3c1ac81e1127a23b426b89c280b3053c1c88059016e00840a586cd07b60d3c1ac893d11da0bfc2b780ff0226040418f882715b609640a183d7013e01e41d2414f816e0e4402c802102960f6c4e1803f06b2053c47641e186b218d4476414f8d9a1a4c34b89df127a09840a780fe80b302dc010805903b70d5449240598bda02dc4ed899d00422734282842f0d9a1714442898902960f6c31689d50a7e01640f086f50b0a270c321837312a60e441cd8cb31212232c3578baf143e213c426834f0ac21ee43f687fd127a076c1f182ff05a611b44ef861d1a2e0984516825b0c1111b62c285050c2210a440984e30c62049423646438c6a0082316c5ed016e00840a5862d0c860d3c49e46438aee221c17f86431a4a0c9426a823f0845190e0898101185e209a2b3c2ff0acd18d61a7856705fe24f2316c0b70d9a171401f89c28bdb02dc010849586b2) (ReplayFast.packedGroup 6 0x5f6414888318d20b840be424b85c20fca10dc5d704960a443a341c587b6342a0c7c2ff031e1ae41b581c504360cf2326c3fb07ea0eec5ad44f38d6e36d225cc39702350db61b689de87970bfc00b813310ea0cfa1b6c36d0796270425c8969004201a44f088ab0c9a312225cc70d07960bfc1b68321064600f435086a30c9a12e40ca8117019e0d0413d897c89730db417f83230642220c4648c0d0bda2abc0fb8ac087970bfc1b68321064600f4518810d103617b4109821914b612bc528868b0dc627840108d0a86db0f2c4e984b91382362c1b6866889730f2c4e987150d460f2c4e98533115601a41cb8968879712e44e08397079512e6441839712d200844f086b50dee19bc6248a5109e612f413784b88cd32784010896887970bfc4b48069115600844f08c490a42272c25283cb119214d44cd89071926183c27c89d90826238447582330cd11a5e50882ba8cd31a342b584bf0fbe28042f3464d85fe0c841918a99007a055c40d84c912f917ee34181051841151e0838b9489e7324447544d5819a25aa02bc0770a2a04ec65b8adb00ae05b201dc03b0849133e01782f10d5e0f52265c61d1b922bfa202c4b7026a13ca1b8c9b517a10d6e1fd83f303fa067a13ac4050dc219e457c41b38d5e0d843a5817702f2226a05ccb0d08ae26fc38b88e30172246c1ad8959138237c40d986a315721c5c58a899312b2270429089bb08520d6c4e289bd0b0a13e41cb83fb02c21c8c1938933044a0944189881708661fb41b841b38172246c1cb82e905c229ec0f581b3014623fc16888e30172246c1ad89c50e2e2c544c98ac107ea24cc0cf81cb129209d423dccdb19b909d635782510ba61a4c119861710e225d44d084f90a6614844de89bb08721614214831319ea10141298819102e04a431b877b0f8a09d40318a0686b71c5c6438c8f1926148423d835b05d20b843278a7b0782133223dc1eb03fa29ec1df847a86b71c5c139c39707f502e638b80b9138a09cc1de8abb156a0d6c0128afd170607ac634847b99fe190463e44498e2e186431e8d8884e709cc47140b991c61c5c58a80b904e70d2449940b98e2e2aec4dd88e3132600944b882090d46270427c842901720a5a0bac1fd07f502e64e08631137a16144c988e315c621c44d088ff089211ec05c838d07322524460817501c210a42e98617046a2b8c43889a1086620dc12682730a860ff45e340b9817231b223dc37306f619b44a44449889207f417486c907f505d617884290ba6185c11a802f06320f5c3c3829102e9112622482e107721b241f9444994f604dc1dd8449067d115e38b8a18887316143cc879b0fa61fb422b4433851a284c6b3440597ba1b821ebc68f04720e1c36883190822105c3c384011a850da6219801b002200642028409099d0cbe157847b0bcd051e1cc857b14aa1a0435b85fb09a9048e34484a3168e0d0206bc52114da1a2457240cd8e122bdc06680b307ad0336351895b12b225a446b8967019a0cbc44b80d714a214644b28c1912b62584209868d065e225c2e986150246306c39182250bd2202c5f18a211a8d035e4ad80cd065e225c4b384f912b225a446b812312c632a421483511256306c4be8121028e149406b8960828f25644ad80cd11ae25a4197889712c60d444958123183625f417f8ca912ce25940a385ed153a0cf4135857f0b0a0b2c377896c828f0cbc0e58a11028d03962c3817709c61fa439e40cd92ce25644b488d712220da44b18779085208d401784f90c2a21944ae89570a5a14cc4b08965094a104c43c80e507c2136c3e080cc87af188c59085470d4e14a43bc83d712210da646b891106ae2aec44b42d39922335a14bc02f0ba6184c69880f48247048c4ad82178c461e02091c21701ba1c2421a843912ca259c627812312c21a3420986a11416183c30c88d712d2174c14b88970ef214e434b891105a6045c0ca864c852f104c346832f0a4224444b1823503af2efc0aa41238e12075c4b3843912ca29444b18501042e0374432895d12ae132c29688970ef22bdc34b891111ae046c35082ff0222040430b80650c322eac45d882112d232a4124821f03b2083c2e98429051a1a2c40c8811102e1aa439a87c50fda054421f80630b020484091841707fa0cfc614863306d2250414b876887af1c2419783d68c9b19342f4880b17c6288455e85610cd110e64b38439065e2444299870914321ab44b0443992ce0374384889718aa25843bc8697122210e417f89691626258c23a8baa8d5b1c2454088d7046a0d5c44b8d91157618644b18d3712d1085e10b89650d5a1b3c48846d18d1e280c18c46cf8e122ae43bc46ad842e25940078709065e1ab45898a0b12e2096a356c32f0d2e225a10bc0dd0b56259c10b8113021e22ec4b0832f0e121a841eb8a0b0d4625c430789690c9a174c5e1421792ce16ac3848911005e085c08581030d5a258445d86250c32188c2b588d712d2256c11a850707c22aec5a946ad9926000234bcaf71832235a197c32f12c2043433782090d590cbe398896712b61a5c10486ad12b6259428384130d1a1ad437b8c490a42258c25286cf0da224ac36984bf12e20cbc3ec46d38ac215ac5d888ba865f203c3f289650a0e25a4214828d065e2d42368c6ad189214844b184a512b625942838489183622ec112856b07c2))) (q (q (ReplayFast.packedGroup 6 0x4c01086ff0fe5007600a80130016013c416809b014a028c53d8887042a1ebc0be801d1576207200ec0150026002c026801d0a0e1fc42f480b10d3a129402984290ffe1a34209831310f2204440b82c313fa1f146bf4053802a002c009882100421fcc0588329110e014c359417d802a002c009804f105a1fc43ff80150016004c04d80a5014629ec10a87af0bde1d640be881e8eb30d24058417d910e0054009800b0a42207425284130d1a013400e850701620c440be88150ad612fc3ec880f062601ea2f7c6a3110d085644385351632221a027c0150026002c2f7404d80a200540058013042a221c027804d15ae20b42f7c7f106a202c210ac00b002a004c3f880150026002c41080210fe6221c3808214899317bc264418f8bde063a1e5c5ef079501ee4ac807a84b717bc12d44cb899601ea224c44900f519462f78650825b17bc096449b893601ea322c5ef0c891d4e68b807a8ea3338403d47478bde30aa05dc0bb00f51d162f78dca8e8317bc695473d8bde319a39cc5ef17911cae6e4807a8e4f17bc59e471b8bde331238ac5ef1665064e0c9807a8deb17bc6d246f192e201ea371ccc100f51b7e3ed807a86cb0d9403d46dd934e01ea0c0c18100f51b6e542807a8d671acc03d46d7980201ea36acbff00f5099e133807a84bf097c03d46038c0601ea132c26500f510b6216807a8c7f18fc03d45fd8bfa01ea2eec5dd00f50986130807a8da717bc41a461d8c3a01ea30fc61f00f51886310807a8c37186c03d426b8bde09aa136c5ef04d91836306807a8c17182c03d46078c0e01ea304c60900f51816302807a8c7b18f403d463b8bde28322efc5ef0bbd10c62f78430885717bc215461993e201ea21bc61900f5014600a800b0026014421b8821004222222f4c61710fd10de648888680a3221c3128051009a29a210ac88701620d4455c8852838b18bc377417d83e6013400a804f04ae059a06bc71113d102fe37e89e88163218400a800b002618ec0e28887017e18ec0be885f002a1c3450c80b10e1a085205fc63b02fa217c00a80bf01620d5c4438b0d10b102fe430804f00a217a431d817d10be02fc00a8013001620c41a1839f06821a0c34886af005e014c02688870e1a1a8c56b80d70a6a007443b886d0b0a023c21b85610ad61b2c1cc88148c77218431d86cd163918ee00a800b00261fcc00580150026208443086b50016005400988870c76217c37b8a0b0da917a64308051002a002c02780130de617a44108887141630c442c835310bd17a600a800b002621840e280150026002c369883102fa217c34886f3017e21840298051110e282c012885912e2183c311887f16da01ec43685d308260d5c2f488531006035c26784a510ed1b561a988588da700543798887143202c40be885f042b282c1ab8858838b1fcc1de8ab482fb218400582051a3d02fe43080a50146026c5a7804f00a2257a03dc17d13a602fc0be89d3038a25a4369807b040229ac4ef8655042907360e6847a8da701ec0be89d30a66277a0d2c38d06b60fd4171819e80f722ac03d892306ae0692367c07702760ed45628c688cd31ad41de86fd0dd90e2e1c586a286d70ec4183836a800300bc5558aeb000113ce634815b15890ed628f8b5687171c3437b8000857f1bf456a424b8d720e3438686ca82fb07144b48711076a254403d8923049623241be82f113b205f447582350d1e0d5c33488ab13be266c50c89c101e62bc456c424b838a25a41cc84f3057e1b2a0fbc38b0d5a07dc0f3819f04951ab61fa83fb05d2067a1dac1c512d20e341da466980f6248c1ab88ab162a277a1dac6ad00f6248c0e2896911061e2c1da817d11d60fd40df8b4d0cd11ab603d892302fa23ac0e289691a0219a61a4893a80e7202403945d780ee053455444c9893a027c313864489170b943838b83147a31a46ca8df688070e3468043dd85260aa21d9c39909150db6257851509a10bae29686a6838b277c03d892306a626c203dc07b12d200844f089df038a1bdc50c88ab06da1d020e2c9c113b2277c03d89690042278403488ab191e274c37b86b50766312429a899b038a129427c8c930c1e1a3420984bf0fbe28042f388e105d623aa1d9c5610ad62ec446442eb8466241a15fc5751b6901ee1cb807a838b2aec4e541a591d605f657b89de80f7277c03d836d12762c341a888ea82c30c043c48733076a06941d940bf8ae236d203dc9df0e2e220c1b6817d11562a640e289df017e274c4ec890711d608cc1cf8457162a02e44cd8c6700f607cc464856b08061f9c3fc86a3110605f40fe880913c22a9c1ad89510d5e0db449d82f7167a2a644ef80bf13a607cc464856b03a2276420985070d1a26bc44081610a420c8c4e586830606161425289e910361d7c2db84bf0afa007c09484910fb2150c1ee83d480f727643468a99038a277c58a8c671336220c1b6817d017e274c48388eb04660e7c49d898507f60b3c168878b05d2278459e83b50396254417b86af08f614844e58585094a01ec0b380dd020a055446487d90fc61f7c1bf854d0f4a29141ea878314020d7c19786e10baa0a3c3e4407b80f6058c59a40bf84021c6464c82150a660fec15f80bf015a073c32f85cc817f027405f8d6c838b1324175881a82fb05f417283f3038a277a0bec8eb02fa22ac1b683511275) (ReplayFast.packedGroup 6 0x66a072c1d301c909d634c8274897b14b425e421b845a086a0f2c04903c9159634c856480c3143403044e58d3213922a3c1f30a8d02e60a580b88cfb1a5433e42c7878e0b1a0edc26f03b5075613781d48e1f189c3e540138e0e004a2e6c7171629171604f85c4861b14ac18641598e2205622d5c69313c514de2d585368a8316ac2a0453b8b5614ea103c5ab040d082e2d5820a8afb16ac2be453f8b5614fa29cc5ab0a7112862d584a08b4b16ac2d245a38b56168a2d3c5ab0b4d00fe2e6803e8b97172c01f45c98b9200fa2e3c5c7007d173e2e7803e83ff07fc01f4203840600fa0f4c1e9007d07be0f7803e8b23164401f45718ae200fa100c201007d17062e0803e8a1f143c01f451b8a3600fa28bc517007d14c6298803e8b87170c01f449f893e00fa24cc499007d16662cc803e8b2b165401f45938b2600fa2cbc597007d07e60fc803e8af315e401f45bf8b7e00fa293c527007d14ce299803e8e171c3c01f46fb8df600fa380c719007d146628c803e8a4b149401f41fb83f600fa35fc70b007d19be380803e8c531c4c01f41598df21c3c0ac4619871a1c44172835a8a5f1f3444f40bb81761862000c9b3000218a43ea400180021a821f1c52f007d0006000843687171bfc03d420999260094350870b02b100061c5895d06a6237c4d98021136e1fc44d5802f041200043ea866f15761f6c01f438b8fe226ac2e989b3005e1afc46f86130f92205c3f687f70e1a0e2c55d8a1909f20f8c4d047f7936608243f846bf93661fc44d5802f0d7d1fc64d9889f06ae2bdc46f46bf8d7e00fc3128717162a339417587db931e37bc24289a08c5326cc3808719136e00844ae40018c5214d45698000890b1214240847f0ba618442098bec8faf120c240847f00ca185422087bf0fca203c26d86790f911f5638686f702b11f3603489a08f970b945a447c9890212142f8472f8e0e1cba3dcc703077a0fe23cbc77904ba2ab456246198f2e18623dbc13300051e7e3138cec84430c2c110479d84d60cf217ac1fd05e91cbe16783f303fa081219dc2ff158a098c3bc85e90676059a360c3070add187e13082e5167217a42654455826e11ea0eec413105d00fe4ea803f12ca008457a8a5913ae274457b88e703ba229c55d866f0d462c5464986f1138e26f427c8997186e10a443c8c110afe2f620eec03f12ca01a44de89d5007e25940108af51432229c4eb8c910d8100fe4ea86f113aa1c3401f891f08aa2aec4e389d1072e0774473879f0ac21a8c50c84f90a6a26f44cb84a5120608cc1f0445593aa1c3435189d508aa188c01289d488ab1e7446288a70f6e26f407584f90f3e15844ea870d132e1a8422a861f13a2104c0c184c088ab00fc48f88a7072e239c397811b08a91cbe45387b711ce1ee43ce872e8f7300fc48f83970e4611523dbc23b0f3d02a61cb8321153600f43868a11048602a41098a5114b51e7601f891f13aa1c34705879d17611e863d087b583d6067a3d9c39702361c8c01e8a11048602a40a987508f3f1c4401f891f072e1e7a3d8c5150f091ebe31e86e88ed71ad4201c63b0d1500fe01f89d4848f1ae41c684030762091c1fa82dd0ed50b4616883f88f5b0bcc69447a785b2028a363c3f10d8e0fe23d1c6890ef207f41dc81b287ef1774184868a80af015c2158cb6828b05140e581bf07ed1e862f783f307721de23ccc38d06b51e5e26580710bd11e562f483f889170ef4245474182fe092e09b80a4807f00bc3cb89bd049622f401f8af484971e5c4de824b005e00fc4eb83530f29092e3cb89bd12ca1e64453824b132e16ee31186a0849703b44e889650826142c2dd86db0496158426087df14021d02125c6910496047c1788b1b101a240c3c8823913591e664e886911576271c3cc824b023e0bc458a89970f3e0dcc1cc8903118a08e40798af102a91e7e365879d8d6e36e23ccc9d10ac21e64481479b86fa0c623cccabb138e129411c8b15132e13f41f086f08f2f1e5c01088bd1432229c1ab8a0b11cd1e5e4eb8af51432229c1ab87959922239a3c5c9111932247a1d5c4290d322d446938b1a871f1a3c1c742758d5e0eac31b827480c30184595464d8fca203c60240c387ea0af40df80c30149002e005864c8efb002c55841a580160692367c00b0d9d13ce00584f283ef002c0fb46ad80161ab2039c00b00e5122e005848a8b8b002c2e2466b801619aa179c00b05e50d6e005835a81a3002c068413d801604f23bdc00b1a49196600586588177002c05d4779801631a2371c00b0dc51dd60058b5a8ee7002c5c042cf80160b3a3b5c00b13e51da60058b5e8ec3002c5a2475f801633da3acc00b15f9079e00581e68da7002c55f46b380162f822f7c00b1581062e005818a8817002c205446f801611ba204c00b081117a60058aae8793002c553431380162a7a10ac00b0791081600588088367002c545419f80161e2a0bec00b13fd02c6005819e815b002c36940a5801602b2051c37f0365026e2908c6f0d4501d6296816a80a7002c1ed840908160d3c67d82050042315c3f94051872219b2027c6f70d6a01366a886a0803b2b9409d851b15950056313849d00e9004e32083bf0ddd002e02880150026002c029801d110e013c50c882c803b002c00a8013110e013400e4053802a002c0098887009b342444380150016)) (q (ReplayFast.packedGroup 6 0x359441380cb0ab224944658bfd0ec2035469f839f077600bc178837d0ad6278c057801d0afe0c6435785430f0e1e3c3d28a4514420d8437084c102ee18c431b840f0e49054e0058225017609bc0d38121026604dc3ba815309f213cc0ae89cd0e8a16f4214892513b6174c30884d30d1e270c2938b8313c619f45d187e68503122c4f1415d834e054c0ae84f3026e0a02269c42916a2349c0d442818eea1c5c32c833907f106a62e986111a69054e0d38137050206a43bc825d0cb20a040d481fd0bd2069c0a987a30266002c11280bb139a2a9417984d30b4e276a140c00b006601c414085e90d4a35940d945a79a6e270a0d4c1a7035217a42d381e0835306a42d3c171034e04dc3ba8b8314fe02ec005803d034e04dc3ba8133024210d4215822504de273461685bd104e278c2148925160a19f44ed860f0fce174c3478ba2835305c40d381370eea1fdc314849f0b9e06a45bd41e1826e1dd440341a7958a1de4277816f001607840d3834304ee201a0d3c1e10bd20b8c0058ac50ef213bc0b3803d0fee170c5aa81a70119078657b800b158a1de42778167007a35945fe84350a6e01b408380fd15860eec1d885a703c113be005827900e217a41a142f588d2288c4ce400b81761c4417a800b09de09643cb881d02ce0b943cf83f907620a2c307862501ba0dcc2dc899d19be32cc4ed89250ba6104c1788d630da1208e16c80a2903b13bc17a871100e209f43ca481b80ee14c40b7479789de0974388879689df1c4417a800b09de1dd41f28cba8f2f04dc19c8a3d01490bd616e879684971de417a824b02d520562a785a28b7301b44e144ef85061e5c0388794859b143c25784ee842b1ba43768313042a0b342dc48138b96172424c853c8cdb12b409484de85bb0b743bc4553871a19b42a98b2c806f06b401b81ae88cf1c44233480985260a3c39248078c5208041fc47f785ca1fdc31483f28fef18a43fb4801921a2ed445b47ff84c23452104c623004905a60b4870913c505a60b4820911dd05a66b58a591762249c365839902d108266b58a591762249c4f1862504111ee62ef868a8ec317a45b187608b8718a42e145c196e2081a2a5c3b502761714538433b84be152a07dc0fb02660cea06cc13301f20f0c06c80a483f307e405242cb8aea2ec215ec3bd057a0b2c3dc85c10ddd048e09189c288ff0ef423f47fd8c921bba1eec2e70991047617f811c83930e5c2414123816e258401089c51922238c0e482ff016e258401089c50ffa15dc4c9807b157632f44dd8c930d4623fc64888e305aa26fc4388a591b3212244a488c110d2048c620826b092e2f62091c2ff00f610a42e98c930c1e1a8c29984f904660d0419e812102ae0e7c18980e5183602bc09187ef0fd61e0c3e9828d0be2093c1ee80988247048c3b547fd816e258401089c51922238c1ac88a28ee70e543b947f982c227a23fbc5e90406002a3f8c7a5012517e60bc817b0f41145e32080a489df165c277445f8a2e171a0c2c1ef040602920adc49908bd02de37887f7138a1c5c2fc80b9073e02dc49983a9129233f438b85f901721fdc4e280b712660ea44a4839f033e07ac6b040b78bf202dc05c839f02b6067c1708137067e05961a1830904d5056e0f385f9016e238c4df82350e2e2aec4dd831107da17344c980b9073e0fe4351815b0686092421940b781720e7c2e6871705ca189451e874307f21a9c05b80a502ca061425086608bf3079c3f888a28b87127c2e1879483cf246c1cb80250c461894471891b0e2e01ec3fc83f307f60e7c05c88a30bf2046e1dc85e902361c8c35181e7040600f40db88230a711fe6012862511c6246c38b819f0ffa0fd42f7839f0ff224ca3fec3c903d606fc4518a430bf11fe605c835111451fde64987170ff21fdc3bc80b9073e0fe432784cc8fef188c3fb88a30ffa14e462447fd8c4a238c2fc8717086e189435a86f58dea321a3fcc641077e13323fbc0250e0e1ad432386e90b2620da3f8caf706ae238a05bc5330d4e1c0453080b712c11fb62b8883688ab027422a47db8ab616923ebc39503f617ba3eac39512f51f3e17f868a817f1ad405f47cd8a661a8a3e5c7210a011f261a4889283a70d4c47140938126074a051c09301451e8604989f887fb024c1fe473b81262e3a200c09308011ca60498c288e4b024c529471381261f3a2c5c0930e5114be049873a8a03024c39244858126282223ccd9b138506de109826a808f219c25284790b15002602381b7001104560ca811489071e842f74481911e01a447b447f872e1bf4233c2e507e511960f780a488c7127c10240b38b9203142e340978a321a8a04ac64709d5024e049809512ba2c344d94095812626cc0108c91136d024e46f809513661c4c049870910c6263c240847f0d4629444d584f91342174c209868d1789025604987130c2a26cc059898e812726cc384809501261c4c4d286991356174c3e488170fda025c4d084630c4618944c788df0a021f5c50c889e88c71e044d940978906120427d8c10812b26cc3078780812726cc4d2852f0e261a64233846508c6025c04a80930f9613e41f18525131e26842428bfa8f9725743d3c6290d4514be4d986bf0d4614cc292852e8e33192437447138de226ca34ac70d00f50f5e29882010b9d000600083d683a70dfc3d3419b8d32) (ReplayFast.packedGroup 6 0xbc4308842908660e3c40187a50fca235427084e3056e19d42c38b690131021e02b84d90862276c3a2800b12d600844f1898b0206267404380d51bee0d0403882e7093e04841d280f9044a13e429384d313850356005896b0042278c3418d6500d6054c06a831306861bac09b851682ff002c4b5802113c628946fb83131aca0d0c68c81370da5040e3138102810f09244ed80571212002c4b5802113c6021c6fb82e7093e03e42938133868a270a043c24900ae0a34408880505fe359419b805b00d604cc11c81a91385000e005896b0042278c02b84d9060e000c6ad86bd0f6e15bc1e3817f1bee048409b824904b2098403582e7086203644ce80870326276a043c9e3078e1af44c5849f03fe1bb416380c9010e0e9a0c9c02113c6135c1d14191893a19c20bfcd65001625ac01089e30f6e1d8c2b7415f8b2615c42e5415b885e183203ac9dd14962714398899f0e121a843518abb09f2273c03a822502b6048421b871b09a5056e17f8a4306820b240db843680eb0bfc15d82b1064a1fcc06e8157068211d43a8400785fe027409b811d0042278c5388007138a043403a4007823a00844f189dd05fe34cc124809d026e29c45218731133e115422c852101ba001c4e782db0ea103e60ff80f882771a240d941338a4e042c0b6410380ee14c40ad40d9802a0104068405b95ee249202bc13302762b6c02b851f00b610ac1308af3034e101a02dc05b0266015c29080d90276040c27b415d8042249a081c021013736fc4f1405b8266015c28a851f0a4213e4081813b15b61a242518681096e29b4359825d04c235ec0bf8aed1ad22674543892480af04cc09d8adb0136015c57284050811015e099809b02762b6c2038b6b0322064c3c2815f045629b4130842b00ae29c406280dd0492016c0e083c901b205740108a8915da24944f180030dca1b9c65989db038e183c33041c78ba60bc4017842b084e17d440c87910632089409e409b8266064c536826103221e1402d81c1007a026c0e38b728137016c0c881330382040c0ea8ae5096a169404d88da83ab016c0c8813303261e1401e8a6d04c207040e3c13d0855064e02d813302760ccc1ba82708323016c099813b02de336c03b807104e229b412e826103260292081c05b026604ec28d810304e229b412e8261032229c4052881b0327073c2158b72832301c40ff816e820704cc28d805b0276336c1ba81ff066629c202dc13302762acc344805b0a3609c42788cdb0b3207fc3ad405b8266016c2908c7103e9016e09987551966016409d819300ae040c1f680d900420d0c12e8ab30d12144c0ae8adb124a209c4c488851386278c00f806b02fe232c0ef805b03ea13c40b685a116c204f202dc56b01e600bc2e9824905da13e428f82f50856104c3088ad91aba1b443ec87e30fbe016c2bf822f101e1d9450087fb0be612340d185b70c5611dc2fc41038266040c29089da820707d463889da81b304cc09d8adb0016071c41081a703b6002c09981d50a36036409d8adb038e20840858961032224440f0895b020622ec0c18ad883ab002c099813b15b6071c41081e112b6064448880d90216258408188bb007a01ac0b781f506ea0f240e0825d04c20a2c052860f03fe07540ed41f582762acc0c9868908562b920f0c06b076a036428f803d02760784559868909e2070c09e41e187921e7a0e3c13300160644488802f02760c2c25b8513038e01dc28f854b09e21b944b9896a838f002c0998af304c212dc21581c715c9076e005896683ab1a4420988f915b1036609d8adb00160754410830b15e6144c3c2825d04c2147c21580d883ab002c09d806b02da071e290896a834f18741b2419182762b6c00582ff0ea630c419f8dc304ba1e1428f842b01b235ec41040d98f0a146c09d84b701b2036c69f81c70ab61f6c001819082bb002c1b9815d0e9e057409d800b122200bc0d389410eaa000c6ad83c5014a01c42e2816f046225aa0d3c15d00161c7a0aec37302ba0d741bc8377065a0754459415d827605740108523000623d20aec37302762b6c1c0838503b60cb41508d5b03ea095c1e180a482a70a1c14182e7074a193c32e83130d061baa099c13319222732099c00b12c600844e740fb8dce281207cc5cf0af22dea06ac2e703fe127c01c883c81770eec65d401d88222f12005cb0d0176002c00e899d01aa03e426340d5803a267403b815301aa17a419c8b3881ab02ec00e899d00ee054c09b8775076502ee137800b01aa16f449289db0d1e02ec2e9801d133a1b3c4e68077044a232c07d8cb30266270c5b084a501e6054c06587870f1e133c51089e3062e0ef40f04133801600744ce84bb026603e42dc4133803a2674295824b04ba1c3a07dc0d5003a267400580fb104e04cc01e852b1ab6092a099c00b01aa0ec4465826f0b7a00744ce807716c2054c099828082a72b143bc8166826700744ce86cf139a270c252826f001603542de892501761d1409081e10ac6161418b887b09bd03ee005801d133a03e6109870e81ab00744ce86cf139a01dc005822501f632e4099892515da270c56287791036059c06e80f911960c5c3f1879101962c0465940cb85e21e6a00ec00b044a02ec21a842b02a6015c09d8705158a13bc56d8cb30ef205bc0b384f90a42146c06e803d131222144e18cdf098e)))) (q (q (q (ReplayFast.packedGroup 6 0x4a421d843f0bb61764248805f0f410476447808712120474311852d11fa04f62b984b1186504ee2b987dc823b0bac4844087810e2422080c9090c4a2424649890b0cc61a82068c0d1121103fe36d890881a30084648890a810f1bfc38b890b004223da040c083010201b617b8822806318c4149876d0f561d2a001c8ed0202031408e80c511da00c40808047000601b421889cd049212e41cb89db04f209ec11f85670e46270c29d80dd15460b6c4ce406d81a2278c06282ff062223b4018825d020201b40238003115a1d8407f8cb30d5e0e8425c8397010e076413d85670ca6270c1cf856b02761bcc0ac8272827722b44e18509028212dc2d589e3143e15fc2788d3f0a821134099c7110c8903fe0628101008e0ec41c4818e81a30314476847f020103164768031020201b4023800301fe096412e8b830e0e1f1c05280c5017a04cc313813d048a0104068866908c2139c21841338266270c38383bd04ba2e0c09d87c713b6040c12481b31b7e19a20dac0cb196506ce4ce8707077a14fc0d986ed0d76236a0d9c9cd0afe20541d181210a222ff20d3c3bd15aa1bbc0bfc6bb0b4503fe4768003008e01b40808031026603fc4564159818a191207fc9c3124a09744ed817f02b20e641c688cb121232cc0d3899d032613241fc80a5038606f407f4191834606840418190834f03a4347823901961e34500838e832717a41f483dc82ff24944e1815382b20dc209dc689096612bc316833e82671564492825d115a242409d8103077a04ca09dc0ed02b2091c659890902761df4465837d05e209740a98b830cd21ad43af80bd0516236c112859d01f227320a9c0ed02b2091c659890902761df4465825d13c604cc32283f9018a02940df81c313b615ac1be82f10ba608e406580f90f0e1e3c4e684cf1442128c55e84f709e211344ce413b85e2183c313899d13b6174c209814c8267278c0ac824719661df4465837d110a26241cf85e9015e0f7409d899c820718a40a9846507f100c60808047000623b408189250062270c23c8133067a0ec465982f10bd22ce44ed899d0ba618440bf4191810a17e2099c103006224940018479138623b4036804705da0c1c6b28cb31a3204cc4ce860f13b6174c0bfc413121205361bd82390da104ce6b286271a3100c608188ed020201b40238003115a05341a1817f067a0c2c1848d650266050c3d680310d8e15ec103823a826735941858689068618b41fc83f10d8e18a41cc80310266107c29f417f915a053419e8d6516fe01044da803082a7080c31483f8829b24944428989073e17a41de83b1015e278c659815916721df41b8899d11960dcc484813b93b603a417885d30d1e08e43088319005a1fc43c34133943a36c4268407986860fe43168203037e003400b8245050604f403c410391da040408189c3072e159a081c003115a23b408081030b7a2bcc4e684ff13b608940238bf30b560bfc2c183410bd204842698b39133904761cb87f6820712e4080c003115a25ac010806906aa278c4e1892505fe190c08e86c11a66040c60d81011756063427a88da823b23b400188ad12d60d5449282ff00d2270c12c8589064a040e00188ad12d601a44e18355124a00844f180470b7a12cc17f876a810f16f425c406d91da0b9403640718b2a172a036c003115a23b44b5806906aa270c49282ff1a7a096413b85891835016e0208d288063359441c803d0061015e1dd85e90eea2d2a02ac78f0f1a288450085e2808f23b430e8261008e0bfc3a98d330da60a142de80cf15e631944b5802113c6126c335842e808f2424476861d04c2000c456888513122494017804706aa25ac3ff861f05ca32cc4ce872b05120a1468c84cb05e2015403c839f077a02bc4f1805b06f608942578af300ae209c28689db04321b7c36a868f0dba109c317806d06320374106406d8d5e1e1c3c787a5148a1f143a586e1051e0a4c5be8749082210f202dcb0b0489015e287861d04c20b9431487f715e61cac68c84cb07ce209c1a087610dbe031c276803e808f2494017861d04c222b444289c315da11e4034896b0ffe187c1728cb3133a1cac14482851a32132c1bd82f10a160d0402a822500f20e7c1de8121063202bc4f187870f1e1abc3d28a450eae28841b0835f02a206d414782930b161fd441586390db21b8402385450b62163a001c8ed0006098430e817e80072424476800b12d6000c65983770042278c02b84d90862276c0438071133a01dc313817f04ba01b402d823905e21a3c068809d079e37dc09d8d650e82232c07c814d138503e618b80f315e1034631386d301a202940c88aa880db23b4038899d0c4e05fc12c825d00ae1364218800b12d600844f1811d027a01b4052823f084a0052038c8ed00ae276c48480710492096404c8925026601b617f800b12d600844f1806d0ef603563b58c1a81330a344088805071d01c621a88ed010e000c02b84d913b62424005896b0042278c110817f00e20bfc1848d6500b601ac11c815305e600f404c83431c0a059c189853703e20e7406a40998d0613642188c2d0e8a048409b833509a6270c41c88150c6901c6476800b12d600844f1822100ae13642188087185a000c4ed8745121232cc1bb88851bee0d0419e80af00e204841cf83a5044a16f404c805a81ab1be41b840998d1e) (ReplayFast.packedGroup 6 0x223442888a50a72355421485851606225444580a90d5e224434782f104aa02641268005000218c414b400180021002002c4910039000600280ef0001095669684da845f1ad432382be825b15a445681dd004222bc52c825511221a84351822f0c4607e41e6822314a204b42748bd884470bfc29c84bd04d6096c1118a5a83f307e435042558ad20d4c4464247844a16d425c8890847719cc123422f873608ba0f7c5910b91078e2c884b503c6157c2e481ef031908ae2e9825483bb1c2c11588af0042225c11d8257115a064c44e824711220e3444a82f10d5e0e6444586950d4613e428c8525114a228c66481dd1151064e1f181e880af064c02b407984ba01e212bc70b04762fba123c91513d109160128623115206a444e422b84761c2c35a88a90582164c3d785d3048a091c2e388ad07c608ac292889d114a228c30882559636092e0c78802848f0b042c986b50e161c62122c6b50e16191c16085930dd108ee2b882c0846308e4013414d85e20532117c3831b5508a600f892484431f6426142198e2224841808552842727740108966842312641eb41ed8036004400c840682bb177420540c78cc21284063809f01820546582826c824b0bdc1d4874a820f08ec4bf85970df628bc22285c6803f0134493802112221a540ae801f020e056448d4107845e1894468892103da088449084130d1a041c448850b003e08bc31288d100ca174c308804d124e00845e384290f16247200fc01f123a0574528891b004e041c448822f0c4a23444908221009a249c010891104660862047c55d12ed007e083889104421434117862511a2019449085d30c220134493869300422444489885d0b0a0d44214890d011e13942c0867d0cf612b40908125003e2c04146890f1032205c13a87c500c210fc2c5852f082e1044389871d053208a4108408f845e195c0268927004224441108107112208bc31288d106a2243449087eb0fa60a341248d15121e1abc2148611003e019428687c3088210fc20687e910921fbc39a843509b205743518539011e054406e89eb13ed023e0e885b307f20e7c0474107845e1894468804d124e1a4c490815d0442084c55d81070a5a247427c891b085221e418a422f82ba1a82115c5190d3d007e090891304920934127834106860c2c18485e9103e02bc00f872884430134493802114ca16ec48b418f8d3210a43f2880f184a0b0a0b2c16517f905fe377817f0dd501360c7804d1121063e37b818f141623420c7c6b50dee2484083821309f214d42968521122e246c1f6891d0716129420986170ba610a434c818e809b324402688d0843306a44058a211a8e22d41cc8600809b1c240c389110d6a0d44026890c842714cc08341cd813a07ac0e6415d8e2e1bfc0ae891083f3191c26641f18cae0d6a083c1071892249a0f6c233004d041e010810683d31c5c58c41db8d2203e20d6c711048d056e3f284ab07aa152427240678f861f4c03340ff85720ad2033c0ff00ce1cdc3bb4047808e24f20a3c37f0d5e330c16c85f8822307a40fc40c58bba099436b815a8143076c2bd81ad018a02844b5892507322c240f68c17022234ea050c0a10a52256c1cc81e081430284083c873122103160ed81ad020e03141378cd5041a1c346418146818b0c440f880c503f907c650b889d12b623741a58769125d041e0ed8a4b03b6041c2bd81ad12d626742a38a7d061a37b404441ad835a076e4e180b712c106b621a84d503e206b458681478e1a051c0838b030d6e24541ab8afa835b10d40d6820d020e076a106c31104132f5445641ad835a07f4388877c83fb0c440facd4d115906b61cc857b1bba151c0f98107001606b442a826302ce01ac04441f1873210d40f0c57b0e222b84088814683b71c440a341d98d72253a0eac003127906ce37486eb0782168a0d2c2dd0349049e0fe82e90191047617c874c821f18a41fa810f07e5030e06183f2821f07bc0cf405784c2188402b41018e0e004c0c285ca81ff17c42fa82b704a9034617f868b0bbe0bfc00b821f14b5021e08d85ec804f047401388f701a20d644674027810e242407f811d120a04044788397021e22cc09388cf0db608dc15281b311fe0a5401388fa836728c408987ba824f09bc087810111e2242408e814b01520d44479410f820223c41cb8909120a021c07f87d5024e23ec0d980dd0222043c47f87bb06060c8411286950352202c5108abd0ac21cb436541b3820223c41cb808706461a0c16588fc824f08244844101823a04041ab88ce81ff1cb448481b30e02049c07f88cf023a052c1ab88f113d20d442bc88f301530bfc05441279212075428c89010a4a23fc25283e311f606cc380811d024e23cc350860f120a174c567891901ba03ac4788d0d1165049e48481d50a4a23fc1f188fb0a32240427c811d024e0eac48241d583661e9c48441c78e0206fe5c187590d4106ce48488f7004204740a5848111fe242c33781598a4a1a8a08ec087023905060e78814823b0504484811d11fe223c08088cf0d4210dc55d8901094a1a8c29a88fb0d42183c27c8739085205644858a59120a166c34685d3031f21e4161857f0dd218bc5f685f10b5a32320acc8fb120210a439c831510f224120a0c9090f9a223a02fc6150852094434e84a5097e1f643ef87e5101e19343e185810bea)) (q (ReplayFast.packedGroup 6 0x12400f8075162e004a024c0090e122c54025804d0092267a00bc7090026007c00b804d801200a4066802114322712014ca19016d005e00b86150052012c01080cd004e2aec4e489350ba6104c241814d073203cc461404b80122aec4e74029801200a4024c615009e2772014c4290a0e00bc0108585062a03341e98879118e24e41cc8482802f1a441788b150012267c4cc892f004208d455d80cd132a120c1b9839901f222fa009c26f00121a8c50c80750a6a14843508123019a183c00981c9125d004e137800900ea033400981c91269004e137800900ea033401380ab039224e2004c6ff0026033400b857700e601ec024804d1922009c35184f90a420e2c649860f00961d1c4cc887d130223a44e484290d6a023c3ae87bf0fb2018c1a68939091236640fc88c719660e7c1e681df10d215ac2148009049209341278c31090a048407880e301ca1f2a004c3cb05fe12ec0048095036e1ba4618862f02420f7a004c2ff0296306c15880dd0d6613040d081a3041e00a42078179001217e4242863307bd023e25287e5101e136c5a8857f02421ba431785f704920944618893880971bfc024804d00e6324c30780170d4614841c584f9192201ec25d857700260334025808f0d6a281405f82ff069a24ba05fc09505760ac419286b302ae125c1a68c31125d0256508863b0929023e01382330352069c1a6880b126a288417f8489118615ac56683e101ba128c06a404b8dfe01cc649860f07161a8c2908c9100f615dc18e88dd0d6a08aa024c07b192215dc02488dd012a0e2c39e8073017e239411881a68093004c1a980cc808b012c0228049011e21aa05fcdf300e5025600980cd19220d4c474407b80e61bfc50c8af70026033437f81d3048901ce00980cd0dfe01cc505800100d201ec471806906a6091203dc6ff00e6282c2bb801700f602fc04a86a303f20f3411140bf8dfe294204ac073002603340c3800080e7004c0668c9104ad005e00b8c48809f08d40d34017802e0134009853305a5005e37f87cd002603340ee806902b2048a009c6b5009e004c3278c928027004c00b857715ee237200bc57704de004c0398095002e24bc05f8351113902fe02780130dfe03ec0b240178dfe0ef40b28016812b013c31e80130dfe025437a892e80e7004c67f8185038e24bc13780be809f33fc00986ff15aa1bac1e08205033e01cc497804f093e198431280bf802623740c2834902fe0b3a027c6ff0dd608141e0819f00e62b54009804f11ba18940638694809f1bfc37582050782067c02780738c4619fa027c6ff009e013456a8013069224ba027c6ff0dd60f040cf86e915aa004c6488577125e025440a89e880271bfc027804d00e61aec09686e909d6164c00980be825b191c64940bf809e01340398c87086a14e42b980be80e71ad403940ab8466069a039c6ff009e01346498c870c8e1ba403981b30b7e27a2039c6ff1926195c3238ad5192202545d3404f80e61bfc02782e9040a1ad4375864f182501ce21a8073085e02ac13782350c2e11240a8818f191602dc0d38935077a04b40b241a78352202c3e288030fca104c2148d3709fa12941618533087616b41f0418f831e054421a8073085e02ac13784490ba6185c11a86ff114a224c00b81c702b207ec05b888b01e6075a0c7c07306ae02aa0a8c073069202aa039c6b50d2a1bfc6488cff00e60ba404a86f50dfe234c1ab8abb1125040e0a8828881571bfc5058435085e1bfc47284490206234c055888d002e056405b84a5123102ae08188d3015604b63ac8024820710d421784490e7a174c47284290d1e1bfc177834b111a322c05580b705d2009c25284fd040a08e40e281a90d52092a055c8e50d1e10d421784490e7a1bfc64580b70e5e13f435185330d6a0e640c7856b1161025637f8abb012a02aa056c51d03d102ae02680ab06922232055c3291a95025619483930dfe025c64987730d6a0254096404f815a22a40d38c9111d2013c026805d0dfe0fcc1ca8c8714862fcc0558017057a040a055cbf305fe1a5437f8a510156190413581b71731013e05688a9009e0d2c49c41a78dfe069c50588e8834f02b445483bd00b902b63978165015a0ef44748939069205fe1cb804c815b0e2c31280ac82cb1bfc1178807014e190455d817e815702ac27486a2802f15dc1de842f034e1124320801702ca18b40df4165877a059200bc01706161e7206cc09d002a036421241a7877a31fc0d3426195ee000a029c01b00a5097625480e30985096e3ea8c1c80eb008403a893e80a70064008805284af0f6c437825684b317fc445405380a620b20c7c4a50ba6104c0c78990838b1a643b88255102215fc0e285f083af1a3420981d684af0b1444942478d6e36f20d2c1a50f31033e0b780cf02e1004e1cb8013059d0916091891a8433259c10c894e80271de40f58013102a36aa117c77907f1035e160891501ae1c442b988ad000221cc3508915072e27a40ee87d10cae188c323812d07e60fec29c81c102c213ac2e0412d8afa27a2000c8ad025a0004378412d8dee1c344578021112d000648a88ad025a225c3508623113a15a412388a903ba000452888a3048a202c510801d111602a456c8890803b0e642494001915a04b444b802703ba15a443986a1045e1c5445788a90ba6188c44e860f09f2) (ReplayFast.packedGroup 6 0x18fc343825f0c3a181a031c02112d501861cd802a80bf05ac228816680bb03740828acd0055013e00488ec809b0e5c3d985ee809719e42f084c4807f173c6c2803e809315c40f740458012278a009c6290026043a016c2cd0a1e041c215402b8012232a012c6b11075005600a80a4803f003c328401d8b9e172c2c8853c802702c410186ac801300b400e8045001224bc0098af7113a0d4446e4009804a0074022802d0de2174c004899f002600ac06687170d46282c0ac851911ba02dc4ca8d550d1a12946598049009622fc027801f046a133c3c380ca80970e6412380de809300ac066801d0e2e056405b802d008a282c46e8013113a03ac0768062805b00ac0668873004a007401580cd0026149428c80b7005a012402581dd0de203ac57b88e511a6055443d8b7680970124016802b019a007429280b70a3213e40128013001207743788af71aaa03ac47788e519661abc0cd4049805a00ac06680130096000413780488097009430b802d0056033400e8525016e146400981dd0de203ac2e9802704660d440eb8934805b00b401580cd003a012c00981dd06ae0d44400404b84de1c5c00981dd06ae007c3eb80a8805b1bc4016802b019a007429280b70a3213e40128717002600240ee8af71aaa23bc47288b119661f5c357801f01da066a016c02b019a007400981dd15ee22c4469857906962fdc00f40258056033438b8025118e00b40254049809e0122022c02b0326033200ec01d008a012e57b88e8808b007401580cd0e2e0094463802d802622a41378357003e013c02e40258732091c596401d808a00ac066801d004a012c05b804d0056033438b80b714a22bdc47286950026237439e805f11a635540508cb311622b2428184290b0a09d4357885711b21a4c2e9802717ee007c34780e904720bc40028255005a032c25684ab0f0e1e3c3c880990f4a1f943e2856503ca19f4030863103721c9202fcbdf0e2e0d2c00f8ac913d1012e57b802b019a0074012804b003e0e5c378868d008a2fdc2b086c308e60a54075804f11ba234c05688e50b0a20ca025c02701da1bc42e9802b019a1c5c11c82170f022bdc30788dd082606a40a6880b023e28840fb8d471161009600e80130e7d007601580cd0e2e004c0128915003a1bc4013888b0466085c44e804b114608ec00f80010f91012e0d4880b1442035c56c801e804b00ac06687170096009452880ad00be0d5c031c02b019a1c5c45f83990de209bc009801f06a2200425c8c650bde021c12d405f805603341378013032a0d5c02f801e804b0124025826f0056033438b8013004a0654350862300bf0d44054892e809f065400980a8804b00ac066804b0e2e004c0278b110049013e01580cd0976028445f804d8a5207a2025c26f0056033400984350a1a0d5c00f804b009a0e5c02781e101520962027c02b019a10d438b80130a721a8a026c01f004e08cc01580cd0d2a019421a826f0e2e29440f383510352200440687350056033434a871700260e5c2f781d10236357c0618a428097065401580cd06ae007c1378013015200ac06683570d2a007c1378717072e0a5405b804b0d061adc54d832102262b42025c6cb06a22c9a022c02b019a004c00488af15ee23bc022804986ae007a022c00902d223bc00988af01522cc2015c0090042004c4578af706b223ba014c389002d004e57b87310e12004a00bc04906b60ba405840138052115c00980290de21a6c55d8017001202dc6f7802b13ba266443e898111d2272430a82510b0a10a421c82c30fd61f0c3e980630bea17dc33385db0bb218dc1a4804519ea04ac094852f0b161c7439d841500bd011600f839707b6047c0ec87f9043100ae01480b715761bc400b80130056007c1a4873d11ca23740d38b5d119d00ae378873d016e2aec00483970056239447788dd0b0a114c07b81a68057009c05b868d0de2174c55d8def0d3600240228251046600ac4cf896f132a1614252804b13d2158406f85e5142a31842a18803101618c420e84190fca288433684c30f4203744968789023d012e34186a90d7217ec54d8cb3117e037417b856b07aa0882015c02704662aec3788009035202ac40589cf144200ac34185fb1536230c06e8acc805708cc0d4880b144220343c188030f4a25e44f4856107c22af46dd867b01ba0b2c3c488c3196603c410d837f07520b5c05140298026002401440178026002400b8029819a0084477834d0199005e29988728027004c35f8533162a005c04886a70c1e10dc0148807073e02e401585e9127224bc4698027012e02ac49a402b802614cc35f8b15002e080404886a70052201c0158009093e00fc2e7854f157616a2015c09d039611ea014c201033e197c0e6803e802f004c35f8b15001203341098021002e012c4cf801f009a1a843078625086e013c47740178042148c03a40138de2052c0048013002e32cc03987170b9a00a449f8727127224bc46986af0ba6184404884f90a5a148405b89350d1a104c25285850852069c161845304aa00ac3f582fb00cd00a62e687170016120c55d802911d22374472873d034e0e5c0138b5d003d01ce009800900e5005e0098009002e01ce06680210535005e0098717071a120c6c7835a8027005c08f80130042033438b838d03e20092024c3f50f6a0d6a009c26f0012))) (q (q (ReplayFast.packedGroup 6 0x15fc37082b308d615b43b34065827a01ca026c01d016a0e3465982f10012276c013823906e61a3c4ce8065127a011c1ab88ad02ae0c643c68a010012276c0aa807309761adc02683f70b71055e004801d0e22276c4ce8065127a02d40948027008e0d5c456838d19660bc411c8373110a262406e80ef01d601cc2a1804d100620343d2878305ae024c1cf83ad0dc60b440254155896201ca075c009152d019605a838d19660bc4013823902520dcc3478009110a00bc19480530632037407080ef136a01940fe836d1399019606e8373001222144c480130b0a0194401804d00e501961d486af0f4a291409282d90dc20a4c147806480a70ea435787870f1a1e945008cc305b2014c0bc817b07fa179a032c71d1049013633b89ea803b028c02680650012121c4ed88ed008e0bbc17280130012270c28384130e22009c0368129003a01a423c401d804e08e400e80e785de0c641bd801680db08e40798acd070e2bc2032c04d00e61adc3888009045223b4001839713d20b94032827314c60fcc0e080b3019a046a02bc229072e039a026c0a300e61c44009800904de012402b82450a0e055c0aa80f101d608a44c4888513b601344568397004e104c49e80290466303c65987a90efe0dfc1d482d700d9055e3888129007e02da0aac0130e2209142b580130012276c01382331875015e0aa80090e22270c23c80f30252015a0aac26f004e2d7400987110012276c4e18357187622b41a4856b127a04a4241406982560fea032c2e50e220e5c632878904e62a6c1f980650382046a00bc71119660e3400b80690131054e30d867e82a3147c218414f8da6053a09cc195040d04ce0ca820a825b06542be4117832a045a046c195011900ae0d5802a825707cc0154129873200aa08fc39500550416082802a82371b341ec40458dd2011208cc6ed0089044e375804482231bbc022410f87820112083c3bf008904061e6804481f70f3c02240f98b3a011207bc5a1008903b61db804481d30ef402240e58c820112071c63d0089037e37c804481ab1bf402240d18e060112025c37f009501b61bf806c81030dfc04040318d6200c2066c38d02c10136004804c818f1a3463040c38d32056a05fc5070d55018e004806281731ac43b740ab8d3202aa05bc00917a102d600481528167187419d40b180120dc2034c31100d102b63108b48815713f426940a98012276a051c00913390286004888481330024456409780122622041c1a10346020c2fc409585fe160c061833e8123136421a807705ea33b43ba81eb0271023e05a8442811700244e14087862e2b6417a407f8a021c94390829305fa2f3203cc1b1005500ee01d845a80e30b841f9863f0592182a02bc4831b3d013611480570e220132031c56b0056015e38883990a0901566cf822880970abc154808510110126004899d0c2e276a01fc575005500de60587a0805b0e5c343815d153600f4190401d80aa1e3c3c68a211402012c2f540138e1601cc2b88013003a00dc0ee86b700c627a40048bd50fee3532009c08f00ae002401b80130a7a018c016870b013a127c101803e803b004c024803703ba01cc35b870b0ae2018c4f48009003a17a46a64049806e023c03180730ae21c2c004819f07d61654409401d802600dc0ee80730d6e1c2c2b8806313d2002400e8185009201e45ea4049806e077403986b70e1615c403189e9008700246a6401d8e160fe40314013806e077403986b70e1615c403189e90012353402480730ae2018c009849f011612d435b85910abe1c2c0478057084200dc4f48119003a0e340c4836b035a029414e824100fe010c0c5401d8026018c32d80730ae21adc024870b0b86078a009c01d00c60024385805700e615c401b84b50d6e16442af804903ba27a45ea861d085635340098086803b018c004870b00ae01cc2b8808f006e00740c286b703ba27a45ea82a71a99015e03985710e16126402b859108bd015e01b81dd00e61adc385857100c627a40048bd51a9a126401b80730d6e1c2c2b8806313d200b417286270fee187c02b807902650126031839903f6012201bc063040200dc1cc8048806f00dc28d870b00e615c403182110d6e27a4004808f15da009c01589db045227344ce89c3047203cc0aa87e300261e440da404980c601cc2b8870b07f6067c32d80708027018c1c68012806f002438580730ae2018c01386b713d2023c1008211009217242ca819f0b9e127c2ad80370056022657689db045227344ce89c3047203cc0aa87e307f61e441c681b4806f0e640d780370111023e031870b00e615c404782110a4e04f2047c06300e61adc385857113d207741148069801208341ab806880c700b4022800900c5021e27b8d3f0286063203dc29100eb0a4c3d040738012236a034c2611a99014e2ea85e4805b00240298069005a1c2c08084630ff901a60048074805b00b435a870b0012236c2c985710b9202cc10a402d801200b4029c59311b500b635a870b0e321ad4016870b0dd900b626a80730e160024016806903ba07fc0af88da805b01cc385802d0a4e07fc3f685ca805b01cc04f86b50e161ebc004805302be044401689c3060a0d9c238402d8d6a27ec4e18305005a12c4068839c80e7002403980758ae2236a039c6b50e1608542e5406782e2059c2748c8880cb) (ReplayFast.packedGroup 6 0x2cc1c2801303be0b5452c808b001224a417f8007002201645368101002a09ac10f868b096a01ca024c50707c1005652c80e3008a03e403940118012004c2b580a90d1a08cc52c89cd09f612940418051196601cc2a180110ba6184c1f780c7100620344058419083a089c3c18a210552097403a40118a8600244e684a5002613ec17f856b015208cc071801d008a0054062839f0afe155c0528cdf104e02340578c1b006600440a9861b093a0f243388167084e048426e87ef0f060224025401181520124008899c810700244e684a5002613ec17f856b01521a341198a59016a20542e98613012a011460d87330c5e037466f8cb30986083c3ec87e30fbe02e43b2878314020cbc04140b581c600740a08044816701c4030ca5901be00fc030407180e2135201fc03f00e502c631d8a32813b29640718113008a031407d82f313d6168a04ac12d0aa2100a046c5d10d1502260bb81ba810f04dc05d826b06120cfa040c00903a901f6071861d0cc101c61a9822880c30184365406f8c4e175a02fc6b9019a014202ac10f001a067c0ba404d81d20252023c2e30019010617f80b0807703a4089402d801224f200ec0e30225006e17480d507f10066181826c802b040408940118826031a006c10f020e0292000c00d0e2200040718a59008a00442a786ca80231c4400080e314b2044c08380e9002207b400c801b02ba1814306861d04d1003603980150c3a00043888a5901c6044c1f383970252009c087819f020e02940a9804501d200242a7855701f20074006808d08461954064807d011203f44f5401d833e004c388800902920224619853f0caa00744f587e102cd00760858163011a049a00ac0010e222964071811307ce0e5c0948027021e067c08380a502a603a40768045001219840608b590aae03e4217860b00aa09a4554828b008200f44f58088800301cc0008015072e0e3400e861b0e2200b40cf81530cc2029401d861b016a097c305844f016500ee13386d707720a8a016c015072e002401681cb0076011c09b8208805b02740008015072e007430d87110012013434284b10c0a00b41f283e70bd21984023844d089e2aa46a68cdb1159013605386b700e200745c2802d009a017c0378009010101be29587790276112c0b7404d8e221d0c026405f8002007430d86b700e22e140168009006a017c640402d800200541cb801d0c360024016803b008e017e3028687067d00b600a839700122bb40538129004e0dcc00e8013085a00ec023802d05da3334104877919b6017c06e806f16ba0c643c78a2113b6021c4e1406f802a0e5c114402d80120e5c016403b802a0e5c00e87110012187c3a181f4800319240048001007601bc040c20d006901be000864b002a1b1431f807102520074388830d0a561de40468369107e12c40528b8507f100ee00080150d8a01c41cb8129071a007430d803b009a14ac653404d803a187c00481fd006900ee30f81ed0c0617f4258870f088e1a2c0698115001e0c3a000c015072e007400480010c3e00ec301870f03e900ee00e80010c3e192c00a86c50c7e01c41cb838d0c36004c004806f01b200ec67680770ce22aa201dc04d16b1000600a83970012192c362863f00e2007430d80130e22236c000808100760e5c0048208807702743bc8deb00760322040c0090026007400a8129072e109c21689c3045227342c283d2800302940408603008e02ec000408180de01343bc8795008d0136052853b096a167c026858c80e31b2400a402d867e011a00ac01500e61adc00e87110d96154404083fb07e6070408b8109019a00b431f85fd0f9e046a016c711003a0054040811702120fec1f981c100e61adc365803f0c36004c330815300e204e41648a99005a181a08bc3fb07e6070430d81170cc2113c0598070822f18fc3018b39014904263888009016a120c00040b58012011a040c0730e221adc3658551007e0074017861b00120b94170819f0c96020405a81090c0e1a1c6998046821301540008268816b02c434382ff060609a430340b186422a6c508803d022d02060cf82e105ca01cc38886b70d96154400e8015085a0024241877907ea072c02f804702122a64237815d06061a2a038c49d0cb60202000cbd5000101360ce8180802b01cc35b802f003a186c38886cb0aa2153c00a804d00aa01c4058818102860ce40cf83f28163004c38884830002002429d806f093a17a404a8bd480e30074388861b00e209a202ac5dd0439013600a802f003a097c02680d901490136172871100aa119a00ac0730e221adc365854f0aa200bc00e861b00260024305863f0c961924037804d0c3e1c3c29d8181028a003409f84250029013603986b7003a1c44017861b0c16192403786090bba1b2c2a780090026013424180010a7634fc237867109722f52026c0730d6e0074388861b0c161b2c2aa86090d0e177431f829f06de192c026808195be029202ac1c107f5013604e811b07e5011e02a88ec805f1c44058401d803a00bc01ac71104520e5c058402f803a004c004802f131222144ed899d016a1a3c1b9838d004e04a4659823905e20134307804911da011c172807301020c6406e89eb084600d4020828a8103150c1d486af0f0e1e343d28a45156e0494661808105b20a4c147817302f205dc15783fd08e2)) (q (ReplayFast.packedGroup 6 0x9bc1a880410059000e01084d5072e1c4400d8009009e000c172827307e6017c0e0811b013e04e2000c0070012052c0508097000a008426a800b062202a41cb803500ae1c440008019090e08cc01484830d26184c0318cb3005a0dfc17b800d0a0e02fc00a400d82960c4402b8251000a0ea417b837f0d5e1a4c05485d3001a200c3c987a5101e04741ea833106c22e2c252817707fe1ef4097400d8152052c18883ef00ad001e004800b000a008426a811f1726001a005c009001608a400680a1012e001401084d5003200041c68cb3002202a411c868f002e032c07080ef05e200143578387015208e407a8803101a1e941138783001e1c8416b828f01260eb4280401781521a3c00f4011800a008426a800b00320e3465989c3000607d400281d50752008426a804f05ca08a417880a90002004c006838704721a3c0508097002e028c308805301ce03bc00286af0152174c0188d67100629bc3d28361028e06642088010802f189c0378077095e2aa4218845c80170024114800d0142025c002802109aa004c000800b003a005a00fc78d14020fba00ec0a90c26174c07982390d1e0014065814d0f0e1e3420c841d044e133c2a68a01095200da005c0a9002608a4006800500421354000800b133a03cc1c382390d1e013c0ea800305de039c0ed8787139a1e4c00e80430131007631382e50e2200140d282f500ee1c3c0488cb31552092401e85ae803300bc4e1400d80120064016800500421354094800d04de08a4388848304190066004800d04520ca46cf400d8012001401084d5009e0b940018711025201a40fa4005800a009a003c11f025604141918d97064e0c0c12180330072059c03c802b0aaa2a3a002c0050002001a002c007003a03541cb804d000a035c0068351005900360278007003a035400f8237000a035c1cb804d0622004c0548009006a0b94243812304e60fcc0068107017a09b40118b390c1e00644ce401f872e006a00ec01d045200140048357115900760028009000607d200dc03f016d0016003800501aa0e5c02a83f30f6a0fd200ac8110f820052002c005000e002452c80d504de08a41a4801b1279002e11c868f0ad601b433d8048800b002c05180970142013c00481d5015208a43478007047218646598d6701521a3c00982ef000e007c03689c3070e184411c800b0ba6200c40687a5101e1e4407380ef01c2019427c8515139a10a414680c3000a094c19587a100f6261a005c01d000e002406a83970016120c49e400b800e0354005801d001223b418880a914b227a41cb803500e6121c50a854f0c5e0154088401d800e002c00e401b8076039400d401d8452013c1a4802d01aa006c0728a590075006e07487790036021c052400b800e007403b800b05ca189c0118103000e035417283f3072e001c0058025127a0354072811105ca189c1f9879f044a01dc009822915520bbc1b986c900e60c3407c89c303b6273200ec077001604ac00e402581a225ca00fc12b01aa04a41fa804700d1007617280d50c4e008c1fc40198ba60ebc6a34015882615ac2e98b1b018e200c406880b14de19d425384a90f4a1e0c5108acd01e2004403d836306be003c0cb817701fe08b4155808f00fd0046042849108f9003e156819706c5001e26a8007001e09bc0048099069e0752007c015000e002406f800f0022022c086877b003e0b7c3698025003201ac2364019800e2e4c137800314b2006415d811902fa019a00cca4f0636199409881bd01b5004600780a30026001c00a8a5901be09bc004800317260e4400e8011015215ac025804500a20aec1928c170226046403580e500ce05f400c4051802602a411280490946016200cc4bb0026001c52c826f00062e4c1c8801d002202a402880190a6e026c08c405994b208f418d87b8803309bc001817102da04cc04f8059064a006414140598242089452780ab026a2732028ccab0a6e03dc08c40458146037c0038009008a009636981cb004a09f413f80508097060c02e40458022004c2b584bb000e2964137800317260e4400e80a9008a01ac60b8325044a01242518402808b09bc00189fb004a04cc1e8816702e20b2429b841b050500960e581c102cd003e00a800f011629f408680ea801f001c31380770026005452c80df04de00240018b930722007465980a1012e00440ef84bb004a011416f804b04da003c212865b08c2054422d40458ad6189c03b826f03aa1a6c001879f02060c7c527809f014e0394099814f0222033c0b3848f0afe13e423481211a0616da012c011002615ac054868d000e189c03b826f03aa1a6c17b8003002a009c1c281df00460b7c36983c9039605bc025816709f211a413680dd094a083c26187d90fc600943b28190803f0434009800714b2037c137800900062e4c1c8801d00e627ac211800f047e007c02d864704da0b2408940238046040a00ec0e3003a01144fd81cf0da6029403e825f015a1282028c0df001229641928c1700d60a1c0b382830792193c089404b800e01dc3138289050e1b4c52786650386070408c4015800e09bc040834704510046030822909aa001c1378009068e0752003c04f000e0d6426a400780e22964009809901be1a5c003810d143224a417f87b1183602740588072800f026403880270d2e037c050809709aa) (ReplayFast.packedGroup 0 0x270026000404c8005004213540058311072e00d4388801b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h28 h60 h118 h120 h122 h123 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,Z803,(R u37 (R u1 Z1677 1) 37),Z2636⟩,⟨⟨Z261,Z3929,Z261,Z261⟩,Z1012,(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121)⟩,⟨⟨Z476,(R Z4009 u86 86),Z476,Z476⟩,(R u121 Z1268 121),Z2228,Z3296⟩,⟨⟨(R Z625 u5 5),(R Z4091 u114 114),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1511,Z2383,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z854 65),(R (R Z1759 u102 102) u114 114),Z2683⟩,⟨⟨(R u71 Z322 71),Z3950,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R Z2059 u102 102),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z493,(R Z4028 u114 114),Z493,Z493⟩,(R (R Z1336 u92 92) u122 122),Z2259,Z3321⟩,⟨⟨Z675,Z4114,Z675,Z675⟩,Z1557,Z2427,Z3582⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z912 u86 86) u114 114),Z1843,(R u120 Z2841 120)⟩,⟨⟨(R u71 Z367 71),Z3971,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1165 71),Z2139,(R u126 Z3187 126)⟩,⟨⟨Z535,Z4050,Z535,Z535⟩,(R (R Z1391 u92 92) u123 123),Z2275,Z3388⟩,⟨⟨(R u71 Z739 71),Z4135,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1589,Z2468,Z3653⟩⟩,⟨⟨⟨Z159,Z3906,Z159,Z159⟩,Z952,Z1870,(R u120 Z2910 120)⟩,⟨⟨Z446,Z3989,Z446,Z446⟩,(R u120 Z1217 120),Z2194,Z3237⟩,⟨⟨Z585,Z4070,Z585,Z585⟩,Z1470,Z2329,Z3454⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,(R u28 Z1624 28),Z2544,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z807,(R u101 (R u65 Z1703 65) 101),(R Z2644 u123 123)⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z3938,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,(R Z1021 u92 92),(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121)⟩,⟨⟨Z480,(R (R Z4014 u60 60) u86 86),Z480,Z480⟩,(R u121 Z1276 121),Z2236,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z641,(R Z4097 u60 60),Z641,Z641⟩,Z1527,Z2392,Z3564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,Z868,Z1773,Z2693⟩,⟨⟨(R u71 Z331 71),(R Z3954 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1098 u54 54),(R u57 Z2074 57),Z3105⟩,⟨⟨Z509,Z4034,Z509,Z509⟩,Z1341,Z2263,Z3328⟩,⟨⟨Z697,Z4118,Z697,Z697⟩,Z1566,Z2434,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,Z1847,(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨Z386,Z3975,Z386,Z386⟩,(R u71 Z1172 71),Z2143,(R u126 (R u118 Z3204 118) 126)⟩,⟨⟨Z545,Z4056,Z545,Z545⟩,(R u28 Z1396 28),(R u37 Z2290 37),Z3417⟩,⟨⟨(R u71 Z746 71),(R Z4141 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1594,Z2484,Z3663⟩⟩,⟨⟨⟨Z179,Z3914,Z179,Z179⟩,Z964,(R u37 Z1885 37),(R u57 Z2917 57)⟩,⟨⟨Z452,(R Z3993 u114 114),Z452,Z452⟩,(R u120 Z1228 120),Z2203,(R Z3258 u123 123)⟩,⟨⟨Z594,Z4074,Z594,Z594⟩,Z1477,Z2340,Z3467⟩,⟨Z788,Z1636,Z2565,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,Z833,Z1724,Z2650⟩,⟨⟨(R u7 Z305 7),Z3942,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1028,Z2022,(R u57 Z2956 57)⟩,⟨⟨Z485,Z4019,Z485,Z485⟩,Z1288,Z2251,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R Z649 u69 69),Z4104,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u126 Z1533 126),Z2409,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,Z875,Z1814,Z2817⟩,⟨⟨(R u7 Z338 7),Z3960,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R u57 Z3123 57)⟩,⟨⟨Z520,Z4040,Z520,Z520⟩,Z1367,Z2267,Z3337⟩,⟨⟨Z704,Z4123,Z704,Z704⟩,Z1580,Z2445,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,Z1853,(R u120 Z2894 120)⟩,⟨⟨(R u65 Z418 65),Z3981,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1182,(R Z2166 u122 122),Z3214⟩,⟨⟨Z568,Z4060,Z568,Z568⟩,(R u28 Z1402 28),(R u101 Z2307 101),Z3427⟩,⟨⟨Z758,(R Z4147 u114 114),Z758,Z758⟩,Z1600,Z2488,Z3674⟩⟩,⟨⟨⟨Z184,Z3921,Z184,Z184⟩,Z973,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u57 Z2922 57)⟩,⟨⟨Z458,(R Z3999 u86 86),Z458,Z458⟩,(R u57 Z1242 57),(R Z2219 u123 123),(R Z3263 u123 123)⟩,⟨⟨(R Z598 u92 92),Z4080,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1499,(R u126 Z2358 126),Z3486⟩,⟨Z795,(R Z1653 u92 92),Z2615,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z847 65),Z1729,(R u120 Z2678 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3946,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1041,(R u120 Z2054 120),(R u57 Z3013 57)⟩,⟨⟨Z489,Z4024,Z489,Z489⟩,Z1313,Z2255,Z3309⟩,⟨⟨Z659,(R Z4108 u114 114),Z659,Z659⟩,(R u126 Z1542 126),Z2415,Z3577⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,Z882,Z1824,(R Z2829 u56 56)⟩,⟨⟨Z360,Z3964,Z360,Z360⟩,(R u7 Z1149 7),Z2112,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z526,(R Z4044 u114 114),Z526,Z526⟩,Z1384,Z2271,Z3382⟩,⟨⟨(R u7 Z722 7),Z4131,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1584,Z2458,Z3619⟩⟩,⟨⟨⟨Z153,Z3900,Z153,Z153⟩,Z945,Z1866,(R u120 (R u118 Z2900 118) 120)⟩,⟨⟨(R u65 Z428 65),Z3985,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1196,Z2170,Z3233⟩,⟨⟨Z577,Z4066,Z577,Z577⟩,(R u28 Z1411 28),(R u101 Z2316 101),Z3439⟩,⟨⟨Z771,(R Z4153 u114 114),Z771,Z771⟩,Z1605,(R u57 Z2499 57),Z3707⟩⟩,⟨⟨⟨Z189,Z3925,Z189,Z189⟩,Z999,(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨⟨Z467,(R Z4004 u86 86),Z467,Z467⟩,(R u57 Z1251 57),Z2223,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z605,Z4087,Z605,Z605⟩,Z1503,(R u126 Z2371 126),Z3510⟩,⟨Z799,(R Z1657 u92 92),Z2620,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R u1 Z5 1),(R u1 Z5 1)⟩,Z804,(R u37 (R u1 Z1678 1) 37),Z2639⟩,⟨⟨Z264,Z3930,Z264,Z264⟩,(R Z1017 u92 92),(R u37 (R u7 Z1973 7) 37),(R u121 Z2941 121)⟩,⟨⟨Z477,(R Z4010 u86 86),Z477,Z477⟩,(R u121 Z1270 121),Z2230,Z3297⟩,⟨⟨Z626,(R Z4092 u114 114),Z626,Z626⟩,Z1512,Z2385,Z3534⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3809,(R u1 Z37 1),(R u1 Z37 1)⟩,Z859,(R (R Z1761 u102 102) u114 114),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z327 71),Z3951,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1074 u69 69) u86 86) u117 117),Z2064,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z497,Z4029,Z497,Z497⟩,(R (R Z1337 u92 92) u122 122),Z2260,Z3322⟩,⟨⟨Z678,Z4115,Z678,Z678⟩,Z1560,Z2430,Z3585⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,(R (R Z913 u86 86) u114 114),Z1844,Z2850⟩,⟨⟨(R u71 Z368 71),Z3972,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1167 71),Z2140,(R u126 (R u118 Z3192 118) 126)⟩,⟨⟨Z538,Z4052,Z538,Z538⟩,(R (R Z1392 u92 92) u123 123),Z2276,Z3390⟩,⟨⟨(R u71 Z740 71),(R Z4137 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1590,Z2479,Z3656⟩⟩,⟨⟨⟨Z160,Z3908,Z160,Z160⟩,Z954,(R u37 Z1873 37),(R u57 Z2914 57)⟩,⟨⟨Z447,Z3990,Z447,Z447⟩,Z1225,Z2195,Z3241⟩,⟨⟨Z587,Z4071,Z587,Z587⟩,Z1472,Z2330,Z3456⟩,⟨⟨Z778,(R Z4166 u60 60),Z778,Z778⟩,Z1630,(R Z2562 u54 54),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,Z808,(R u101 (R u65 Z1704 65) 101),(R Z2645 u123 123)⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),Z3939,(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,(R Z1022 u92 92),(R u101 (R u71 Z1999 71) 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z481,(R Z4016 u86 86),Z481,Z481⟩,(R u121 Z1277 121),Z2238,(R u126 Z3302 126)⟩,⟨⟨Z644,(R Z4098 u60 60),Z644,Z644⟩,Z1529,Z2394,Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,Z869,Z1787,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z332 71),Z3955,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1100 u54 54),(R u57 Z2076 57),(R u57 Z3116 57)⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,(R u28 Z1346 28),Z2264,Z3331⟩,⟨⟨Z699,(R Z4120 u114 114),Z699,Z699⟩,Z1568,Z2435,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z919,Z1848,(R u120 (R u118 Z2889 118) 120)⟩,⟨⟨Z387,(R Z3977 u60 60),Z387,Z387⟩,(R u71 Z1174 71),Z2147,(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R u28 Z1397 28),(R u37 Z2294 37),Z3422⟩,⟨⟨(R u71 Z748 71),Z4142,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1595,Z2485,Z3665⟩⟩,⟨⟨⟨Z181,Z3915,Z181,Z181⟩,Z966,(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57)⟩,⟨⟨Z453,Z3994,Z453,Z453⟩,(R Z1229 u86 86),Z2205,(R Z3259 u123 123)⟩,⟨⟨(R Z595 u92 92),(R Z4076 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1495,Z2342,Z3477⟩,⟨Z790,Z1646,(R Z2566 u54 54),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),Z1726,Z2651⟩,⟨⟨(R u7 Z306 7),Z3943,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1032,Z2026,(R u57 Z3010 57)⟩,⟨⟨Z486,Z4020,Z486,Z486⟩,(R u28 Z1290 28),Z2252,(R u126 Z3306 126)⟩,⟨⟨(R Z651 u69 69),Z4105,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u126 Z1536 126),Z2411,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,Z877,Z1817,Z2819⟩,⟨⟨(R u7 Z339 7),(R Z3961 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1139 7),(R u121 Z2100 121),(R u57 Z3124 57)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,Z1378,Z2268,Z3338⟩,⟨⟨Z705,(R Z4126 u60 60),Z705,Z705⟩,Z1581,Z2455,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,Z1859,(R u120 (R u118 Z2896 118) 120)⟩,⟨⟨(R u65 Z421 65),Z3982,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1184,(R Z2167 u122 122),Z3219⟩,⟨⟨Z573,(R Z4062 u60 60),Z573,Z573⟩,(R u28 Z1405 28),(R u101 Z2310 101),Z3432⟩,⟨⟨Z762,Z4148,Z762,Z762⟩,Z1601,(R u57 Z2490 57),Z3675⟩⟩,⟨⟨⟨Z185,Z3922,Z185,Z185⟩,(R u28 Z978 28),(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨⟨Z459,(R Z4000 u86 86),Z459,Z459⟩,(R u57 Z1244 57),(R Z2220 u123 123),Z3264⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,Z1500,(R u126 Z2361 126),Z3500⟩,⟨Z796,(R Z1654 u92 92),Z2616,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z849 65),Z1730,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z319 71),Z3947,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1049 u5 5),Z2055,(R u57 Z3014 57)⟩,⟨⟨Z490,Z4025,Z490,Z490⟩,Z1319,Z2256,Z3318⟩,⟨⟨Z665,Z4109,Z665,Z665⟩,(R u126 Z1545 126),Z2418,Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,Z883,Z1839,(R Z2830 u56 56)⟩,⟨⟨(R u71 Z363 71),Z3965,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1158 71),Z2117,(R u121 Z3143 121)⟩,⟨⟨Z529,Z4045,Z529,Z529⟩,(R Z1388 u92 92),Z2272,Z3384⟩,⟨⟨Z728,Z4132,Z728,Z728⟩,Z1585,Z2460,Z3620⟩⟩,⟨⟨⟨Z154,(R Z3902 u86 86),Z154,Z154⟩,Z947,Z1867,(R u120 (R u118 Z2901 118) 120)⟩,⟨⟨Z436,Z3986,Z436,Z436⟩,(R Z1205 u56 56),Z2191,Z3234⟩,⟨⟨Z579,Z4067,Z579,Z579⟩,(R (R u28 Z1418 28) u60 60),(R u101 Z2317 101),Z3443⟩,⟨⟨Z772,(R (R Z4155 u60 60) u114 114),Z772,Z772⟩,Z1606,(R u57 Z2503 57),Z3708⟩⟩,⟨⟨⟨Z190,Z3926,Z190,Z190⟩,Z1000,(R u37 Z1912 37),(R u57 Z2928 57)⟩,⟨⟨Z469,(R Z4005 u86 86),Z469,Z469⟩,(R u57 Z1253 57),Z2224,(R u126 Z3293 126)⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,Z1505,(R u126 Z2374 126),Z3515⟩,⟨Z800,(R Z1658 u92 92),Z2630,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,Z805,(R u101 (R u65 Z1692 65) 101),(R Z2641 u123 123)⟩,⟨⟨Z267,(R Z3933 u60 60),Z267,Z267⟩,(R Z1018 u92 92),(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121)⟩,⟨⟨Z478,(R (R Z4011 u86 86) u114 114),Z478,Z478⟩,(R u121 Z1271 121),Z2232,(R u120 Z3298 120)⟩,⟨⟨Z628,Z4093,Z628,Z628⟩,Z1514,Z2388,Z3550⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,Z864,(R (R Z1763 u102 102) u114 114),(R u120 Z2691 120)⟩,⟨⟨(R u71 Z328 71),Z3952,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1079,(R u57 Z2067 57),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z500,(R Z4031 u60 60),Z500,Z500⟩,(R (R Z1338 u92 92) u122 122),Z2261,Z3323⟩,⟨⟨Z685,Z4116,Z685,Z685⟩,Z1562,Z2432,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z915 u86 86) u114 114),Z1845,(R Z2858 u117 117)⟩,⟨⟨(R u71 Z369 71),Z3973,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1169 71),Z2141,(R u126 (R u118 Z3193 118) 126)⟩,⟨⟨Z540,Z4053,Z540,Z540⟩,(R Z1393 u123 123),(R u37 Z2278 37),Z3393⟩,⟨⟨(R u71 Z742 71),Z4139,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1591,Z2481,Z3658⟩⟩,⟨⟨⟨Z161,Z3909,Z161,Z161⟩,Z958,(R u37 Z1879 37),(R u57 Z2915 57)⟩,⟨⟨Z450,Z3991,Z450,Z450⟩,(R u120 Z1226 120),Z2200,Z3247⟩,⟨⟨Z590,Z4072,Z590,Z590⟩,Z1473,Z2333,Z3458⟩,⟨Z785,Z1634,(R Z2563 u54 54),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,Z810,Z1712,(R Z2646 u123 123)⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z3940,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z1023,(R u101 (R u71 Z2000 71) 101),(R u57 Z2954 57)⟩,⟨⟨Z482,Z4017,Z482,Z482⟩,(R u121 Z1279 121),Z2241,(R u126 Z3303 126)⟩,⟨⟨(R Z646 u69 69),Z4102,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u126 Z1530 126),Z2401,Z3568⟩⟩,⟨⟨⟨Z61,Z3830,Z61,Z61⟩,Z871,Z1799,(R Z2722 u54 54)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3957 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1101 u54 54),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨Z514,Z4037,Z514,Z514⟩,(R u28 Z1347 28),Z2265,Z3333⟩,⟨⟨Z701,(R Z4121 u114 114),Z701,Z701⟩,Z1569,Z2437,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z921,Z1849,(R u120 Z2890 120)⟩,⟨⟨(R u1 Z398 1),Z3979,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1175 71),Z2152,Z3211⟩,⟨⟨Z548,Z4058,Z548,Z548⟩,(R u28 Z1399 28),Z2299,Z3424⟩,⟨⟨(R u71 Z749 71),(R Z4144 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1597,Z2486,Z3668⟩⟩,⟨⟨⟨Z182,Z3916,Z182,Z182⟩,Z969,(R u101 Z1895 101),(R u57 Z2920 57)⟩,⟨⟨Z456,(R Z3996 u60 60),Z456,Z456⟩,Z1235,Z2214,(R Z3260 u123 123)⟩,⟨⟨(R Z596 u92 92),Z4078,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1496,Z2344,Z3479⟩,⟨Z791,Z1647,(R Z2567 u54 54),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),Z1727,Z2657⟩,⟨⟨(R u7 Z315 7),Z3944,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1034,Z2029,(R u57 Z3011 57)⟩,⟨⟨Z487,Z4021,Z487,Z487⟩,(R u28 Z1291 28),Z2253,(R u120 Z3307 120)⟩,⟨⟨Z652,Z4106,Z652,Z652⟩,Z1538,Z2412,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R u65 Z65 65),(R u65 Z65 65)⟩,Z879,Z1818,Z2821⟩,⟨⟨(R u7 Z340 7),Z3962,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),(R u121 Z2102 121),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,Z1379,Z2269,Z3339⟩,⟨⟨(R u7 Z707 7),(R Z4127 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1582,Z2456,Z3616⟩⟩,⟨⟨⟨Z141,Z3898,Z141,Z141⟩,Z938,Z1860,(R u120 (R u118 Z2897 118) 120)⟩,⟨⟨(R u65 Z422 65),Z3983,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1193,(R Z2168 u122 122),Z3225⟩,⟨⟨Z574,Z4064,Z574,Z574⟩,(R u28 Z1406 28),(R u101 Z2311 101),Z3433⟩,⟨⟨Z768,(R Z4150 u60 60),Z768,Z768⟩,Z1602,(R u57 Z2493 57),Z3689⟩⟩,⟨⟨⟨Z186,Z3923,Z186,Z186⟩,Z993,(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨⟨Z460,(R Z4001 u86 86),Z460,Z460⟩,(R u57 Z1245 57),(R Z2221 u123 123),Z3274⟩,⟨⟨Z600,Z4085,Z600,Z600⟩,Z1501,(R u126 Z2365 126),Z3503⟩,⟨Z797,(R Z1655 u92 92),Z2618,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3803,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z851 65),Z1732,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z320 71),Z3948,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1060,(R u120 Z2056 120),(R u57 Z3015 57)⟩,⟨⟨Z491,Z4026,Z491,Z491⟩,Z1320,Z2257,Z3319⟩,⟨⟨Z670,(R Z4111 u60 60),Z670,Z670⟩,(R Z1547 u86 86),Z2420,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,Z892,Z1840,(R u120 Z2837 120)⟩,⟨⟨(R u71 Z365 71),Z3967,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1161 71),Z2126,(R u121 Z3144 121)⟩,⟨⟨Z531,(R Z4047 u60 60),Z531,Z531⟩,(R (R Z1389 u92 92) u123 123),Z2273,Z3385⟩,⟨⟨(R u71 Z733 71),Z4133,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1586,Z2461,Z3647⟩⟩,⟨⟨⟨Z156,Z3903,Z156,Z156⟩,Z948,Z1868,(R u120 Z2903 120)⟩,⟨⟨Z440,Z3987,Z440,Z440⟩,Z1213,Z2192,Z3235⟩,⟨⟨Z581,Z4068,Z581,Z581⟩,Z1447,(R u101 Z2320 101),Z3451⟩,⟨⟨Z773,(R Z4157 u114 114),Z773,Z773⟩,(R u28 Z1613 28),(R u121 Z2529 121),Z3710⟩⟩,⟨⟨⟨Z191,(R Z3927 u114 114),Z191,Z191⟩,Z1002,(R Z1931 u54 54),(R u57 Z2929 57)⟩,⟨⟨Z470,(R Z4007 u86 86),Z470,Z470⟩,(R u57 Z1254 57),Z2225,(R u126 Z3294 126)⟩,⟨⟨(R Z620 u5 5),Z4089,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1506,(R Z2377 u102 102),Z3519⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),Z2632,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R u1 Z7 1),(R u1 Z7 1)⟩,Z806,(R u101 (R u65 Z1698 65) 101),(R Z2642 u123 123)⟩,⟨⟨Z284,(R Z3934 u60 60),Z284,Z284⟩,(R Z1020 u92 92),(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121)⟩,⟨⟨Z479,(R Z4012 u86 86),Z479,Z479⟩,(R u121 Z1274 121),Z2234,(R u120 Z3299 120)⟩,⟨⟨Z635,Z4094,Z635,Z635⟩,Z1517,Z2389,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,Z865,Z1765,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z330 71),Z3953,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1097,(R u57 Z2070 57),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z503,Z4033,Z503,Z503⟩,(R (R Z1340 u92 92) u122 122),Z2262,Z3327⟩,⟨⟨Z695,Z4117,Z695,Z695⟩,Z1563,Z2433,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z916 u86 86) u114 114),Z1846,(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨(R u71 Z370 71),(R Z3974 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1171 71),Z2142,(R u126 Z3200 126)⟩,⟨⟨Z541,Z4055,Z541,Z541⟩,(R u28 Z1395 28),(R u37 Z2285 37),Z3397⟩,⟨⟨(R u71 Z745 71),Z4140,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1592,Z2482,Z3661⟩⟩,⟨⟨⟨Z162,Z3910,Z162,Z162⟩,Z961,(R u37 Z1880 37),(R u57 Z2916 57)⟩,⟨⟨Z451,Z3992,Z451,Z451⟩,(R u120 Z1227 120),Z2201,Z3257⟩,⟨⟨(R Z593 u92 92),(R Z4073 u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1476,Z2336,Z3463⟩,⟨Z787,Z1635,(R Z2564 u54 54),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,Z811,Z1723,Z2647⟩,⟨⟨(R u7 Z304 7),(R Z3941 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1025,Z2011,(R u57 Z2955 57)⟩,⟨⟨Z483,Z4018,Z483,Z483⟩,Z1282,Z2250,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z647 u69 69),Z4103,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1532,Z2404,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,Z873,Z1813,Z2806⟩,⟨⟨Z334,Z3959,Z334,Z334⟩,(R Z1102 u54 54),(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨⟨Z515,Z4038,Z515,Z515⟩,(R u28 Z1349 28),Z2266,Z3335⟩,⟨⟨Z702,Z4122,Z702,Z702⟩,Z1579,Z2440,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,Z1851,(R u120 Z2892 120)⟩,⟨⟨(R u65 Z415 65),(R Z3980 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1177,(R Z2164 u122 122),Z3213⟩,⟨⟨(R u28 Z549 28),(R Z4059 u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1400 28),(R u101 Z2304 101),Z3425⟩,⟨⟨(R u71 Z751 71),Z4146,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1598,Z2487,Z3670⟩⟩,⟨⟨⟨Z183,Z3920,Z183,Z183⟩,Z970,(R u101 Z1898 101),(R u57 Z2921 57)⟩,⟨⟨Z457,Z3998,Z457,Z457⟩,(R u57 Z1239 57),(R Z2217 u123 123),(R Z3262 u123 123)⟩,⟨⟨(R Z597 u92 92),Z4079,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1498,Z2347,Z3483⟩,⟨Z794,Z1652,Z2594,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z845 65),Z1728,Z2663⟩,⟨⟨(R u7 Z316 7),Z3945,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1038,(R Z2034 u56 56),(R u57 Z3012 57)⟩,⟨⟨Z488,Z4022,Z488,Z488⟩,(R u28 Z1302 28),Z2254,(R u120 Z3308 120)⟩,⟨⟨Z657,Z4107,Z657,Z657⟩,(R u126 Z1539 126),Z2414,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,Z881,Z1819,Z2824⟩,⟨⟨(R u7 Z341 7),Z3963,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),(R u121 Z2106 121),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,Z1381,Z2270,Z3357⟩,⟨⟨(R u7 Z716 7),Z4130,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1583,Z2457,Z3618⟩⟩,⟨⟨⟨Z152,Z3899,Z152,Z152⟩,Z944,Z1865,(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨(R u65 Z424 65),Z3984,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1194,(R Z2169 u122 122),Z3232⟩,⟨⟨Z576,Z4065,Z576,Z576⟩,(R u28 Z1408 28),(R u101 Z2313 101),Z3437⟩,⟨⟨Z770,Z4152,Z770,Z770⟩,Z1603,(R u57 Z2497 57),Z3690⟩⟩,⟨⟨⟨Z187,Z3924,Z187,Z187⟩,Z997,(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨⟨Z461,(R Z4002 u86 86),Z461,Z461⟩,(R u57 Z1248 57),(R Z2222 u123 123),(R u126 Z3291 126)⟩,⟨⟨Z602,Z4086,Z602,Z602⟩,Z1502,(R u126 Z2367 126),Z3505⟩,⟨Z798,Z1656,Z2619,Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3805,Z35,Z35⟩,(R u65 Z853 65),Z1753,Z2682⟩,⟨⟨(R u71 Z321 71),Z3949,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),(R u120 Z2057 120),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z492,Z4027,Z492,Z492⟩,Z1331,Z2258,Z3320⟩,⟨⟨Z673,Z4113,Z673,Z673⟩,Z1553,Z2421,Z3581⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,Z1842,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z366 71),Z3968,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1163 71),Z2138,(R u121 Z3150 121)⟩,⟨⟨Z532,Z4049,Z532,Z532⟩,(R (R Z1390 u92 92) u123 123),Z2274,Z3386⟩,⟨⟨(R u71 Z736 71),(R Z4134 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1588,Z2462,Z3652⟩⟩,⟨⟨⟨Z157,Z3904,Z157,Z157⟩,Z950,Z1869,(R u120 Z2904 120)⟩,⟨⟨Z444,Z3988,Z444,Z444⟩,(R u120 Z1215 120),Z2193,Z3236⟩,⟨⟨Z583,Z4069,Z583,Z583⟩,Z1469,Z2325,Z3452⟩,⟨⟨Z774,(R Z4159 u60 60),Z774,Z774⟩,(R u28 Z1619 28),(R (R Z2537 u114 114) u117 117),Z3712⟩⟩,⟨⟨⟨Z192,(R Z3928 u114 114),Z192,Z192⟩,Z1008,(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121)⟩,⟨⟨Z472,(R Z4008 u86 86),Z472,Z472⟩,(R u121 Z1265 121),Z2227,(R u120 Z3295 120)⟩,⟨⟨(R Z621 u5 5),Z4090,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1508,Z2382,Z3530⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),Z2633,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
