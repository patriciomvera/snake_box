import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2295020 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 1015887) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 132504104607919) (lf 5704851481) (lf 3211535)) (node (lf 47832447000599) (lf 35738222026797) (lf 1153045214564942032) (lf 3244369)) (node (lf 14966841503) (lf 11806208975238511067168) (lf 59930162339885) (lf 12885426183)) (node (lf 1044936280432230536) (lf 100344827939109294114897932) (lf 8523817079) (lf 123157516910646))) (node (node (node (lf 1155085) (lf 14362280022) (lf 1155085) (lf 1155085)) (lf 1351829) (lf 1810525) (lf 3440925)) (node (lf 84626873552489231146975240) (lf 12953559213) (lf 1892455) (lf 3375461)) (node (lf 123705863954589) (lf 581699) (lf 132507192090855) (lf 109961363914776)) (node (lf 26941055082509) (lf 909391) (lf 8523833451) (lf 12483264570))) (node (node (node (lf 1302673) (lf 15436054630) (lf 1302673) (lf 1302673)) (lf 855785096552431766) (lf 123160135041180) (lf 3309873)) (node (lf 120409073885339) (lf 69823216705567) (lf 57731273498697) (lf 3375473)) (node (lf 2617548835) (lf 127008023060679) (lf 62129722695729) (lf 109961632350236)) (node (lf 4228259887) (lf 123709085524113) (lf 141304358887647) (lf 15033172035))) (node (node (lf 14027202705) (lf 1581241) (lf 9371954918371161129118) (lf 3522881)) (node (lf 2214846487) (lf 140200551866543) (lf 7449960491) (lf 3219847)) (node (lf 15503581351) (lf 876623) (lf 9445818464107210014928) (lf 11543412780)) (node (lf 8781505959783715651750) (lf 122060220711062) (lf 3187075) (lf 13422788680)))) (node (node (node (node (lf 78582687194285503361908741) (lf 14362001492) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106114751766673) (lf 8120967193) (lf 3326223)) (node (lf 14429659287) (lf 68723570860077) (lf 1153045214564843680) (lf 3359063)) (node (lf 53328528793629) (lf 106115691421857) (lf 132507057627309) (lf 15033171975)) (node (lf 32438613270563) (lf 14027432077) (lf 8523800679) (lf 12214796342))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 31339772796967) (lf 68725987057749) (lf 3293473)) (node (lf 720660063086346376) (lf 1564735) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 88521223381137) (lf 55530505183301) (lf 140203907735727) (lf 117657945423896)) (node (lf 90673421238059478307602444) (lf 1958095) (lf 1711436586065690716) (lf 13893107776))) (node (node (node (lf 113261375897744) (lf 139654083887216) (lf 113261375897744) (lf 113261375897744)) (lf 1515577) (lf 69825498701855) (lf 3522871)) (node (lf 85835946946058649289785356) (lf 106115691405495) (lf 62129454227529) (lf 3482023)) (node (lf 87650737709102135901454371) (lf 1646665) (lf 13577312605488510795824) (lf 123155772080156)) (node (lf 4228243495) (lf 5839167571) (lf 140754602934462) (lf 983107))) (node (node (lf 1269911) (lf 1531963) (lf 6510338129) (lf 3342661)) (node (lf 4228112411) (lf 7084410014100092207262) (lf 16040943787) (lf 3441021)) (node (lf 11879637157) (lf 1695949) (lf 9445818464106941382832) (lf 126455380754476)) (node (lf 62126769446959) (lf 122060220711062) (lf 3285391) (lf 14362001487)))) (node (node (node (node (lf 581639) (lf 16107044948) (lf 581639) (lf 581639)) (lf 16174817457) (lf 6241869907) (lf 3424537)) (node (lf 12282224791) (lf 68723839311901) (lf 6778806307) (lf 3211615)) (node (lf 35736342732817) (lf 141300197630113) (lf 62129856929895) (lf 983047)) (node (lf 129205167038635) (lf 15906611405) (lf 7986798647) (lf 13893058618))) (node (node (node (lf 112161729937549) (lf 139653010145376) (lf 112161729937549) (lf 112161729937549)) (lf 34638307581975) (lf 68725718556701) (lf 3227943)) (node (lf 828750302635262088) (lf 35738356211759) (lf 130857454854310) (lf 3359083)) (node (lf 123705863938193) (lf 55530505150469) (lf 9372022478413690945710) (lf 131951596797976)) (node (lf 6936768500368374268044) (lf 62127843418129) (lf 1711436585126035516) (lf 12885721152))) (node (node (lf 3288604689) (lf 66524816023577) (lf 123710025195735) (lf 3440955)) (node (lf 121506572230797) (lf 106115691372719) (lf 16175145191) (lf 3252619)) (node (lf 1315075282931302404) (lf 1044949476249747652) (lf 141303419363565) (lf 10469965852)) (node (lf 12819243183) (lf 5704933445) (lf 141304358904001) (lf 13893173320))) (node (node (lf 46730922074117) (lf 94905178124557991190806554) (lf 12986944728738600452128) (lf 3162443)) (node (lf 6375858207) (lf 35738356260921) (lf 68726792478821) (lf 3359103)) (node (lf 12416508041) (lf 1925327) (lf 974931) (lf 139649520484396)) (node (lf 62126769446929) (lf 5839167513) (lf 3424517) (lf 819279)))) (node (node (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 3691405347) (lf 14967087323) (lf 3277083)) (node (lf 1253401) (lf 106115557187741) (lf 13134568226422340206660) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 9445602264933595480224) (lf 69826572574767) (lf 100065759117336)) (node (lf 26941055131685) (lf 1695823) (lf 8523849851) (lf 12483067962))) (node (node (node (lf 385055) (lf 1015908) (lf 385055) (lf 385055)) (lf 93696104703966975552176150) (lf 123709890977949) (lf 3522861)) (node (lf 1270064574955225115) (lf 69823350956063) (lf 130857387475110) (lf 3260783)) (node (lf 123708011454617) (lf 13691846853) (lf 62129856946225) (lf 94568469331996)) (node (lf 8707709976289488437388) (lf 101553901283135817486237712) (lf 14093884496544902398014) (lf 12885917760))) (node (node (lf 10805715081) (lf 12416639129) (lf 140202833862815) (lf 3375425)) (node (lf 8117414157133615939724) (lf 140200686117023) (lf 1925227) (lf 3449251)) (node (lf 56628540203047) (lf 1044949476249747592) (lf 141303419347177) (lf 102266124582956)) (node (lf 16040452267) (lf 1761367) (lf 141304291786944) (lf 13422592072))) (node (node (lf 1286293) (lf 104466222637210) (lf 123710025113761) (lf 3293515)) (node (lf 12819095707) (lf 96716463925156082222497824) (lf 68727060930637) (lf 3473791)) (node (lf 15637880969) (lf 5436448837) (lf 1007667) (lf 12214460470)) (node (lf 106114751783085) (lf 6510256201) (lf 3178761) (lf 16107044943))))) (node (node (node (node (node (lf 4630585349) (lf 1695868) (lf 4630585349) (lf 4630585349)) (lf 12953460909) (lf 8120868889) (lf 3244303)) (node (lf 10256777031044749778950) (lf 35738222026781) (lf 1013431976714698912) (lf 3227987)) (node (lf 1318945) (lf 11806208974138999439392) (lf 68726792233005) (lf 1695751)) (node (lf 1044936280432214152) (lf 14027432133) (lf 8121147495) (lf 12214632502))) (node (node (node (lf 24740957921293) (lf 14362312790) (lf 24740957921293) (lf 24740957921293)) (lf 103366442385556) (lf 68725987057755) (lf 3522845)) (node (lf 88520954929289) (lf 12953559197) (lf 61029942616103) (lf 3391845)) (node (lf 106113677910169) (lf 680003) (lf 140203907735787) (lf 10201194520)) (node (lf 59926672416781) (lf 1712335) (lf 8523833435) (lf 12885450816))) (node (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 104465954168998) (lf 1826911) (lf 3359031)) (node (lf 1286173) (lf 69823216672815) (lf 66528037642343) (lf 3408241)) (node (lf 2885984291) (lf 117661570236615) (lf 62129722499121) (lf 13892812828)) (node (lf 7449485359) (lf 132505178546321) (lf 140203773386943) (lf 819267))) (node (node (lf 7674638256168252833928) (lf 12953526425) (lf 9371950412022486253726) (lf 3547567)) (node (lf 4228128799) (lf 140200551866527) (lf 109412288176133265261609002) (lf 3375485)) (node (lf 15503646887) (lf 745539) (lf 9445818464107210014896) (lf 117659287601196)) (node (lf 1450033) (lf 14899929238) (lf 3195139) (lf 139651399532616)))) (node (node (node (node (lf 73735) (lf 15033172052) (lf 73735) (lf 73735)) (lf 132504104607917) (lf 8120770585) (lf 3162391)) (node (lf 100615985504407) (lf 68723570860061) (lf 1153045214430625952) (lf 3178845)) (node (lf 35736342749209) (lf 141300197744829) (lf 131957302051020) (lf 819207)) (node (lf 58827831877675) (lf 14832738501) (lf 8523800663) (lf 12214829110))) (node (node (node (lf 112711552868493) (lf 131956428636256) (lf 112711552868493) (lf 112711552868493)) (lf 34638441930791) (lf 53332555767837) (lf 3359011)) (node (lf 828750302635278484) (lf 35738356244535) (lf 128108608413863) (lf 3408231)) (node (lf 106113677893785) (lf 55531042054213) (lf 140203773485287) (lf 123155503644696)) (node (lf 103915728511147) (lf 1712209) (lf 1711436586065690684) (lf 12885590080))) (node (node (node (lf 1187857) (lf 1015928) (lf 1187857) (lf 1187857)) (lf 35737953558553) (lf 69825364451415) (lf 3309881)) (node (lf 85837127663781805736280084) (lf 106115691405487) (lf 66527500738633) (lf 3359091)) (node (lf 1351717) (lf 44535120453701) (lf 13577312605488242360368) (lf 10469802012)) (node (lf 7449468967) (lf 6107603027) (lf 1153061708313116862) (lf 1015875))) (node (node (lf 10335994004) (lf 94905178124558541550665770) (lf 6510338081) (lf 3211591)) (node (lf 6375596059) (lf 9371810785588483047582) (lf 130857723322538) (lf 3473789)) (node (lf 11208532105) (lf 1794253) (lf 9445818463007429755056) (lf 131952938975276)) (node (lf 35737416605713) (lf 6510272597) (lf 3293443) (lf 14362992726)))) (node (node (node (node (lf 13745036271621) (lf 983124) (lf 13745036271621) (lf 13745036271621)) (lf 16174686353) (lf 6241869851) (lf 3522841)) (node (lf 14429905047) (lf 68723570745373) (lf 6913024035) (lf 3244383)) (node (lf 53330676293661) (lf 7121298999747529801888) (lf 69826572574827) (lf 1015815)) (node (lf 128654538801323) (lf 14832738445) (lf 7986667575) (lf 12482936890))) (node (node (node (lf 112161730035853) (lf 15435874404) (lf 112161730035853) (lf 112161730035853)) (lf 93694038668630720082395158) (lf 68725718491165) (lf 3260711)) (node (lf 1269787) (lf 35738356211743) (lf 1071984270166769830) (lf 3309933)) (node (lf 123708011454621) (lf 55531042021381) (lf 1974385) (lf 10201530392)) (node (lf 8707709976289488486564) (lf 62127843385361) (lf 2089087) (lf 126456722931776))) (node (node (lf 5436088337) (lf 1405189058262908952) (lf 140202833862875) (lf 3522875)) (node (lf 88521223348365) (lf 106115691372703) (lf 15638257865) (lf 3375481)) (node (lf 1417381) (lf 936859236700815496) (lf 132507192107217) (lf 10469998620)) (node (lf 16040468655) (lf 6241820741) (lf 141304358772929) (lf 13422461000))) (node (node (lf 46731190509573) (lf 105015911211163) (lf 123710025212113) (lf 3195211)) (node (lf 10805829787) (lf 35738356228145) (lf 68726792478765) (lf 3383707)) (node (lf 15637733513) (lf 1925339) (lf 974899) (lf 102266795671606)) (node (lf 11215908654132681342992) (lf 8120967255) (lf 3482023) (lf 1695844)))) (node (node (node (node (lf 13490069641) (lf 14362116182) (lf 13490069641) (lf 13490069641)) (lf 3959840803) (lf 14832853147) (lf 3326235)) (node (lf 2214797335) (lf 12685107373) (lf 13134568226422340206628) (lf 3342687)) (node (lf 87046201075363972919787536) (lf 9445602264933327044768) (lf 69826438324327) (lf 102264782405656)) (node (lf 26941055131661) (lf 663631) (lf 8389615723) (lf 126456320278586))) (node (node (node (lf 647199) (lf 17046683748) (lf 647199) (lf 647199)) (lf 93696104730989123407757334) (lf 123709890863261) (lf 3178801)) (node (lf 1270064576834289691) (lf 34638576148511) (lf 1908841) (lf 3285391)) (node (lf 123708011454609) (lf 1671365) (lf 62129856913489) (lf 100066027552796)) (node (lf 1433647) (lf 132505178579145) (lf 14093884496544365527102) (lf 1695811))) (node (node (lf 11879456905) (lf 12953526455) (lf 140202699612375) (lf 3408193)) (node (lf 8117414155484147122316) (lf 105015911309487) (lf 7449976939) (lf 3473785)) (node (lf 10846928735012479320070) (lf 1044949476249731208) (lf 132507057856721) (lf 105564659515436)) (node (lf 12819226791) (lf 103367511432038389123694614) (lf 141304291655872) (lf 126457259802696))) (node (node (lf 10537345173) (lf 103366643761306) (lf 141302345490593) (lf 3342667)) (node (lf 14966579355) (lf 11806208975238779568176) (lf 68727060930605) (lf 3506559)) (node (lf 828759099600830600) (lf 6241787981) (lf 811091) (lf 13893025846)) (node (lf 132503030849709) (lf 8120967253) (lf 3227913) (lf 16107823216))))) (node (node (node (node (node (lf 4630618117) (lf 17046683727) (lf 4630618117) (lf 4630618117)) (lf 11879686289) (lf 8120967241) (lf 3260687)) (node (lf 10671562903) (lf 68723839311931) (lf 1153045214564941984) (lf 3391829)) (node (lf 18144022470681) (lf 106115691421881) (lf 110016382146554406048989228) (lf 688135)) (node (lf 1400875) (lf 14832771277) (lf 8121147479) (lf 126456051843126))) (node (node (node (lf 24740957888517) (lf 139652339056726) (lf 24740957888517) (lf 24740957888517)) (lf 1499191) (lf 68725718605909) (lf 3178785)) (node (lf 88520954912905) (lf 106115557073053) (lf 108203214782563847118798918) (lf 3424613)) (node (lf 123705863954585) (lf 811075) (lf 140203907735783) (lf 13892780056)) (node (lf 59927477723173) (lf 1695943) (lf 8523833403) (lf 109964048269376))) (node (node (node (lf 1433759) (lf 16107110512) (lf 1433759) (lf 1433759)) (lf 104465954168982) (lf 69825498701915) (lf 3408183)) (node (lf 18143888236557) (lf 69823216672799) (lf 66527500755017) (lf 3441009)) (node (lf 2886000675) (lf 126457663258823) (lf 13577312605488510992464) (lf 10469670940)) (node (lf 3154468903) (lf 132506252353681) (lf 140754603065566) (lf 15435874371))) (node (node (lf 1237141) (lf 1515673) (lf 1843297) (lf 3178821)) (node (lf 6375612447) (lf 140200551833775) (lf 16040960235) (lf 3391869)) (node (lf 127005875364007) (lf 876635) (lf 8892402629997261095088) (lf 123156845821996)) (node (lf 35737416622125) (lf 14430027926) (lf 3227907) (lf 688207)))) (node (node (node (node (lf 188423) (lf 819284) (lf 188423) (lf 188423)) (lf 132503030833297) (lf 1794139) (lf 3227927)) (node (lf 118208171548823) (lf 35738221912093) (lf 6913040483) (lf 3244381)) (node (lf 18143888220177) (lf 141300197744817) (lf 130307833036972) (lf 15435874311)) (node (lf 10994736874783114616866) (lf 15906480325) (lf 8523800631) (lf 105565599039546))) (node (node (node (lf 112711552966797) (lf 15033368672) (lf 112711552966797) (lf 112711552966797)) (lf 34638441930775) (lf 68725987057693) (lf 3309861)) (node (lf 828746454143238280) (lf 35738356244511) (lf 131407143297191) (lf 3424615)) (node (lf 123705863938201) (lf 55531042086981) (lf 140203773452463) (lf 10201366552)) (node (lf 103915460059277) (lf 62127843418185) (lf 1711436586065559612) (lf 117660629778496))) (node (node (node (lf 3288473613) (lf 17046683768) (lf 3288473613) (lf 3288473613)) (lf 66524816023607) (lf 69825364418591) (lf 3359035)) (node (lf 85837127663780156267462668) (lf 106115691405471) (lf 66528037642313) (lf 3391859)) (node (lf 55528357404707) (lf 4899528773) (lf 13577312604388730732592) (lf 126454307012636)) (node (lf 7449600047) (lf 12470404365078758056002) (lf 140203706269886) (lf 17046683715))) (node (node (lf 1220629) (lf 94905178124558541550665754) (lf 6510321697) (lf 3227975)) (node (lf 4228112407) (lf 9371806279240076607646) (lf 1941613) (lf 3506557)) (node (lf 15637733541) (lf 1925325) (lf 1007735) (lf 11543707692)) (node (lf 62126769446957) (lf 5839167561) (lf 3326211) (lf 15033172047)))) (node (node (node (node (lf 9740205138888510980100) (lf 1015892) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132504104607889) (lf 6376087579) (lf 3162395)) (node (lf 118209782210711) (lf 12953559227) (lf 59930430972003) (lf 3277151)) (node (lf 35736342700049) (lf 9445602264933595545776) (lf 69826572574823) (lf 85772107743256)) (node (lf 128655344124075) (lf 15906480269) (lf 8121032761) (lf 117660227125306))) (node (node (node (lf 253969) (lf 16107044964) (lf 253969) (lf 253969)) (lf 93696104730989123407855654) (lf 105180088500219139439820828) (lf 3326247)) (node (lf 32437673631771) (lf 69823350956087) (lf 127558852591782) (lf 3211631)) (node (lf 106113677861009) (lf 97926090784102505085681668) (lf 62129856946281) (lf 10201563160)) (node (lf 8707655931444491223180) (lf 62128917192721) (lf 14093884496544902529118) (lf 131954281152576))) (node (node (lf 5436219409) (lf 12953526455) (lf 140202833862871) (lf 3277119)) (node (lf 6936696433977169445004) (lf 140200686117047) (lf 16175145161) (lf 3408249)) (node (lf 1368103) (lf 8560226109437932765320) (lf 132507192107185) (lf 139648446742556)) (node (lf 11745452199) (lf 5704818709) (lf 141303419248833) (lf 117661166649416))) (node (node (lf 10537345173) (lf 855787295844155546) (lf 141302345490653) (lf 3244363)) (node (lf 10805829783) (lf 35738356228129) (lf 68727060930661) (lf 3408255)) (node (lf 11879620745) (lf 128657491869900) (lf 1007715) (lf 105565330604086)) (node (lf 11216124826914795126800) (lf 8120885321) (lf 3490053) (lf 15435874383)))) (node (node (node (node (lf 13490135177) (lf 126458199326806) (lf 13490135177) (lf 13490135177)) (lf 12684927125) (lf 14967070875) (lf 3375389)) (node (lf 2214797333) (lf 12685107357) (lf 13134568224772871192612) (lf 3490145)) (node (lf 88521357631641) (lf 9445602263833815416992) (lf 69826438291503) (lf 105563317338136)) (node (lf 59926672416811) (lf 647239) (lf 8389615707) (lf 131953878499386))) (node (node (node (lf 647215) (lf 131956831289446) (lf 647215) (lf 647215)) (lf 93696104730988573316399126) (lf 123160135155868) (lf 3244337)) (node (lf 102815008792731) (lf 69823216705591) (lf 62129454243941) (lf 3309935)) (node (lf 8264866511433774596240) (lf 1630279) (lf 62129856913457) (lf 102265050841116)) (node (lf 3288719403) (lf 132506252353741) (lf 14093884494345342271550) (lf 688195))) (node (node (lf 11879587985) (lf 106115288719513) (lf 140202699579551) (lf 3440961)) (node (lf 8117414157133615890572) (lf 105015911309471) (lf 7315742763) (lf 3539321)) (node (lf 10847144907794593103878) (lf 647245) (lf 141303419347121) (lf 109962706092076)) (node (lf 16040452263) (lf 122609976533143) (lf 141303352131776) (lf 131954818023496))) (node (node (lf 1237015) (lf 104466155389082) (lf 123709890896033) (lf 3490125)) (node (lf 12819095703) (lf 11806208975238779568160) (lf 68726792429645) (lf 3539327)) (node (lf 1044936280432230564) (lf 6241755205) (lf 811059) (lf 12214501430)) (node (lf 12953460911) (lf 6510256153) (lf 3326217) (lf 983119))))) (node (node (node (node (node (lf 4630814725) (lf 17047347326) (lf 4630814725) (lf 4630814725)) (lf 16174686381) (lf 6510157849) (lf 3293455)) (node (lf 12282175639) (lf 33539064438813) (lf 9445746397716005126304) (lf 3424597)) (node (lf 35736342749213) (lf 106115691421873) (lf 132507057873069) (lf 14362001415)) (node (lf 32438747504683) (lf 15906513101) (lf 8121147447) (lf 131953610063926))) (node (node (node (lf 42334217805837) (lf 15033204832) (lf 42334217805837) (lf 42334217805837)) (lf 34638441930803) (lf 68725718605853) (lf 3277089)) (node (lf 6789122479188201341064) (lf 12684992669) (lf 108203214782563847118798886) (lf 3457381)) (node (lf 123708011454623) (lf 1613893) (lf 132507192058031) (lf 10201235480)) (node (lf 90673421238059478307651620) (lf 1827023) (lf 68726792364093) (lf 12885549120))) (node (node (node (lf 1695903) (lf 16107143280) (lf 1695903) (lf 1695903)) (lf 101167352037526) (lf 69825498701911) (lf 3424567)) (node (lf 51129505521691) (lf 96114251522628260181950494) (lf 66528037642341) (lf 3457393)) (node (lf 6644097059) (lf 126458200178887) (lf 13577312605488510992432) (lf 117658213859356)) (node (lf 7449468971) (lf 8855378520966094717072) (lf 140754603065534) (lf 16107044931))) (node (node (lf 1269909) (lf 12953526425) (lf 6510338141) (lf 3227973)) (node (lf 2080595991) (lf 140200551833759) (lf 15906726059) (lf 3416479)) (node (lf 126456052433063) (lf 12175328519692063703106) (lf 9445818464107209818288) (lf 11543543852)) (node (lf 62125695688749) (lf 122060220711062) (lf 3252619) (lf 1695828)))) (node (node (node (node (lf 319495) (lf 15435874388) (lf 319495) (lf 319495)) (lf 12953460881) (lf 6376104027) (lf 3408153)) (node (lf 118209782161559) (lf 68723839311917) (lf 7181475939) (lf 3277149)) (node (lf 35736342732825) (lf 141300197744801) (lf 1957999) (lf 16107044871)) (node (lf 102816082665643) (lf 13758931085) (lf 7986798679) (lf 109963645616186))) (node (node (node (lf 112160656195725) (lf 15033401440) (lf 112160656195725) (lf 112160656195725)) (lf 65425170178103) (lf 68725718556749) (lf 3211559)) (node (lf 828750302635278472) (lf 69823350956091) (lf 130857454854342) (lf 3457383)) (node (lf 106113677893777) (lf 46734412128261) (lf 8855513644349823500462) (lf 126454038577176)) (node (lf 130304812884133) (lf 62128917192781) (lf 14020088513050138345532) (lf 123158187999296))) (node (node (lf 3288473609) (lf 66524279136281) (lf 105784551419033653416149022) (lf 3391803)) (node (lf 85837127663781805736230924) (lf 140200686117051) (lf 132506789404873) (lf 3424627)) (node (lf 55528357404677) (lf 5436416069) (lf 132507192107241) (lf 131951865233436)) (node (lf 11879702695) (lf 6241820755) (lf 141304358904033) (lf 13422420040))) (node (node (lf 46731190542357) (lf 94905178124558541550600218) (lf 53332555735073) (lf 3342663)) (node (lf 6375596055) (lf 1581121) (lf 68727060930667) (lf 3539325)) (node (lf 11879637129) (lf 1794255) (lf 974947) (lf 11543740460)) (node (lf 62125695672337) (lf 8120885333) (lf 3350935) (lf 15034081376)))) (node (node (node (node (lf 10268844169) (lf 17046683732) (lf 10268844169) (lf 10268844169)) (lf 3959873587) (lf 6107586587) (lf 3195163)) (node (lf 963870386419859607) (lf 106115557187757) (lf 59930162274341) (lf 3293535)) (node (lf 53330676293657) (lf 9445602264933595545760) (lf 62129856897071) (lf 94568200896536)) (node (lf 1417261) (lf 8707854109071898083468) (lf 1693419988264484920) (lf 123157785346106))) (node (node (node (lf 647185) (lf 983140) (lf 647185) (lf 647185)) (lf 93696104730989123407855638) (lf 105181121517887267174711324) (lf 3309867)) (node (lf 50031738724379) (lf 69823350956079) (lf 1071984270166769830) (lf 3244399)) (node (lf 123705863905425) (lf 97926681079912863791333380) (lf 62129856946257) (lf 139648178307096)) (node (lf 8707709976289488486540) (lf 101553310987325458780586000) (lf 14093884496544902529086) (lf 12885884992))) (node (node (lf 10805715085) (lf 1515703) (lf 123710025162911) (lf 3350935)) (node (lf 8117414157133615939732) (lf 140200686117039) (lf 131957033582792) (lf 3424633)) (node (lf 56628540137507) (lf 1044945627757707400) (lf 132507191877809) (lf 100067101294636)) (node (lf 12819226795) (lf 12544200348022960848916) (lf 141304291786976) (lf 123158724870216))) (node (node (lf 1253525) (lf 104466222637226) (lf 123710025212065) (lf 3260747)) (node (lf 12819112095) (lf 35738222010417) (lf 62129722662957) (lf 3441023)) (node (lf 15637717129) (lf 1679437) (lf 1007699) (lf 109963377180726)) (node (lf 11879702701) (lf 8120885273) (lf 3547567) (lf 15436734566)))) (node (node (node (node (lf 109961364504713) (lf 131955757547606) (lf 109961364504713) (lf 109961364504713)) (lf 1548453) (lf 122060556427418) (lf 3391773)) (node (lf 2214797321) (lf 103916399599773) (lf 13134568226422339960868) (lf 3514795)) (node (lf 106113677910173) (lf 565315) (lf 110620845065368920025317422) (lf 10201096216)) (node (lf 33538393350181) (lf 778319) (lf 8389615675) (lf 12483231802))) (node (node (node (lf 9961593105864873607174) (lf 15436021862) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015642742935) (lf 121510666272924) (lf 3260721)) (node (lf 12550643867) (lf 69823216705583) (lf 66527500755045) (lf 3342703)) (node (lf 8265006124671624773776) (lf 98530627489893313900199942) (lf 62129856716849) (lf 105563585773596)) (node (lf 3288719399) (lf 132506252353737) (lf 115457101795695841518534718) (lf 14362001475))) (node (node (lf 14027071633) (lf 12416639129) (lf 8265145767599913156766) (lf 3506497)) (node (lf 2214846491) (lf 140200551866551) (lf 7449960547) (lf 3187075)) (node (lf 12282355879) (lf 745551) (lf 132507057660081) (lf 13892943916)) (node (lf 16040583343) (lf 14899929286) (lf 3162371) (lf 13422755912))) (node (node (lf 30238650343447) (lf 1548349) (lf 141302345474209) (lf 3178833)) (node (lf 14966579351) (lf 11806208975238779502624) (lf 68726792429613) (lf 10200743943)) (node (lf 1044936279761125512) (lf 7315628109) (lf 13651140118577370775602) (lf 117659958689846)) (node (lf 16174686383) (lf 8120868937) (lf 3162383) (lf 1695864))))))
set_option maxRecDepth 524288 in
private def p2295020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfbc201872893a7025412249d1883217224e7c4550b990f8604783e0939b007405849cb853e27260c88276938f166449288690b5127161c283910acd270e263849a889b113422588b0938305540c049bf8ba214942b149bb937600fa4dec3ff07f61f5a4ddc5ff0dbe18924dcc04300820bb24dbc52b0b8d26d6046845707c126ce1d383a3091126c62cc85ac87cf0d041f349af86d20dbc21f46718ce20d9a302c6bb0c0926b61fd84030e5526ae1fd83ef1031106e20d8278935316142c3877e934f00a406a49a5899e14942b449a3818610fa4d0c5230a0e159a4cfc4770276224c47585290b952676133831c93370d041ef499981fa01aa474c2450486022c474498b867a262a4cbc087014d26560af8242932715a42b5839109ca0dd24c8c41907bd253e2c0894e931f0e2c1c283509147143c45148c7862e0c7407e88c6931b0b4c168804893170c9c1a84989841e231a4c3c2e505ce01224c2c3c10911260e04780ae9303005c031497f87520e8c2b4497d89fe13ec41a444182c214b4258443d88820dac21e497b89d2064a4bcc0bf01ad25de10989198036060247fc5990b71037647f8919025203722efc6df0bbe0002333c6d10ccd25d600e81808bf71b442fd49738a4a12ba464c25b1191029602c80a5003d25c62cf896f885a16b24b6c261044519ee33d83669197091c12281db119525ae151822292d31a9c24d4357803a0d5a4b3c07f0bcd2596195895292c716ac456854c92c302042c982368c7708240fc804883e707cc31d803e91b31264353c8d90d4d184e27a85aa8c231b6430845f78bee184a300c601007d257e24684a492bb0eec2b5495b82c6090a4acc28312a9255e04982468ceb19d41b34955821e0bf24a9c48d0931254609580dc929f160c421494d811e097c122468f8552078c18940a3814605ea33bc68f0bd30d9c2f48676929700b40dc494983aa065244bc125112d251e0478246928307b427d8940928b167c15e858d11df23bc2d549418b3e0aac2d5893b91120bea49ac49b0aea16aa344c6f30d1124ae01f82c70c0a1aec32a49239256248c49a8740926f02341f149239256248c3a484bb127625043a38341126e1d3c1df83590e8a100c00e8714928711441ef494187de1d1249fc08b009124f615a82fa9137226c326493b8e9a12fc3a5493983fe012249bc4c70e9524d6265874a925724ac4918748925724ac2cb493389aa15aa498c21504020122497c3c3009124b604483e2925724943aa85850b0e1d1c39d8455124e1c54494c08f07c5249e2018744924b16042cb41d380ba074c0244671866e19c436f86648bc31784338836692470fec3a24921891a126a0abc23502b2055c2f3491f876a153248ec34709a60d0a2dec5990b5516ee2de856d0b75246e2d2826a923300a447f49178a5207fc2b44915825604b43d7491383ba074c0c049118b3e0aac2d6888905fd1a1e36c8686921f163415e8236921b15e42d648ff91fe0124485c0bd05ba09e247fc18f11fd24260ed8180919f09844674907879610941eb49058a2a1512481c67306cd240614d827891ff0b6c13b48fd905e0a3c3b248fb85c20b8c02448f988aa1722468c2cb11a123de22385b891eb03cc473c27904f603dc47348f385be0912478c3bf091523be2dc88ed91521b8a475c2d705b20122474c15f0091239e0eb80488c3f1b9c30f48e589da1592471c153040e060a470c2e7048917ce35385970be61b6a46fc34107c923762cc84ff0b55236e03b80a691b31b2437548d784ce054c150889091ab0b542e348d3836206cc1ca802e91a30b3402448cf8406054c0c148c982be2322466c1d1119703dc02448c985a20902433c3a3074a0d62311c5f70c451a8e43386a2918f07f402448c58d86230e37386a291830b3c13c489180ee088a1c1c35906ae0e0c19d46618cc222442cb46178dc2185a45fc20302a609840bd48bd897e165a45dc3bf06b122e62618596916f1f9c02446a58db21a9245ac2110ad1128e25185b68c671aec319460b8dbe182a459c2bd0b71145e28b8511116300fc1b386010dc219ca457c88906051a7634f869c915b1b94361489f91521b02378c89f0de11ab636c86ac9157021c12246498bee1922454c6f30de1229e36c86f6914b1b6436b48a3888616d2450c6f70c8f1b64323489f8de6196244ec3f70fa91b2e2bf85ad0d96226e37986e2913310c42d64897826e012244ac6cb0afd18261088123063517be01f85ef0c11224e093813b009122462fb86dc911f09ac2d5819d05f5222e0ca81b6822f045c445488d91120bf2445c2fd0b5a222632d86e58dce1b92443c3c5090d221613083149107107c03483e89103129c35086a98de61aa2321c6f30c8521fe043824690fb1b5c36c865c90f7033c0658025016a179e000803f0bc61b8430045e58002179c2f248798d921a9a43bc5f70cc11a16373868490eb14341b9843e90e7059c0c048718b3e16aa437c3670cf617b600085ef0bd921b62d5886b8b2e21a637288678dce1b52432c2070ac5218e01f81f50c7717fc36f863a90c3054c0dc485f853e09cc0db412182620484024485d89a2058c0c0485b82b2145c253485990b20fcc20287d490b320641fa87d690af0fcc204872890ab20241f9880a90a7214441984c31069214626384bf1079213e3c184c70f0d) (ReplayFast.packedGroup 6 0x29c60dc81b10a0e0652534c12f14d129be29088f094cf08445334a6d8a4212c2535c207129529a608f804894cf09840be439380f2088a018c0d701aa0e4c0184a658baa0efc2b4492f934a297c4974a27825626720e9c2d5062e0c5452481d293a310644e88a270b89298e52585aa94c311542e785c494bf14942e281010b8d297626a856894b7078c0c049c18b3613cc2d54239938208e252cc4bd149d295e3ac84ff0f31295635385bc914316dc450823a913f227c2db4a538dea230c24c4a1b89ea286a038c0710bc5294621288b0949f1b3c28a889e8847108c526c59d0b59292e2ba8498949303d41224a35825e047c4c68a3489df13bc52446af83d21abc4588a498b3616aa289c5190a2622c2523c2a904850fa604983e8948b13d4264896294871b942de495f897a162428a895e93c712f44f14a418b7a0ad44464a3f849a165a51ec35314770c9c24c4a39851e0bea51bc525097128d631d8314946701941f24a3187160cea517c6cf0aea1292516c163048d28ae05780650161168e2d085a28d9b145436785bb0b421b322d1c5a311611aee2d185b4876b0ed435d4a2989ee151a513c2d70a5d28960978a23841e0c72510c57f0dd107560f684fb05fe22242d5419383aa064a50fc0bf04f124e61098938943b11541ef4a1b8dc2126249fc3bf06b509762bc85b682cb09744c68243048a059449f4a198432178a457c8af0b61285e151873c942b16f4456c8ad0a8d284e2cc82b50b1a16e243cc8790dd616aa508c5ab115a1512507c20b05420c7230dc26b04da137405c861b0cf5280e1508a02941b024c46f4105816a041406545178a9a151c1da83af0a2d045e214811694170aa42e54a098fae0d0440c4a0780f21d32502c44311fd280e18b831d041223aa339c2ad0ce60bf2331c335067e198c34a4a018b3e0a2c44c467381be09b2247c1c30ce50aee247849880ff085c03f82ba93ff148c2e246b3857a16da282c50506ce1aca4fec115060527ee41a88270b9e20ea4fcc40b0fa527de28985b68cef19dc21a49f580f21d224f9c42f09f216a2029c0530a991fc63f887c30e1622c243ec87d05f5144628884a492ef095418e8977062d27c608a85ea93df004425442bb857608da4f6c7e706e90b161de848685870b1416186008cfb0a0c08982fc8a970e6c1d0854a8bc319ec2f085ed0cca086c33e833693d7042c15682fc93d3038c07285b8933f0e841cf85b49207169422489029327169415f85190b6d18ce2d2858d0556085c17e86590c86193445483cd046a246c136897f0b7216dc03f81cb028a105405c815d0c6618624bfc2af0db11bc637882fc92ef0b4c498491d8a2a16242da4903858216e247bc58b1041227e44f8546918b0abc4ac489d85521bce28785c68cff0adc15c85ea87730ee42f0867e8dcf1dec1ba46e1918a151a36fc5a50da11b662d286ce8da3162c47b46cf8b1214542db4637891a12a20c6c03f0c0a18dc30c818d017209c2366c445089222c2249c18909260522364c7a906e91b1e270803f0d7a0cfa35dc3af11611ae645485b68bcf061c2f3452b8b1a08d2257c52b095d1ac614f802903611abe0f484ef116102a6054817101551a7e2cc86d30dba1b5445488770dca23fc17e82fb0b5a0394207833500a217bc34d469990ae20641fb872a8d2f1a5c44e87208d2f0fd420587288d070b7c13e417980320f0c031417382e605e4121467d8922083233cc5b10b56109c219859b0ce9195e3f3819106e90d1e1d2891c868b0e941a34343874a0d0a190c3a5068900461ce8321002118d632b86348c37195c30d45fd8cae17f21b3c69906cd00fe34c803e80031a6400046298d3218a2336c6990d2d198e35d86b886471b4419146318da218c2306c6d10c19193e368866c8c731b8448145e38dc2178a2f8c6df0be1185636f86148c57198c31c457f8db215fa004c6d9001117d637385f48c0f1b9c32743818d3e0e022c7c69f0b1d180e36486c68bff1b2435744e38de6138a0a4c6f3029115fe367857e8beb1b342bf44e38d62138a191c68306450e0633e838086cf19e41b341498c56052201fc607007d17c62ff803e8bd7180c01f40098be200222c7c5f5001100062f5800082af163c0ab487b850e21ea06ec29f01b923a612f88e892cf25fc4c94941801a259a488c285122124862ea899e8ce70e84339490f851e250247ac04711e922f62c188bc90b7164442d460984ce1822466c4d512ed147e09c88cc889f12fc49043cd842e243a0adc00f02b50576007815c86470c8c1e643b987360ee219bc31f066d0cfe1d0851e866b0e7c2274015863e0cd2005c00b00290046008833e876f0e6c1db4083801a020a4f3c2df0b99074e1d481d2878f0e8c1e349ab83aa059a297c3a90a5d21564d5885488c30e9c2304463874e118a22fc3a708bd14c61d4853092f707644bd48a7874e0e8c45349e585aa174418d49e38a2a278624684a691e30d04257435786820d5a302c605007d23362ea88f083c305840f045e38bc60002453c4830fdd1b5e36b88a70b6d194e33186528c9b1bcc326405d80ba23324efc57d093527760498244912b11541df84808aaf155c2e5420d8de622520fdc20d03f6012235ac4e9032919ce1b3851f0ce61b8435a49db877e120a4ecc8a90da518fe31f86bb0c4d275e22183de93ab)) (q (ReplayFast.packedGroup 6 0x23aa030c56100c2158a4a7c7a90e4924e600c8129016124c622f85cc915b22b42d5492f8b1216343c2492195361592247c4db091d23ee20189f891d712e41a384b091d3253c42648e791aa20d426587dc91ab133426387d891a30d0450e48cb8a4a29820b8c341096a05c41c141d383a62352463c2a90b91011e0238aba8dc3011c37048a7808e262244bc047155d224e0238ade900f011c5414803808e2af23ffc04715850a9602382a48ff7011c49747f3808e29d23f7c04714d11fae0238a0282cb011c0b247e7808e24e23e8c04712ed0dd602383748c77011c31d47bb808e263202ec04700b91ea602389868f23011c47d477b808e23aa3afc04712411d0e02388c68e4b011c47441fb808e07ea381c0471195037602380dc8c5b011c49843a7808e225a1d2c04711250e8e02388e68733011c4684049808e0122090c04702410dc60f1818286df133c1df835086d310043ef417783da0a040a8c24d05560bea04bc6310cfd011e023880280a7096c12140478fce014c40387ff008e1ea457985d306e1014e3e887ff0a6616cc04b85d708ca014c4d98725008e1ea413087ff0746229c03d896b02ee02c2029c0470f521f4429985b3012e175c3ff813900a5025e3ff80470f521f9c3fd83fb06de1fba029c7e708061c92023c0470ffd0006000862d02a1011e02383690ef61fcc3e884f50f761c0c1cc84c70b0e09341d4886d0dba1b5436d85790aea166c2ce887711861b9430184990fd616c41be82b10566152c45880530605011e13f8285051e0a443c8875f0e86054c03c822304ae09941d28047074e02fc03583df012d2bfe2a082fa8fef193443b86e504da0bec33985ad0826152a3f5c7d109ea0da43bd87bb0e060e6412684c707521b4c36e86d50c8621dc46186e5046e0bec17e8a630b6203840f881e906fa22c21d4c4c7147d0da61b487f2803f007c0bd436986d21ffc128872515fe1faa1b4c36907521fda1b4c7d109ea0da425e87ff1613160c43643a9874a0ea40b184b8960f13e42d84b0589f210cc2d847eb8fd60fbc3f34b0389f616aa580c06904812bfe1d283a707c125ae03d896a95fb12440a447d18fa21fee39289b30ffd1f463fd87d10ffd219e04380ac8fa31f9c1ff88670fa12bee452859695af06540a981b28cfb0aac33e47fb8ffe2bec3fd49e782a625b21b8c40306e114ae10b852a9367100c3f343718e4a0dbe09c89b286d30dbc1b883a706d20ea42cf859915ae279c4034afb89aa1f441ff87e682cf12840b34867803a219a57cc1eb11612bde132853e8be712fc2f9844e95eb094417d4af395e61fba1d1c7e707fe0e8c3e84af387f61f9a55dc299144a234455d46e1848e0b6c024457d851e28e444488dc8ae71b84549423b80f6088a119c23b0ae608ca2b7c57d0ade08d24ebc6a91152257c48e833d13ad2bc627a89c694f329e44924aef906e211427a884a95db1664368449f89ea127a575c56d0b552ba6426882d0b9e2112295c2bd0a551b8628a86e095cf15a41c3856295cb08441894ae38d4a113a570c3fb0f112b7e18e8317042a23aa56ec0c104f12b6e22a892c92f301dc14e812d12f126be41d82b50f05229e4d788a693771154242452193760462275c1910a0e14842754aad8182107a357c267002e029a319c24b0c6511a62c4846883ab0a3c0ea45e1863e17822a5c1f10d5d0ed61cd83b48a2f152c28b4a7589a229d251ac4c1155927461b989d0854b0a9451a45138742144a226c39f08992b0e12d8ac28bbf0c7c2ef4271843609c24b8c28b12e128fe2c38a3e95b30b9c5244a6b8a1229aa249c21b092525962608964950f163454348f5808223d2537c4cf14dd2b5e3c8837495ab1ffc1ba42718b3e06241384ad3853e25e2288c3cb0bda19bc33d80110a212b460c78276959f064413d4acd81fa025a2a1c4ed0b610ed62a183b495971234260849a95930fe44094ac78dca16a2562c4f703ce151a561cabb144a2632560c59909ea16a255fc4fb10711ab635686f70db12af64c689d300910b6e0af82db04852aee18a831703fa29a2476c8ed0db12a2654486f49573130431b4ab78dca16c255ac29f017e036a123c24701fa090a559c4ed0ac52ac616f85c6955f0c7418a82d714d12ab621489650d4e16c2341c0690d052aae0af82e5048521e627a887915292aa627d85bc91470d0447888a307bd2a9e2c482b70a3a16da52cc59909ea2962552c4bd14291b7e15e86de942b13d450a4aa385522a860328244953f05ac1a28354953b0a3c46e4a9b871a0cea54cc7ab03da1d8252ac4f514aa2a5254bc2c906292a5627a8a93891a12f424d4a9184561b3a547c58913c52a162c48a84950726345414a8d854e088a541ca8300912a2e272853095131b9446e4a858a2a1b8c3548a84950f085c15e823c950b123425e84a687470da41d183a506760d42541c09104892a0630d85bc8a7f00740c144e38036060a1dac3b50a7e138a234c6eb0c061b8c45484bd0a2a241423485b494ff16642c485150b7a285437182f30d71016e0be805b02fd25be2cc896e896f134c1a084b694fb0a1c1364a7b80ce107a526c59b09e216aa4b4c96911b919962138a4c8bbf177c332801494f321a42de46a38d46126a53bc52d05ae171a07ac0b101ea02b253ac25f02c6060405880ad01ea24e2539c6310bd5) (q (ReplayFast.packedGroup 6 0x2362378cb4f049216645aa824d106e2d343b681530de21d445abc8990dc622a42dc844307da24b45a84b5587fe1e225a9c777049a1f7a5a5cb4b169d2d46410824d0efd2d3e425824d0f152d2e2cc8b4a969b2a7427f86e90d4a25925a5c6cf0dea1b9412487251132262c52c4b49844a28a638c824d0e65280e00b80b08c6f07b451442258c6e09241128b491406094e12987da969309245a0c3ff0c97280c41f42258c6e08943258b40968f00745874b4184922d025a2c4ed089d2d0612987e096030a340888b00967f0fbc411464b87fe192a580c1eb05fd192e42582258c6e069c124822506ce1664325889904a62aa63ec8741153a293c3ae464b89421b8c45488ff08860fbc129864a91770d1440f886789aa22ea325c32107c21f521b3c7df04a70074433422587fe166431b8225034e20dc129864b06ce226454e8aa58ea21db4550c2a7164d0d9e3fe87c909420d2419085990dc61ba445486a511fe16dc4b284430a3613f41f0836708962082392c4bd09ea1c9252cc74b0ece293e0a986f093170a3c554489985222262392c59914fe0bdc52746378e6a1ccc12486370cff1cbc0b1895713a918de3998249165e18dc398872d097e27541ff872109aa0efc4ab815502be1c944718717051e13fc33f47258036012422b8b328cff12342de86e30dd21aa435284a91316126231bc599034e1b3c37a86e50e5a296427a82f70b79165621285ac87ab145455241a7856a069c3c581a7055209244558734834f1c940d383d5056a0bc459787890f06237427f86e30dd222a435285950f0a16641ff83ef0eee1dfc26988a28b2b0bc415a848d097e259424c8a7f0eee0c9c3c3801d09aa24fa1eac1a705522d020d3c2f10b320abc38d8725034e0a7438a84310b5a1ba435286870dde188c37186a9056a1c6415482490e661654121872d02c613fc39784bf091a0f5424c45958e660ad438c87230dfe0bc417a82b9056e0abc1548249019e032c0128027004619fc30086670c9e185c17983d70b2a0fbc1ff83370022090c0aa81630c6e1cba179c4170175069e157871b056a1c6417882f305520924550814b0e661cb446e84ff0dde1ba431586a5034e113c0c2872f04ea058c5804aa184922a82392c2b5055e2cfc5a1872516220a6c3ab47258552092459780770e4a005c09b80b096871c6c14d8716967f0ad41548249167e2d045928756968309244554b3f84920aa415a87190e2e054c550caa104452cf62cc86070dca246c0ce85aa967726b44164b2f965e16cc177882d037626b259cc1150c0127d606189f4831b138420a818c966f1cd4128884a966b01e43a84b2f8b660bbc59748a1837e070c4504b3381260f8a472c5990cb2196c45486e50b6e16a428788e4965f06ec5974b3184ae2772597c3fd135a1cca591c1d911152c8612387e702f52c761a0877e95f301a413d4ab783b214c20e4c1c9094d2a364e08af8945f10c458b49398cce0052251c409135a1c9a0ddc1bb09462132378c07b1519128e0dd883107f6205a215c4ff148106ee21587af0e061e040dd882c865f0cbc03983d682af28640ab41bb905e202c15a824d07de26f442a801d04ca16ec0dd874908622c5c0818a2a837709342cc82b50e121fb403d8939016202b40dd810300fa1a7c17e8a3f0cb22c8c32188a91052128c11945bb84ca20bc14885bb00f61d222ddc27f165a23f2235c5150d5222a4517442b8e0610ac3be87ab10260ad440a824d163a1d14235823b84fe0a3c11d876088d709342cc82b5156e16b4233846d0de223fa215c42b0e062b8413f83eb07f60fe43c4884b04ca20843ef82b5085200744d88b210b761b8c377876d115221dc15388ff0ea211ac58e82ff03c6060c25d84d309aa20fc4228aef14fd24e603d893901ea012255bc6e30dde22a443b8ab711fd10ae381842b15c30fec3db442b95c22cbc21583eb07f62084425826516422c943b64b2f95c20fac1fd884b104210a45908b270ed92c8615a828f13621b8c4548b2111fd2c9e1328b26965b054c111423b84ca08ea595c3eb10412ca61328b24964f1d4411dc15304752c960a988908b77099410e898882ff12dc0bf883f09aa1b3c422439f87420e7c2dd4b23856a196445488ff088612e44de4b21888624b258fc11305220bf258ec113085a2c5a3acc76f050a1d6258dc5130b4616da58cc3c90105269605f8acf06e909760df81c304ba08d225cc8a90c860d041f3807d046608dc0aa85790b6e143c25c407580ea269258bc291111a26c2006c00d001e08ca58ac0bd01ad1a8e2ba86a2934b02244d24b138c1a020a588c2b5055e1dca381cb0f002e097c03b80870e0602aa587c25f10cd2c361f98b0b87d6204a433c07710cd2bce0b1825f12ad2b7e26a83c306b12b0e12c8abd80ee016255dc29b0edd016604780ad015601643814ab788d60bf2557c6d509ea2ada541c2fd05f601440f2852091d7005c09480a6823b047447540dd80f6037253ac0bf134e0122534c107022217aa50ec25f1407058c43f458b902e162c40448f791ee21324d2c0bf00d523861e189a48117022c47049f9826a048c0244019803202ba432c4d110c926ce3b685090a0e2b524c6c45b0b89262604480ac930f0aa417e4977815602c4046801700910ac615881e905f523ae09480488ac31f9c42e452d8a5a) (ReplayFast.packedGroup 6 0x1e2410b86330216045411286430c9a063429581451235089632c86e30449063610b85990c9a22a4136891b11fe16dc4c9818c8577095c1c9417180ca0ae416e876d01ba025c3a882a7165e2cd415d883715de287c0ad8171097612f441f8ad3024205840ef84b082e320dc2cc85350b5210041f883d30fbe208439e883f09a605c239ec6cf091a294a29ac5990dc622a436785b7107e143c20087df09a623c439242b981ba100c15c449184ae0bde1538a5a85730ad415782a90b3201943cf878904ae0ae44ad883f05760a3c007883685771d4414e876d166a2cb215cc10f00de0a4421888990dde21dc3118303019607b40a3c0b312021db206ec5990b660bbc2ec8065165e119406e814705720bdc16e82bb09220f3439e85ab0a6a2bfa39ec6e30dde22a443b85b70a7a0bea1e6c5990b2e0f3436b4491850a1d6439e837184ca293a15dc06505ba2cbc232814705720aec263830085bb0a3c16e430184ca296216ec1ed1276262a15dc0650b322cbc23281470572165c36988a90b6e0f3428c88ff08861b5437289f313161b3c4cf88c30dba21dc321826514b213d419289c70842109416e8a7f05760cac554801d090a290c08187390e9a0c040a984d306e10b761328b2f16920b6c5a082dd074e01244c28aa8879b165c36e88770fe621b217bcb2f08ca019406e81470572166437f871f0e460f3438d828505ee26c44f984910b550f3606e8147165e119403282b9079a131c39643cd828e1c5414e87230e3e2cbc2328065057216642cb86d30daa190c45488c30dca1b3c2db898b13e61cbc28785190e2e2bec38c80790e5a13d44e38421084a0aec195872109a612c40b08121162a29d215cc7110ffa1ccc15c879f050a0bdc1e6898b0ed90f36550875085731d4414e8b27106e1db40f6857c828f166403282910862226458b86e30dde1ba408881070c8622a443b88a5133e1b3c2db82fb0a3207b429e85970e221ccc3b685eb0c1a18c415c87890c961e7c1e6852b042e2c640ae81470d95192e0a982650536224215cc2650c95037615482af056a0adc15c862f14a20fbc06e84c3098e278c38c87730e7601d43bf4b4f803a290a06ec0650b2e1b54372898b14fe2d2403285970daa1b944d884250b7a13d406e4b4984fe2ce62b78afb8e2a1c5c54fc25714b7054c1c940dd8daa1b94277859913e6296c06e4a7f8e3209945a44a5b83e21fc206ec6d50dca1b7443b806501b9294631782b50552166403288990dd222942cb84c3098e1e0c4f1c3ef0e5a1d9e12f894d0486058c40e462f856a0aa439987890adf095c4554491884a14d417d82fd0a96150424889e88a6b196432e88a9114a16dc29a859681bb262c2cc886d127a26c417d84f50f061084157872d0e961d9c06e879889232bec37b42bb89320aec248856f03d318e4317815c828318bc5288236812b042c59c400f897a145427a85990b7a29541ea8a110dc607c40f4839b0d5222a44f185b7001e050415a809494a308cc10c815c81cb039429049f1821627c23f9c53905f51b861358355828a0572192c31f064a126217bc5990dc61bbc45488770b6e23fc17d82fd0a3203940f8852085eb02fc0ad80d6844b16644f982b5127a0ac417e85ad09de07c40858a5082b710e421d89a4812f043c5174095812e056a032c17f04a2092c3c4824900ca058c048c9570e4901960bf8251106e0bdc422824b0f12092411287df00ca02540a984e3012201ac07c8244812b05fc128883f165e0bdc42287df077e13542468099166e1664125878904921db427f8a9d0dc61bbc37488a90c461a9455382f50b72110c04a814b093a0cb41998354812b138c1f88821012a0f8a271c4d50fce112c0af817c889713543f384e300910bd6128876d051e092c3c4824905520abc17a82430f3e112c2f0c751053a287a225c06f0862032c1f880b3104209f44e9819312f61f9c273856486ab0c9c45487df107e16643f982a90b6e16e428d844316660c9c3ef85990ffa1c443e48821068a0f24225844d06aa1784025816b0dc21e7a3f9c24313ba2a7a032c17f04a20bdc42287df09aa092c3c4824904421fcc10388e302fa006c0af804900ca091408083e30e491fce0bf825101322cdc2cc824b0f1209243b68a9d0dc622a41f8882113ba0aa42dc844316650bde0bf8251044a1f7c2998099166e092c3c4883715de0bdc41f8a0d0e4b0fc441042f7897a1c941788a7e844b10040bf41cf803a1fca0bfc1a7044a05fc5148b4f039e09341248b2f0b320bdc5a984d3003a290c3a8889905221bbc43b8a2b02060e9c17f816114b50bde0e7824d04922cbc17b8751025a01ec055808907da2d425aac52700910bde2cc8b56839f0bdc0e78789165e2d545a9801d10ce0d045a5c3ef16a1290e096807b0161213e2cc8a9d14850bde5a787890a66213c3c18b5516a6134c27a82f70a1e0fbc4788b50969316644c58a4391321d5c527873a85ef16642db889f0dea0bdc521417f844a069c5a4817f0f0a093441f46f1868a219a0bfc17f169d073e422824d0f0d05fe3788b53003a2cbc5a582490b322d641268837108a123426a886711c624fc1a2876d064e2a7427f86e30dd222a435285b7093a143c0a5817f0306073c3f383a716b702340574b59803a1e243c3878309aa123425f88e3127e1d5c1938a9d09fe)))) (q (q (ReplayFast.packedGroup 6 0x165a0e7c9c90dcd045e08b82f682af00fc2c085b305de06ec597872681b300fc15a82a90b0203640e7872d101a1e0c0ab8224839f0bdc0fb81cf051e0a4411f82b504e1073e0fb800f01b20bdc15a82a9039e15bc3be4253897e26d440741cf8b320d2401f82b50b0208941298b11065e1d5c1e585970daa1b9444c81ce879712ec1328365803a238a197c5990b0213fc43684bf0f0a00741f78b1d10cd094e1548259019a26d412942f78e4e0ad438c82f1807e033412b867e84e3073c588423f85522d2206cc2b5007e03643bb83ff0ef9073e4bc873a81b30aa406c856f0e4d036606c83ef007d036615481cf129a033406c41cf807e069e1ff8720822f00fc15480cd129a0fbc06cc2a90ece1ca204ec581102a1f4c2cc809789fe132c436400f807e0ad41548581034e0bc4393880d0efa20544a689b51012203c007881102ae01c61fa87d2807f204c038803f00ff0ff4416407190260374422832f077e20dc425803f09be0f64270809d0f12092c04b875100e21db406c8153054e1e7c535807f107e0d04537894315a901fe10b828501ba21143b68207065e135401f824b012e16342cc87fd0f92045c32c865b11ca190c32686e5084a10bc03f8a80822f085c142803f049616643fe8711127a0bf44f581150856218c37e81bd0ca609aa038c58d007e092c06e85990ffa1c443e4828f039e23742be81e50216045404a86e30dde1ba42f788a910ee1a1c35f85b7022e0d9421283cb067e12343658219143201c430c409d89c20cbc1ec881301ba211441b803f141a20fc2c48065012e1d4412b823f0f3e027417b876c813b0a1403287fd0e221f2401f88dd0afa079437186ef0dd2193445488770d0e23fc17e8117012a1054138809d0bc618661998906847f095c14e890b047e088427144e185520ad4598878889bf1c9401f423f84ae0b6c14e890b0092233405f8a1f047e01aa247c5990c25113614e829b0e71045e2cc811705fa0bec085811503ca18142f7869506ce0cd4477440f8b7a26c41bf840f091d10ae3678aa710c50d9e28184f30cf50cbe40987df080200fa06cc76d05361e2415a803f0496212c2d982ef012e03643a8415b891a28ea06cc15b01b1073e147842a839713fc4b4415784be00744a6895b0de100fe01f8812801f1624007405987de0ffc129807700b2073c3ea40cd819a00fc2c080dd165e12841f783ff15861f5400e88ba819b1cd439680cd04fe0a441478afa819b166439186ff007e160403284bf0b2e2c2436a82bb09fe1b9415482af1686226459c403f8b6600fc2c4858d0e6623dc41f8af30f1102ee03b80aa807f00fc4254075842e190c32688a90a56246c2db81cb09c21b8419f86350d7d00fe3998265007e1e7c14283670f12085c2cc87fd0e221ccc597846500ca18bc03a80bb154a20dc27f857d153a29040f581e5167a1b8c290865b0c9a19ca05dc285042e166403280dd145e226408381110dc61bbc321864d115221dc295891b0b6e24f40df86c680eb0d9c3c48733165e18bc0ab8751154a2d3c197403f86ce1e2431782690ffa1f243888733165e11940328075094200143a8807b025a20dc17a876d051e13fc2be8a9d148207ac0f286e30a42190c454896a800b1664597846500ca03741488a2f0862226408381110dc61bbc37488a910ee188c34385b70b7224f40e18605007e180434a86190d7a0cfc1b284df066a0f243658a19017601cc1eb8005019901d639980dd108a2cbc41f81570ea201ec096883700ea0d1417a876d169a1f7c00e886682af16643fe87c90e221ccc0328a2f0862226408381110dc61ba432188a90d0e16dc2dc8aa70a36110c0ab892d10410cbe4f187de82af18041e48157065e11321b3c73306ce2b0c41049e3969a20da1b3c73304b20fb41b340d9817e287c13d81d70322048417580d905ea04040168a7b15a926d612b895a934b095c51640dd8a6603742c0858d0f1214cc06e85810b1216cc47b883f02c6095c4ab498b8a4225ae07089e90af208da370c2170b4a1b8429540e585fa0bec02880e48a230f24288457183ca25aa1abc4d306ad14462b8851092d70a3c546493b873e2c6a0abc00d02ad12e62c684b88ae712f42b94893853e29d217ac29f05e917ce2c185f2903f1744449415b853e056a3f9c01b15bd1dce14f89a48eb3101456446af826a1aba251c46509451cf615089e68d3f098c4b5464f82220c0a06ec0dd1096100c1124535943208da112c0dd108e1cd44258b2f04ca089429a87530c670ffc5a787e08a6b0a34141846b8a6a1e82112c73504ca07dc42588010e26019459782250f160fbc1ff88230fc20074521875308d62104269834106b226d41e0804912260584259446b8986165c36986dd08d621dc00882fd0562193c53445358ede054c1328abb1121089639a826510962af459f41f78e6a0aa415a856f0f15037606e884503ee089215dc5990da622a42db86dd10ee0194597846507de0bec0e1869e83ef2cbc06e859903ee22643a78265108a290c00e82b987fe1f720fbc1f701ba211437188a911fe110c1f7892d103d07de06e884503ee0896201873083ef037415a878704ae211455e83ef103d06360fb804882e3040c1d5848881bb05c420180dc82e3019406e82b9012e0b743e487110ffa1db43a88153054e05c43cf82850576) (q (ReplayFast.packedGroup 6 0x7ac0a4843100de09a401c87110f92002c0ab88990b62051c2bb81a306ce03b406785fd0c42100430886870142000c1eb400b838210c403786e30dde1ba42fb86230d0e032c06780e90336068401280270bde18042f8892b0cd2185c50c85f905e60f5c2008337001602841188afd1281073e41689cf104105fe2178503115d052620182a90bc1051e0ab81470a0616c20a3c7c90e2215c2027c7c10f9a1efc0bf87c6806b100c01a824b00720fc41fe884d0f122084416804d88aa2cca01ac2a90436100c026865b006a0704181404d80de051a01ac2690436100c218806f055200e438881470cb60c0c02780350dde188c06580cf01d20134495403580720aa410d806f08060ff41f881470cb60c0c027860f080222642bb859b086216c40ab806f04d20aa43b6890103ee02cc06586210d0e0f5c18f85e90cea19542fd82c7006a03b405080038006002a0a3c4310c3e051c065404f8436100c218806f05521db402786ef0c46032c0598900809f086c44c859b0aee15d421885b102ae0acc1f883fd080600e402781f102e213d43f8404f886216c4154871100de1f2443181cf009e013414d80cf03ee09dc0fa861d0c420614308868701420f5c118849706660522112c157149a22c421784fd0b61086e1548403043105260ab890d029221ba10cc44d143e1d420fbc17109fa07d640d883b13f623e441341cf8ee21d943b5876302ff173c47c4171885e2c1a0abc59d0b2904664cf85991001044610d81891235039612b84e280e323fc221841e8073100c01f400f956a00b43b9400d87de0ffc3ea4005800a00343a28727102a08ec002800d0e8a1c9c00783710ec1003e0028815001a203438287e50e4e003c0ab8465007e160446e86e30dde22a443b88ff0222039401c8a82801b0014393800f001a055a02cc03f0b02131c0f6887d0b2d0036061880d102a0a4402c82910ec2044404e8811007e160408b87d30996165c006877d158601c208bc26509aa0d92038c80900e200fa04ec03f0b02131c1e64059902a1664406803f0b02065c46e86e30dde22a443b88ff0b6e110c2878059022202742be82fd077e135400e81e3020624fc2b289db071a21d2088c03f049a1df4561880907ea2d1c3e94059902a00fc2c088dd0dc622a447f84430dd6180c27f85990b660bbc2ec8811098e07540f681710a9900160ab800500b21d2c396803f07fe1f6406cc265169d0166002800f007e16040bf872d107200fc517810307de0ffc40d87d904ca007404480ae801b1b4c36e8643115221dc12e4005822e003c02c81f7007e16040bf8157044a0014006803f0ea6099431940cd87fe1f82006c00d050a0a3c01f8581044a094c138801d09aa09945a788e30e71003601f8581044a05fc232800d01b21b7443b80cc81b3165c25f84cb01b1033601f858102fe0bf43a9871310021b4c32188a912d609945418a4f0edd003601f858102fe037423285990222165c49184bf099604b400686590cb622a403a86e511fe2a744d884430842276c138400d807e16040bf811107de165c25f859901ba0bec17e8051001a033437e86f50c921b944d885bd079e12542fa8219039e00e445081190106182c31241cf80a207d431e86410c6218a40ae811901c208ca066c0510b6e27a40e180cc801b00fc17d82fd00a2160446e81e50dc6190c454800d073e262a088c599007e160436986dd0c8622a443b800d073e23fc2db81cf05f5001601f82bb097612fc26582f1000a0a0c148846a800b0bd401f846505f60bf4088810701b200fc2c08599047e001437181c30d710bc617882f5807e196c372823f01b321043f083ef003a036441142f1851a119458082fb05fa078c0f28107000a21043f083bf003a09944338181127e12b44904005807e160411f83ef0dc6190c454800d073e23fc30280050d2a0d8c19a42bb807e03742c085970da61b7436a8643115221dc372823f05761dbc12e827f1651097601f839f001a160417d82fd0222041c12e8862857700fc2c085970daa1b9411f87cb0da622a41cf8643001a230c36e8877051a2c0417d82fd03ca041c15d85750b460cb42808498857722a42c085b9088624b459f4117801e01640fb803f0b0205fc06e81570f0e0aec2cb84bf022d0aee3c586d50dca0994427411789960fbc3c281170eed09c63a0878f0eba04b403d82f484a70ffc01f423f8b3222620fbc1570e321cd401f858102fe1bfc38f8723000a1c542cc80dd0e6207dc36986d5057622a43728285051e08fc47f85b70e361c5c221850f040e0ffc39083bf09aa159427685070b520dd42108aac83ef0374398803f0b0205fc2cb84bb097e132c4ea872f0e4229bc1a083bf0fe6250c1b7837508760e3411f81f70cb222a450284b8847f09fc147871702a629aa0fbc2fd05f6040c0f184830aca115c5aa40058b3200fc06e85810522226415d86e30b2e12fc03a8004839f070c07240cd83ea18fc08c405985e200fc2c0822504b2033402c41178efe007406cc34110cd003e15a81170efa2054406815701b21084007803f0552160412985970daa1b9454e89b104fe0a4459c411785ee055c06c800f007e0ad42c085b3044a045c4d7878b1622108415a82a9007e0ffc3bb81f704fe0a3c148841b0eae1cec21d81ce83ef16642c085ad065e1ba43ab88a50796) (ReplayFast.packedGroup 6 0x1e143a6813d0baa174c41f884110a2210c12784ff0a430a4c53c4503901e13c409c842b885620a2100c2010629140605a826c89e7161c127886c89e3203c189883f09df229c1ff83ef08061f6c40e872f09d300745ad44e189ea0e9c3c2858710da093c1ff872f01b21f6a26fc31d062e0b4c45343a7874e2074264c83f07de203a25cc255010e01dc00e88c913f2029a256ca01101d125e201880e874f203c41f83a708061cba24ac4ff10d90e9e1d38255157911ae14784ff14c50e9e3d9880f00061cbc12c846b085e20a4555894f074e005c241c077132d11be04388f288d71ecc2358843000a1eca235c003101d10be407842b87f620fa212c25f010e23ac4a7441b80060fbc1ff8005103a1f6c0e08842837f1fd43e2870d050a167c0f481bf083e0fec00186ef10521cbc44c841b0e9907a62cf8285083e1b720dfc59f050a0aac10b824d083e1bbc2d685ab06fe051432286430c0e1964136826b05fa104c26e846d018e19da0a2c59f050a09342c38597083e1bbc2d585ad06fe0aac10b823501c21964326826d04d6104c0e2814509ba07a2070c2ab042e09342c38235046e167c14285ab0b5a0dfc0a882fd037e1504028809b01c211b443185210cca15c220fc2ab042e09342c388770c92194c0a882fd046a09ac33981bf00a229cc1aa441b901e03641ff87da882b09b444d85aa8433165c36d86030daa1b9427d84ef10da16c42a6859d08de0862207c4f5099212621e7c8690b610e3e1c7833a879b02241f243cb85aa25321b1c42d06c50ece18e8315026a0e621d6c5a504da246c05a85e685ef2a2457642b185622c141cf82b305ed0e7e2778665160a22c42a5864e86f71694359436f8b3e08320d5c279035609f21b3c29d0e7d0d9651085ae86c713ec14985b0868f166c27885a8866f199c340432f84ee05fc2e3431f8b3200fc2c086d30dba1b5445488770dca23fc2db82fb0b7a14e420742c185962b42075c2c104da03ac2dc42f78cca0bec17e81070a950afe2638596838f0afc13581c70b6d0bd61b583730a190bce27b857285e31aa44548a8f0d9e055452341ad84fa06b413c42c789a225ca162c4ff12690aee0b0852c84e301a4053425d8f0209343d742538d4621b20f8c5ad0b62167c52b419d850a167c2cb86d30dba1fdc36a40d78b3e1b4c36e86d50c9a21dc372826b0ce60bec06b85aa828f167c2cb886d0da61b74326887704d619cc17d80d7837a067443140a1826e27e40dd4095875a0ecc49d407f81ae02541d1404d82ae000c40a807f028e000c050877d009a055a065c583117102860ab80030ec20bbc204880b0b9e204454c83f71012000c27d828f08aa02842e682a9147223ec32e88a5147e12ec26188f1101d028600187bd0e0a1f9428780cb0dba1b5436d88770dca180c15883030b5616c42a4810b06f60282065c0030752203203fc07f02ae000c06581478812202a065c003009b0134125407f82ae000c40a8761051e0bbc3be84091016032c54c890f0f26051c081810f0e8a0a74125800308aa23e403f82e3116e261447d414780061df4181865d07ee23ec452880911a228fc261880e8197000c405877d102a1d84147881101961e4c2cf8217055604844b0880908aa232c4ff825312b20bf43a28103028e07044f68321087207c2129c65b0dca16b421081cf11f5032e0018811101620543b0828f0196092e1fb88088197000c22a88f914c20aa417082e3116e084c1e280cb0e8a043c17e865b0dca23ec24081f50842150a11fc4f5101908ee02d818d02f908ce155897111122c7a118c163146d08661bd867682af000c40941218b3e0a3c32286430c0e1b9432c888e81fb07b431b8abf0a8d00e612b8b2c8007100c01c80031099036e29284d10961000e2018002812b036c02b80d680ff0b8413b81d90b99000e001884b05221d44142879f051e1db403c827f02a60864170879100520814358827301aa048403f4003880600e4426800300fe002c12883f1009a2082001c4030e4a01fc026807f02921154001899b08060da2001c40301fa115400187110ffa1f2441b8aef0f1220fc42284bd0b2212341f1807d04620bf417d82b1021602540ab86e30dd2190c352853506661262118c6590cb6190c37282370af2184a07ec07f14c214a42e788f908aa100c20083e30fbe03f41df84d50fce01242b5801b153624fa10dc3fd105107de1a383528287050c13541f5878624ca0f8c45b1105073e2e788948383173c1df8455091105c644685aa80ff100c03f414788760b12065c121110e10e4065814682af05c40ab854a8347130c25341a18f2e0aac3c0419b832e25ea0bfc4e903b214ba001c0030293100c42541478a460dd2050c59d0b36028201ac7e9006903b6016886081d307ec2b340cb824210ec44340038806000a050c8b10a9627f2001c0030f3e0aac154878916621c92001c00308061ff2001c00305220284201875081430aa4001827f143d000e2018002809f0aa450f40358f7e1c1c45840038552000c08785e080070ff401c803500060944005824907e2065c154884d11e6090c0e7802700d209f2013c4e90325002e128824b0f11000e1f883fd029210c40378035055200e4001830302fe22bc32d84fb09fe13cc30f86850dca033c0ab8899004a15dc02783d7080219c2001c403006a))) (q (ReplayFast.packedGroup 6 0x13e417859f0f2e15d42bc82651186013c14e85e78bce1d22027c82d0446013c0a589c31055013e4168587105e088c0a5844f01b6202c0aa8431046a013c3a4461d903e0c5409a877a83430a541d941218c8a1b9410d882f101604840a585b10c8a1b94461882f0b560f4c2ba849c824319143728265043615b43c0882f105a1d94111861908621d2434f829d0f5e09743cb81a1042e048230cc5b1105d179e218880a843706ec3b2882f04fe0a2414988fd0f2e1d242f387ae837720b42b687810b0e06ec30c8749101601ec10d83ff0fad18663b2882f052620b42b687810b0e06ec13188310b32202c41384ff11ba1b8c37488a90d4a17e442a89bd0a82113c4eb814b1056084426a81828a83134c2a0456d905a152c2b688310b0206ea2b6c25910fe15b4416882f0a961ebc3b2828f02aa058c4a7882709fe16ac37186e90d521a9425f848d105a160c00b82590952126419e8327069a1f5c1a9885500be260a2b6c54b04b220bc2b6859f037611bc3cb4193802e060a013c193004e0dcc498454b810e01dc12c86af0f760912118c25f0462152c00e83428ae3058c12d88cd0f7615c230bc38b070a0d6a308c26712e9183e25685c68c170d041e645fd850605422fdc4ad0b8917e600e85f7937a202a1eec3dd015d17d608883ac8a070ab408382fc85d3202c001872b105622e41ff850283a30afc41540618b8e17142b1806102021e440e887a905d117c61cc8278834b15c400b87ba833f06940cf85468bdb276445c450390160fbc42a85030799048e10483b3024618ea2f4c399009223d418945e7859e287a1d6c2870759178611f88108b4714a416b85ca8b370a543cf44a18b0200fa14cc4a10531037625080dc858f128455b417f894205fa04bc2c7012d0aee15d8096865f128419740db81b6025a118c231012d165650e80968aef269404b4573936a025a2b8c95b012d158647080968aaf219404b454b8ac2025a2a4c4a111d1150e4db809686af0d5c04b43e787ce025a275c4eb012d15064518096896f12dc04b453994ee025a29ac7fb012d14c647880968a5b29bc04b452794da025a292ca5f012d05960b280968a3f283404b45039412025a278c9bf012d12be257809683c3078404b44418882025a277c8df012d05860b08096895712ac04b43418682025a270c527012d058e0b1809689a3134404b44d389a6025a267c4cf012d135e25089aa896712cc04b44b18962025a25ac4b5012d13262508852895b149404b434589420d1224bc4a10a6110be25084d686431284190442b90ba025a20dc29511810ec60018004874f130c58443a58d4e184a1c0c20f07310ac627a886c81b3167c06c429983be14c210dc12b04ce273210ac01d04ce060a104c31d062e08241cc42018532073c09787ef073208020e7c317063a08541cc41bf84ce0eca06ec3c3008613542b48a8b03e9025e217882901ba20f404b87b3101e000c00288430b9e06fc397883f07de106c40e81370f2223e206ec80f012e1ecc06e884300061cbc2178829107e0fbc56d881c83831b5437286dd10ee0a4415841bf907e025c3d983a70f0a1e6c0df8840812f098404b41a98b4a22ca06cc2891605025e264883f103a06a442180d9012e0a8c1d288290ba6115424b872f027226ec24489d1070a10fa0d4c0d905421da44208097107a0a543cd83a70f0a0a8c3a6827f125e10bc3fa87c50e1a0af427d859f042e16f44a284150dc61bbc37680b5016e1934454862b066a246c08881c70d221a5434d818b0bda18e43028025086607bc1d88381000e06a204bc0d9052a1e6c42083a70f0a085c150876905461d3413f8533012e1cbc2178829027220fc2c381cf103a070442182bd04361b8c256421b8b3e1934454891b01d6071c53e88ff0b6e062c05b8662838311540e041cf907e10bc41480970e5e036415082a3039e210c10d83f50fb5086e2ea81390a3e070422c862d06361dec2e18179138a00ca0e7c83f085e20a406c82a10ed2210414a879b04fe0e9c3c28833057a161c2cf88dd0dc622a410885b707ea143c3ed84d514c9025e41f84091052025c41941c18baa12241e2877b0aae0c6a04bc3a70f0a20fc12785870a66036414a879b1082167c150876904fe086c03a88430382025a03ac5870b3e0af403a86e311b907060e0875f039d025e04b87da843720fc1fb881c81b3036441f413d85b2229a086c10d019d036640784030e5e203c41f80d9027a0fec414413d907e04e4277831c81b30e9c41f88410e5e20cc09e82a9061a10bc41485d508561e6c1cc82cb04361d3400b80d909ae21ca10dc5d3108616641d387850b0e203c10d86e3115216e422183ef125a2072215c841085e20a42e988430b321cbc41985d5107a13d441f8851074e1e142c3880f027a0aa410b842b0e9a086c14586e3082a2514321864d11520fbc05a80b70886246c4c9881d066a0f8c349807d0c620d54543442b89c20dc41448768874b0fec407421b8baa174c420883d108610c4560413d906613c409e880f114e049c414850307fa1cba09ec5030e5e203c278813d074a086a09ec3150a061cbc40784f1074e1e1402180450856088c296874d027a17542e9883f108220f44288843049e14be2188af08a5b030c503442b8a06203c27881530ed214b4099842a8a5b0114021872f074e) (q (ReplayFast.packedGroup 6 0x49c2eb4219802a199c1ce40e38af6078c0fd82fb08b2282a070c28f0606038c27d86d50db61b943018aeb0a8e08640e6839e806b00d407045d3806a174a20fc035083d070601a81c0828b00d40a241e9806a07a210cc03504310eb601a83ac877300d41dc4147806a051a06bc03501ad0e7e01a839e833b00d40ce461b806a21ba112c0350449184601a89f08c1300d44314511806a14420f9c03503e5181601a86cc8c0300d430d42c3806a0b0a2ffc0351161141601a85048bf300d433b45ef806a18e22f5c0350bdd177601a860487c300d4300439d806a19d21b0c0350bd50d7e01a867886bb00d443d42a587820d4a08cc2a5011b0c5c18e82d30c7500f60fd81b880771c5c001875a806f11541ef40358fca1ff41fd87fd0fca00d41f787e8806b1ff41f08583006a115440281190df217fc1f08361006e00f41ae835f00761ff42c185dc806b1f943fe803507fe1f3a01ac7fd06c20d7c1ae803d007600dc5998779006a1e9c12687f10ffa0f842c1839d097e1aa43698596806b0f843fe8583006a0d841af835d007a00ec01b85db011a1dec40281190df217fc2eec39d0fe1023601a87fd0fca098404684030e45023600e8139015e0c6c04688a68bb70f0409d802683a7095415081d2899b1154240435186820d421cdc3bf06a100d61b08037007a00ec1ae835f0fca1ff41f780350736100c39183a187f61154496439b87361e9c266880487370d8401b803d06ba0d7c01d87fd0fca0fec2b087f907fe1f3c1d0853f100a046437c860307361fc21f0c7e50ffa0ffc3e784030e460d8401b803d00760d741af83ef0c1600d21d0c7fd0b060d8401b803d00760d741af8585006a0d042c387790b0220143f285dd0a7e0f842ed439d897e0e721cdc80107420e6c27a84c70a8917d62b4816f09650e76246839c8bbb0d841af835d007a00ec01b85810b0a1774402405f890a017c24045e7877e15aa2eec4550069176e3d380030e45175e024862d09c215a22eac1390915051e14281468ba70a1c2fa44158b3e105224ac5990929071e2d281c681d7169407540a384ce028a027c267009d140e14185028857135421545cf81ee2922090c26702410dee2c6837a835316340d444df84b6137a2d1c5d10b45028602180a080cb128403245498b121522232c4650bad16ee23285da827f119409f448988ca1772230c46508c1117e232845e887b119421e40278912009a243c487004d1216242802689031204013448b8916009a09bc137004d04ee09d8026824b04940134127824e009a228c451004d10e621c802688ff11fc01341398272009a23ec47d004d0f161e2802688f311e401343c18782009a1dfc3bf004d11de23b802688e711cc013445788ae009a23dc47b004d116622c802688a7114c013445588aa009a23ac475004d0ef61de8026887710ec013457b8b9e009a096c12d004d04c609880268ac31754013453f8ba6009a099c133004d13361d887e4894b0d0425a442b842218421cec39d074212921ebca991021048e14b812286df0a140a84337852e082408f87ef0c760b2c18a425d8cd627ba0d2c5d10c390636102818c814727e40af80a31191013e0d2842a804f20b401389ad1015009e027882d004e0cdc46b825c866f20b42fc8b0e85d30cac1eb857b081d013e41683370e9220bc2dd87970516167c3f687c105d220ac2668349104e13d426383a7009e0dbc34c85870a3e1e02266c2e910561f5c266836f08161caa1b7c82f066e1d242dd87970a7e165c36a86e506dd0ba6013815305d107d60fa8b450ac10ba617487af04c2182402185e705d21ebc2e885bb004e080c15087eb0c33015c53846098bce0ba43d785d1004e1dec2fbc203054222122f3c80b105a179c01389ad022e26f22f3c82f105620c42dd87970b3e0cdc3a4802705d21ebc10182a104c220b42eb83150552202c50086e3135a17e44de88a9119e1b3c26945bb85d21ebc01382970406054c130882d10160b042f480410b760c7418982cf0bae112c4de45bb85d21ebc01382970582202c41689f9135915e61a08a32866f009c17487af13ea1cf2197c2df065d0ba6417857910560cdc395802706e216ec416880b0e9214fc2188827155e0ba22bcc3370e56009c08b85f7105911be12f846e8adb005c4a7453f8b0616142c388190f02023c2bb43b789aa14fa1b7ca01101503860708596866f000c405421b8b32160c25f849483a3055453341bb8ba214d2013c027101502b61bc8015066e0eda013c0271675013e263859710da1b542ba88c30dca126424d85b1160a19e400384311271009e03b8765105e209c27f8265043620b4417802705de013c30c85f9016224542f3404f905a06ec1328027009e15b43c086e90d4a1b8c132882d0b0e20bc2fc80ad016203d44fc88a703a2123422784990296088c14a880b0f2e0f4411cc21706dd07460b0882d0bf209940c084d301122162090c1351405013e25d84bf0996131c3eb882b003a174410881810ac205843bd86090091009e0908265043606ec416856d0f02161c41787ed0f821c243d7825d009e1bbc3748877114a28fc0e884bb097e132c0a287d70f2e007405680b101ea040c3f382fd03020aa43058069004e09f2027c82d105e09942c386190b5615e402786d5147e074425d85f9015a03d403e87e70471) (ReplayFast.packedGroup 6 0xf206ac2c901a905c615485f681ab0a6c12a8209062a173c31d403d807a205c4068815098e271c21680c90f5617dc06487ab059a18ec130829e8193205401e8817000a06ac06a80c9007d035606a803d102e06ac275803f000a203414d84cb02a6081c3e981710e8a003c535853913d905c601f82510b320a4408784090bce13b40b88a41055215cc3be41ab901a00fc40884c70355035601e8817007e035440884c3102a06ae01f80050bc209444e38a7908420a44071c00f0e89035640a803d102e00fc4068005097e032612889250dba1b5443b86230dca00fc128829b02a6081c06a87450522043c071811d03720aa415a8021035a1df4059803900da032206ac03f001e108406a89b0823b0a444aa40e389da205414885bc807b038c2e4829b023a205440980e30bf6160c15482e30f220b3c16f81fb0f561df4126803d0e8a0a440a981ab05fa1974452859704e712fc40641ab821e1c9c1328017044605ec03384d704f500f63c88029001e0b8c14d815306e200f429c8726823b204c07188110b920aa417182e1059e0b7c3d5877d049a20341d486dd10ee04743a2812900f20bf40818892823b204407185c905be1df416787ab10262034263824d102a1c143de82cf05be1eac3be81c1147d038e14d81ab07460bac08e845312021e4421a874509b62ac43be827b031e09cc40a83b901c61eaa175c1ab04e620541dc87ab0536205c01f815304f62404002818f02020bac12b809d089623ea1dcc29b055209e21d1c81504e61eac08e8477001e1d1414881030356110c14d827b12020e8c409818f055204dc393825105fa196445483470772205c26d82df01c61df21dcc4a111fd0d1e221845308a2205c2c588fe823b205413987ab03560a6c1dc834709b609ec48083a31562063c154877d10261024393811d0e8a038c22d8407961a20221a3c1ab04e60d1c3d5844305360ee426d890105521e442038249086a1d1458f8291022610b432d865f0dca1a742d8847109da0eac07485e0886b01e44d3440790260a6c2048b250e4d0ee63d58817007e102400243478536040413c4273902a09cc2fb4319824e04ec02442738356106c40b82c90efa16341cc804b020218ec154844305361ef42cc82610412068414f833702062034393846111fe1d1420686f50df610b4372869d0b520d1c238840709ea13f41dc41ab80ce06ac139873d0f5506ae26d815303561e4421a4273883a205440680fb08860a6c40b83190b3200fc2508005055209cc2dc82510dee054c0c688a503660afc2838810863303ec20e846108c62054033829b0a7a012418c87ab102e001414d88130b0209440c680390efa01a415a88fb09de17b406e8810863318ec09d83188a7b0a6c56844db8b8617040a98435853609e420e80fb04ee06444f6818f009200ac01e88111026205421a87ab101a1c143de8067017e088c3a2824908ce00e43be403d8a0e00f2233c1c1075110d616785f68357171c558877d083a205402182a9059e1eac05f874501c7203440980e3098e12fc26581ab102214d43e940e39026161c12687050f7a0a442cb86dd038221dc4088b1f01c6141c317426f87ee23ec2048809077e114424041c384a2037e1b88726817316642c087ab0f7a12dc2de85ad06fe02e432c88a911fe16dc26d84670bf102e61bf85990b021c143de82fd05f6014405c85b713d2136c0e185fe81730dfc37e865308da10d42fc868b09ba185413780df017112de2cc85810f561c1437186ef0dd222a443b88a50b6e0bf417d859713d201440e1853d0c11035613f80bf01aa287a094c0bf096e035631e827f00f218dc04c8005102e1e44014812901a918de31b88148c7b1e4c14288148c6f0a143c980bf050a1e4c13f828f0ec209ec0c786371332012231bc28f0ec209fc01480d5094604c229cc409087112de3b0828f1029094e2c3824d04a628fa17bc58705ee09241278727114e00741d9c07701e90bde15f82111021078613383b3144e0c5418e87930e8a0aa44fc897103be0b440ed82d70dc61df440b88a905ee0dec40484050fa612dc2158515102103ce1e183bb032e205426a82150ac6052c28684e701e6078424684bf039618dc40b41e18a5a078429c880905520bdc40b40f389da012407987930b3e16ac37186e911521a94227852d0a4a15c440488170dbe1df2079c4e700920e6414a827501e60c6231cc4ff0be518de3bd85c68c6b0efc1ac4633878a009a317c3c50acd168e09d85098ac2009a243c1330872121a1b7c20b0ac21dec1b782a10631141e284850713d90dbe1058561024e012429485a308a611e44d085670a1227b20bcc3c5004e122c22a8453101210fc1fb83f500561c9c0bc87d2828f085c2c3859705561b7443b836f05fa01440a3462b8af61eac105862b05420c52315c57b0ef604ec507462990d625c2312c24d049e1eac39382a1034918860eb80488c3f15ec2a985c48bcf13542f3461d84be15b40c145d7826e009a16ec7e70ad106ae0c682e30b9a03ec0d5429f852e082418a813b0731003e14f800e80ff09fc3d58291050a1d143c9800f80f201fc007409d9022175c16e8761101a027413f8291153e1d122f6c5990bda1b3a2ebc03f073f094400240c1898e203203fc0c100fd0e761df84cf06820e741a8848b131e0cea1cec5610276))))) (q (q (q (ReplayFast.packedGroup 6 0xac2768249005901fe015823f007a1e4c40985870f7a1c1401580c70f5601fc2cf84ed1022082c268856309e2143c40b86d7124901fe409802b09da12ec0608811023e01fa063c2170b3e093414282ab03d2051420f86450c861bbc30386590b5a09ac13682fd06fe104c26e846d018e17e2015c02b102500b60a985f70406015c18e402b807a1e4c40a859f00561eac14285ab0dc61ba445488a5005a20440608a3f0efa037c1d381d281bf20440608a3f0efa00f43c982510e4e074c4bf881701a7253c05cc017161d00b601587ab005a070c128824d0e4e1df404dc1170fa601c6038808d800a205a038c207129e101409b8178805b054c01e8793102a167c01587ab050a16ac37788770dc6190c03881970172205c016808d0b062c243be84c5042e0aac3e9823705fa045c04d872681731eac14282af096d0236103802d161212ec262861d0fa6128c2f3402d895a155a015c02b00e200b403f881080af06e40d9805701ed01fe10582a102a6098439e81b9141e015c069802e805b0a8440a803d0f26167c038802d0daa1b942d5828b0e8a054c13085f7040628940d980f7063900b61018815018207e4150803d0f260c5418e802d05161d14099812b094500b6154807101822054150803d0f26167c2d586e30dd21934352802d00ae1dec046880c805b06e40db814b030a20344ef826a8057205401e87930b3e01c41b680b9018200ac1d58389005a1d1414585ab12c61ba40f188a500fe1eac15081f9111606dc0eb831480ff1e4c2cf85ab0dd2229437188a903c6030451f877d02a6095c0e981b5074e25fc4a48251102e05ec2b68726805b02e4060881506ee00f43c9859f005a1eac14281c304760e9c0e9877c805b0a9c015838507120eac03880b9018201fc3be8587005a1c9c12785970db6180c2a681e301d900b603d8950805701c405c80c106ee205401e879300561d140ca877d0b0e08ec3d5802d049e037a016c02d054e03043c9859f0b2e1b5446186e50b5210841cb8327048e080c4a542478296127c406423b8b0e085c38287bd03860aac0ce419580561d1405c80c1102a00f43c9859f00fe1eac14281c314f221b440b858510122b0c251843b099900ae038836d007a00ac0ca87aa83f3092412a859703b3161c3be40f781ee18820cac2a102a617dc10181b303ae0652015c03d0f2620542cf80b9051616ac37488a50dc622a40608a3f0efa074c1d3897f04a2205c3938ac3129e2024015820513020fcc09b41d382a6095c0b182470476134c3e983f511f620244a38726817301c440881d903f202e425d811e817300f43c988150b3e09fc15087ab102201c405c81d30efa15ac2688b0904a2135439380050fa6205c1fa8759129e202422a85d683f30eec09183bc83b3204403881d303b2159c1c4886083b30db401e8793102a01c40fc802d0e8a0a2c56b852903b2138440b81b30b7a052c3748ae3101907e659181b683a7081c408411f901a132c3e9820712b901c603888148173161c13f82a110da09343d54071902602e43d582a1053e01c439382630fd627e416b81f9062901c614f880d00e2204426380b90f5600f43c9859f023e1d1414584f303a61df208fc29f01721eac15082d10fd6225c08f863a85a302e413087aa853f2034038881101721eac01e8793011a0a2c3a2813582a609841508392811b205c26382a1007a1e4c2cf848f14f21b8c124864d04f61c9c046877d042e0af4135818502a617dc1018a271372234a046c2a1011a04e409a846902c909ee1248817049e0fdc47d877d101209be178851e817301c4408880d007a1e4c2cf82850172205c01f84a1000a131c128886c817300f43c982850b3e01c42d586e9114a203405c8391070e204c40883a90efa08244048ac309461332104c3f707e61c9c2458137129d02e601e8793050a167c03888110b561ba445280b9101a27b42728813098e0ea43be85c50b8e04043d482091012117c2c283f707ea21b439387d3038604dc1e0843f0915082622a81ab9586128a05cc36b06e6142a038c81300e21df4283840d0172205c0e987ab035612443a241ab807a1e4c1458507081a01c43be80b9102e167c2d586ef10ee00f43c9828b0a0e167c0a9820703560944393861d022e153c3e9898d035b0fd440441ab83561c9c30e84bb161213420d5c409023a114c46340b9807a1e4c05c828b0b7a1bbc43b81190f56001412882af02390466103815305421f442fb87bb05a2186205cc03d0f26065c3a2807f0f560a140028251055e02e203fc2a704aa0462038c813101a01c440b807f0946045c091c4050fa501fe2838533007a1e4c38284530bf612fc30f807f0e4e093c06a87ab0b460dba06ac285028d01fe10385330e0a0dc413287450c4a0a2c0a3862a80e3141c038807f0e4e001413287ab0272283a03fc50700e2161c406824f00fe165c1fb88fb04de12fc40480c98682264203fc03d0f260af40a985070b3e1b4c36a864311521b9429583470b5216f40aa842100fe0a2c53387450ab6121a038c03d0f2601c43a28371094501c615e8587042e030c1458971087a105437180b3115201c201ec0c90f560354393803d0416204c1308409053d00f606487ab04c2204406487ab01aa1c9c40a83370bc200f43a240d584c6048a01ec0c90f5603543be8813049e) (ReplayFast.packedGroup 6 0x229424d8a3f0b2e052c3be824909c5011e00c802d0fa60efc09c848b004e106401ec4d50422259a016c02d10120d24190881308160f34393402d87ea204a00cc813101a00ac3b0881109ee131c00c8793005a1df4050803d102e011c3d583d7056a09342be8814808f00ac3b08261008e1d1405182cd114e06fc393824f0a422052051c261062a0c5c47a88a6807b20443be80a1098e00ac3b084f7007a1eac20d82cf04c2172418a80fb114d00f6408877d00561d840f6803c81431c143de829d052a20543a287ab013b0934233403d947e1b7436d88770c06151c379877d049a0aa417d828d02521d12016c0190f2600b401e82c904aa2a5c18b85cf114d00f640887ab005600b400c8793101a131c3b0803d102e00141288925011b1b543728a9d102900f616f832f0ae500b600c8793101a00ac13f8295102a1eac1eb802d05520b7c04e8816805b095c408857307aa205c55888f302fe1a0a00cc811101a00ac3b08019005a1df42c3803d057e09242518405161a1f4c4048059803a01dc4c4402d80320fcc0d588088033006413f8811101a131c015876109ee00b402c8261102a167c06c86e30dd222a4352808d01421df42b9848d152a12640a5814f029a02e40f1831b0146049c09d872700922aac13d40b9898e1c144b18379069e177a050c59f098e13cc39381390636078c45389630756009c22184590352205a046c4c709ee21b405081d880b300b400c827f10222034263802b0ec21eac1eb8059011a205c076872704ca0464155877d0ae6253c2c1811b11710166124824d04a21df44558726805b006413f8811101a131c0158761055200b43d583d700b2205c0768727023209343be80b90f51046e24685830096131c27b86d30daa1b6c35488c30c06113c24c854d0296053c056834b06922ae4217815500b5046613282fb0cba229451f85970efa160c2c280f782c6251c40440ed8056026e128804c80b300141288058805b0aa413f82691022131c015876109ee0a8c1828309060e1d1440a859f01b21b8c454802d102e160453c86d90b7209ec2218727004e12141c2809b078e007426980b1043a060a04dc307060a26e400b812102c608740bd402d81b21bbc31186e30c9a167c17782a9098e13dc38287bd05aa1dec3be804b042e13cc20a826b0e4e02d405b81890316061c09085dd07c217bc03686270866046c1ae4019901a0064016807104c2026c06fc2d90ef6229c09d831c813701c4130802b0ec2026c40a40a78f7604ec26f409b9022205c2c085a5055209a426384f70512036453c86e30dd222a445285b904f6110c393813909be0c7424280270efa26e41c282f7078d01c61308315062e049c453402d80322034408802b0ec21eac1eb802d00e2026c39340a1898e22942cb85830ae5026e015876104a202340268816811b0a04157805880e3203404c8071011900b60158761018600b404d8726805b0a04128810f060600b432d409b80561d84140880d098e13dc04c8005102a205c2cf80d9115a258c377850f075621dc2e285c702ee114c22a877d10121ea41fa8209002e1f4c21f809b03ee185a00cc811101a131c015876109ee128c04c80190f560f5c0028281102e01c408988150b3e22b444e81d480e30a0426384f70e8a01ec13288150446052c12984250ef90066251881104d2098c03885b300321d14095807b0d3e0c7418b87ff13721d0c0ba80a6803320340158761050e20542c085a50b6600ac3b084f701b21ba42028469161a22943e988090032037c3be401984c6059404780a1003101c62518811101a00ac3b0881700e21d14143881501b21ba445280ed07e61df41e5880881db10143e980df85ee0782038c2630256225c09e8316807b1b54016c6e501b22052015c815005600f4016807102321782038c0710f55018625684cf00c101c601580710bc1026e1c5843e80e301c4016807f82a6095c0b184d1040e05f2038c813005a00ac04d87d30bc201fc0e1825100e101fe015807f005a178401c881301361f4c2628583007a1e4c2cb86dd10ee037c04c837100e1037e12b872700f21d145518958813701fc016802b09da00f40a985e1040e135407281b30ac6011435a407f902601fc408809b01be0efc20481170e4d037e04d807f102200ac27682071265026e04d807f10220a9c3a288130b0600b401584ed007a1e4c3e984c50b2e1b4c36e86a910ee037c0a98257040e01c42b58567101a2564287848d0552129c0b981551641037e01e8793050a204c2cf858301361f4c26285970daa1b942d68421054e1d1436e88770c5201fc408802d078a00f43c9825701be23144ac881705522aac122804915b203fc242409b80fe20441538813005a094404d872681bf1c9c1e2894f011901c6038872680ff08fc015402d902600ac276803d0f26065c38287bd0efa161c016807f04fe0a9c15087450f56093411980c10bfa078c06f81c11171037e12687051022051c25d84c50ad6031e1df87d281830aac1268587042e167c32c865b0cba193437288a504d603042d688b9147e13741bf84bf0a0901fe3be802b00fe1782060c28b0cc901fe016881304e614cc409803d0f261c1403f87ab049a035203fc5f70416054c01584ed00ae0984507402d902600ac01e87930e0a1ef406387ab005a05c403f402d8542)) (q (ReplayFast.packedGroup 6 0x21143dd82a3078a00ca072c1ab012204a40e9884d02aa064c09b87331096072c41081d70f3e075407280a7106e06fc42240e59096075412d81cb10420374020884d10260a84151876d0ea2280437486a5106e06fc27f884512ca03943ef41298252212c0e9884d03ae1e7c2d281ab04b6037402581930a9202440aa87110f9206d40a581530eda20dc598817911ba123427f82a90dc61ba445484930d4a240c47f85b7093a111428e851b06c217fc19885e4836b096c06e804103aa204c21489b10dc622a44ee82a9036a23fc422844301ca0c841f441d783560b2459841d584fe0a2c59a896c83a706ac16a8b31026e1ccc0e8c82103970fc440941c38ac20c6418d40b98f760c2c05c41bf950a123a0ddc31305921e7a0dbc8ed01b106d615482d50db221320d6c53f0ac2213452a88448123204c09b87330356096c0484157826e1ccc0ab825b041e07f440341ab826e06960ab8732832704dc399819302af055c3db419380a6064c3ef405382c6134c029819584b60b4c3dd88a71231064e09b87330802204a0bcc289109505ce26a817282ef081c1db41378a961edc01f884d129e05dc09b8b0b023105de2a587b7007e213412f8087129e005c46d41758cc20bf20b9c01d0c6901ce2f2807306b905c605b80b50bfd0466561811882cb12f424684f50b3e0e9424c415d929e005c0ae411981a604620aec137090504662a587ad02322092088c1110759051e00e80ae827b158442241299656204a090c137024a012208fc1370782009a08dc1eb03ca0d8208cc099000903de1338ae4805b00b43d540f381e60a541b340f3942e1e32076c26104ca1c72070c56102720c6a053c25b0422029c2b08314814f1584053403380c615ac1ca803281bb1eec4ca8802818f058c4ab40838106205a050c4ff0b61020e04187370806213204dc561141d02361d585371479020e426881707de209404187e300ee0232047c4d5077e0d6a046c01d04ca2622041c84d07fe205a03ac4d102c6149a030c4d50735013e2cb86dd10ee038451c402d852a1e4a015c4530bf5006601587610032204c0168815009e1eac0468075102e0184026872680c300b44068813009e1eac40a806100561d8400c808d00ea205c14784ff09a2099404186d511861b942d589350b3e052c30785250f260b843f381930091020e2cb8a3f0b0a03dc3be4061803200b40158761102a013c3d58813011a01d440b880d0976132c02687d30e4e018417a8083011e17ec292845e811f0d5c296838d0a19020e00e83bf15360d6a03ac813051e20342c08005153a166424a86e30976132c45487d308120efc1fb880906820d441ac85f50676143c4c785b508861202027c815005a2034409801900561d84041804f0e4e01d440b8581011e125426587d308120e74125408f80561d8400c881504c2023a03ac04f005a204c00c802b0422128c26884f1095a2b9c2b4850d078a1dec2a1404f81062054016880d10260064299802b0ec2098c04784d10422013c0d0877d0f26161c03a8817095a13c40d28ae7054614343a289ff095e110429a83430fa611542658628811f0a4c144874504021e4a041c02b0ec2203400c8813005a2054047872704921344108804f03421df43c98083102e12b40d284f115ce14344ff84af0a8611043bd83090376005c1ee83428107167c14482170b0e14cc15e88dd0dc6190c32688a9038e044413581a906f603ac0c5850f067e15a435b860d0c620574543808307ea111c063408f849e1df42b885770fa6024c0d6408d849209441268727000a1df440b808b811615dc0478230808f049c22b8026805b011c39388130032023404d80a10f560984016824f0efa27945558ad90092128c09d402d81421eac04d8019005a1f4c26a8813101a12fc24685830b2e1b4c35480dd0ad615a4276850f0be6129c0a581d081bb011c01687d31026006425183be81430234023872701da204a04dc08d008e1c9c40980190056084404d87aa811b006440b80a1042202343d540a1808e204c25180470e4e204c00c802d0fa602e4050877d049e205c26a880d097e160c0158761077e02342f385690f56139414c807104fe125440a40b984260372050c257102e00b43e98813101a12fc246801900561d84050808d0f5608443dd807106360464093814b01c9023602387271026203425f858300561d84128808d0b2d028602384a31025011e01687d3003202841e180470236253c40b40478efa006401687d310262034132811b102e011c3d5824d01e602e43f340f3803a13541db81810296059c2f985291565011e08d8817005a1f4c13280190142011c409880d00561d84108842b034a059c13f852901e5046e1328019005a1f4c26a80991026203425f848d00561d8400287ab0422205410a81a102961e4c14481ca8143026401687d30032028440b80050f56098c26a801d042210ac2b489130972059a08cc27f03962052050c0a1005a1f4c05cc01d04ca0eca050c02d0fa6204c40684bf091a160c00c84d504ca00743f380b90ad206040c180490a1e05540a5888103e9011e04c802d0fa600641df80470f56001440b80a1024a04dc02480b989aa245a050c099008e1eac0028817003200b43e983bf1026203425f848d0b0600ac3b0848b004e108422c8815051e13fc2d886e90d4a) (q (ReplayFast.packedGroup 6 0x1584182413784ce016209ac13503a904363968403101903e61f7880c81b7085c011810d0ba502ce05c82030361025e3058820800309943e48711012e211442580b3059a09fc05c87b7040e1e7c09b87890556085c41b859f02ca21e430980070dc619340a18000816701dc059827f02a6088a059c077053601dc04b81370f120bd43db808310262bbc0a982690f3e085c1558415016601ac044808510420aec0c6804907da005c3ef84d30305025e08b8077012e0a6c3db4097807e020c03b8813066a036c04b84d102c20d0c13980170092022422e806b01f2065219ac03f01061f7c19083f9006e0cc61f68820865f15841ce41cf852a073a06ec25b01b90ac626382b0865709ec3dc43238a66158417a8ae88497100c125431f87ee1dfa185c7b107622032183c457126d0c1609c899c82e309ac53e818702e10bf613380e085ef091c3d242f5807e1eda162c32709fe12fc4a942198dca19944e088c309fe028416285ab0866053c2ba821909310bae35e866d07de0cd2015c02b0105072609681d48333066422483b481e3005c5154055839203c402a413382660752168c28b10e107560ea8744839f15840e7819281430a3c050401586fa005410c86670d1a10dc14789c0859b054c44842c380ee06b212cc01704b2120a0eac1d50e7e000c38a875107de1d1c1d883a10ea90b062b08230854f076c0b341cf873204ec0e7427b8e6a000c40a42478e42000c3e9420d82ce06020fdc4bf098e01fc01840d1854e09ec06880bd03f6083210ec20701721e320cbc1971019075e19981d6832f08743d8403b848e00ea0bbc1770075003e007803a81d303a401d407f80fe00ea02bc057007501360cb804c831b063401d42b98bee00ea0f4c1e900750ade0cb82f483e3065c0f84039807200ea153cacf00750a861b8803a822f045c01d429b8e7a00ea14bc657007507ee0fd803a8503272401d427b939600ea139c8e30075097645f803a805300a401d4191832200ea114c1970a19080e101803a836706cc01d41b9837200ea106c85f007506be0d7803a840f0a6c01d4205840a00ea0d0c2070075054e0a9803a828b0a9c01d40b9854200ea018c8450502211440883fb01721ed414b88491022211415c82650062134c00e8441024228aa05cc84504ca2044139813907fe06ec3ee40a3852a09940d08381014500c6160827b0e6221142c180310e9e1f1c3878847106a1324408848d08620b0c3c3824d0f6a0adc05c88490b3216a437186e90d521a9424c83ff07a20ccc1f7820d0452286412e40b9858221141618787049a1ed40a28295102209241fd80b8858709ec398854b0f6a0014424827b0e6211bc0a242c1908e09ec39882c3058200ea161c845106a1324018874f05260b0c42285830f8e1c3c2cb86390daa053c0a686e50bca0d7a161c27b0e620b044be803a8583192c0a242b792fa0a7e46b803a84f709ec4224145908a0a04139814500ee04e41308811139a0ae442242998272099c0dd41458f6a05143ce4297876220420a2c84500621d3c42388110006280439886e30dd2190c452814502221e1a0a2c7c70e1e03542648144826b04d401d4031908a00c4140c73104f7100c408403184ca01ec139812d0162005c42289cd11ce02ac42383710062204442287c70e1e0a8c14e87b50f3a0ec406a8849129e1e1a139c81107f62112134c64b007500c6034803084ab1ab4547418f831e00ea129c17b02fa007421741b1836200ea0dec1190ee905e62d089f681c7038c01d40df8272098c04dc09b007502e629f80b881af001438e40b981be01c2028c0b902f100d610b82ab049a0a142cf80c105fa054402880d7006a09ac33981bd0c1100d612685870ca2193432386e30069035614280d480b7058c269805a818f160c2c2872904ae031a123ca1f05c6224a11fc6d31152166455382b7063d018634b834510ae0182100c3bf040108ee20c802684670af42df4231877e175210ec0030e59084e39480031011082e27d854684132c4c08d42018242009a0fcc217057a246a0fbc4290b5107d614b803a83e710b408988ae83d30a5c16041e18bc60b0a0ecc3bf099e0d420eac1d50ea1075e246832b065a14420eac1d50e8a09841fd83ff027206ec3a041d5924e1c520e6c4450d7507260e681c883a707bc48f41cb80661e2201ec3bf007904a609c81ba81cf0f0400d8358807700ec3ad876101ce1db420187170272098c094875d037701dc4e641b5852a028a07dc41d01f6117a0cec2bf09ea131c36a886d1186292a073c3fb0ed9030612685870556085c32c8643046e1974452865b0dca19342cf8285028a09b42d585ad01ce0304209837f0c0103562cf82ab042e09342c380d510da13e40ce403b8eda1d841f7876305de00ec1d883a10ee106b604480aa835718c41b04195895a173202ac54700aa15120c9c561062e0c54093862c82f3058c269819482db15842f3405580aa07ca0abc15513c2058a094c3ff0ed904461f78118804b02041914023804a008c10b811081cb0aa415e859b06250246048826d0826105c1b240918ca219342bf86e3082216ba019c19302ae06ac048815f03a62134094831901ca052c0a9816b02da20dc0bc8033109505e607281530eda06ac048815f02520c6412d815704fe05e40dd403384b606b452a831b09be) (ReplayFast.packedGroup 6 0xac1c882290342134400f824902a605f40b0806500eb0c6404d40658492002c17a830b01e61c743dc80d1112100ae166802b06e90186373824d0d91007e1248391035e007c03a816300a308a40d0401f8066160c0288703003e06bc124839109da018425f80650452068407180930a1e153c2a8817d02be055c15086ab11860a1c4b281f309c60bda049c0e30126049e07980d280cb00cc272809300ca038a049c2cd052d018639682510f610146381801f00a200cc124839109da10842218475083211cc1ba807509ca160c03085690fce040411f80ff08ae09041a2816f06b2024a030c3910e06007c20c837500ea0144276842109aa00cc2c184430672024c1348060812716642d486e3115223fc1548b310d2d014659b87b8803f06bc38182490422029c170801f05a601440b18321024e106414e809307c9058e268816302f9049e05382490e0606bc00f83090f760f14284401f8422158418d81c30276049c0af84e3003d0b862b081bf0636070c23b81b9050106be17080a7035e0e4411482e1014e0e441b982e393460a8a170c70300660e4407181530452139403282cd052e09a44ea406580ca034a16fc11907de00ca16cc9a303910b5e1f789290f590b561df84cf06b5029626a82290536029412e42cf90420fc4399406387fe1eda014c01b078200a403141b7857a06da0eac1f3050d04fe3f38a5c8187030c09f402f818600ba0a2c14503a904c609881d4858f10ec0ea42c588720752014c02903a904be09781d4825704ac0ea42a38546075203cc07903a901ee03d81d4817b02f40ea40bf817e075215ac5b308c90abe2d982ec855b16cc2ec42a18b66125a14ec5b308c5020e2e68082852f171404142878b92020a141c5c701050a062e58082847f116404142358a7e020a118c2e10105086e171808284330b64041420785ae020a0fdc2e5010507ce173808283b3117404141c5859e020a0dfc2d5010506e629480828353148c04141a3895a020a0c8c5c3010505c616f808282db1744041415d850e05c2046c53b011902462ce809080470a1c011412d852207ca08ec4d10be90136141804c802b085c00a41158b06068a028c2d500a1043e2cc85b68167054c059410b842205b202bc05d00ad00b6002802c811707141aa400b8016022a079c3b10009038e00287aa81a31dd43d5827f01a2038c069c4030e3903463d581d5028a034406987a481c710c44d883ff0dc61ba43d288a90d4a0fbc3d683fb0b02166407187b50562182c2cc8a91037d038e00e8173022e023c162834081a709fc201871d04ca0754079807b01a60fcc09689cc81a7237437188a90352110c201871d125a1eb2068c3ff0f55022e3ba824f0f6d01fe3d683ef0f6d019e1f687de809f1dfc3c483f50eed013615685008077114c0414037864608c200ac2ab0469001e14e81d4800b204c40680370f7a00543be824d000a12fc0338405117a001c36a4005802a1df4126803b006200dc0028083009a1c9c00c857b080e182c0914015806e00ec0278030800f205437288c3051e13fc23589350142108c10c80070029019e01d8031000a020c2bd8018809f001404180670232013c12f808a80cf0014041872704a20132027c3d907ee0fcc1fa834501c61c9a01dc037101a001404182ef0a66131c00c84890076092412682510efa0574393403b902a07b400280830f7a1c14026804f0e4e16142c381190ef900de4068813001e1c9c01d87bd0e0a019c018807f006e1df203fc00501a6020a033c4bf0b060014041806701a61df2033c005010609342cb86dd10ee00641328153054201dc2bd81d5044619f403f403b9026003c393880d04ca001404185950efa161c126803b0fa6132c03380310032054c15080770af6075411188150c5201fe103879280cf16543be87bd0e0a00da01dc00501060074269803b0efa097c0b1894f040a060201dc7bd0e0a045c01880378542075404e8814801f204c40a8251101a001404182ef003201fc01885e10912003c3c9859f050a0e9c47d824b068200da007c01905de12240188207007609dc0338add001e0a5a033c0310f7a1c140ea809d0efa081c13c80670071003e21d800e8077081c00280830f7a1c143c882df05c21df404e81d500f204c401d407f8032001404184090af5001603f8815007e001440682510b020a3c54e849504361b8c26588a90fa6092c1a0851f07be1df42218a1280ff0bbc40a803f0b6600642ec85330b7601fc06840e382e61f4a068c39f101a001417780190b6617642998793050a0abc2c087bd0e0a00d43be81fb0b2e05d436e823f022a042c43b860915e901fe01880190af6020c2c088150b3201fc27685510ab22034002825101a21ba4452859711f6092c25f853081a316ac2d482910842038a03fc031003215ec0418005040e00c400c857b01061604128807f0b2e23ec12584bb077e06840a98565037206cc0c882c7071e076203fc03101a2075440a8251003215ec04186dd10ee047415a877d11f600c440a80190af6020c2cc86d50dca0efc002825101a2075414885ab00fe16b2068c207001e10e421d80d106e901fe10386dd10ee10842d3800f03aa043c08e83030552078c26a815300fe0a042b282c703650b362bd8082857728842d5426988aa020a0cac9cd02cb0ffc3ec41438422)))) (q (q (ReplayFast.packedGroup 6 0x21e108807e800b20dc00280f91035001600287b1010e1cb441b81370fb20ffc4064025804a122a064c2db063102ae2f880bd0091029e1ca802e810f0264086883680cb04ec5114005906e0194053828d05de1c2c0028197107210c4043879903e21b8c377864310ee02ac08887828157000c146824d0b0e0aac10b83ef02a2140c1048236810f0bbc1858197000a0fec1f7881b04d2021c41a89fb002a0a1c0ef821b024218cc024408785de1c2c3e180a7000a20e4043878307de206c126819703820ffc065860b0fb1021e177819704ca0c2c04380aa818309a449640ab82e20912053c2ef032e20dc00282ef04ca029c1fd81c9032902a60fd824280cb20dc00282ef00ca20d40cb811702c901961778197107220dc3e1870b01521e6414280ab0f06019412682ab018212ec46a82fb02a6078c57b40ab906e0bbc0cb8111000902a6177830b032e02a43c181710add02a641b88390f861c2c12680ab038202a2055c2ef061600141ff80cb07f60fbc3ec80ab103502a617780a8814b086c052406184620182055c34104d20f7a054c301032d029e03d8196814b113405e827881371084242409180f6088a044c269050d019641c87c301aa1e0a030c18f04ed014600f810b0fc2212c01ec3ff1029009600f80270ace106414e8190803f009400380a9001f03cc3dc4007803e009400384ed084216642d486e9114a2494007839100a2158401e8391000e0094007801f09da10842cc85a90dd22294492809b00a3038c1ff83ef00c203cc18586c90f5a12fc296400f804a001c00f84ed084203cc007856101c61ee42cc85a907fe0fbc37487a50f5a22940648925097e0c2a007c01900a2019420c83bf04020114007813e80cb009400383ff0136018607987a480a3001c012805100c2026c093406191f61c9a028c019004a001c0278126804b003c028802480bb0f3c2cb4025804a0efc1668569077e0b3409f823f05020174013405189aa009601283910fa60b3400383ef00a21f5400a84e50aa60292012c007059a23ec1fa83ff0e4e2024071813904d2009c2a983c5010a0a0200ac269052d001e1c88323014e2b5427284e701a6022400a829708ee204c4d18061000e01ec57c8265015500563cf80df077e13b4210884b014e20dc4d980890f6e0a3c2cf85af0dde21dc371864301a60e4456a84e506461c4400f803309aa019409f87890ad21234022823f0b22085c155801503c608e41008091046e056417c873300c2009430840df89da108442580a7106e26cc04487b7051e167c2d786e90d4a034c1c88ad509ca136419187110f921f7c01980650f1213042468acb0b22085c1558499029a053c04883290c35022605383230722098404440a7814e034e17a80a9809e026a053c4190646003c14b409b8136037c13185610722084403f82b71345026e2b0801900a300ac1b48732809f003c049402b91f6069a007c00f04c2003c13284e50aa20e441ba8419058a006403081270656034c2a984e50aa2007c1c884ed08420a442d886ef10ee026c0818987050d003e2728391045200ac028804f00021ccc3db8061001d014605c80a6809f0144015804f0aa613942a8839101e602960dc81210137009c20c837480a300ac02784e50aa20e44364841905ae0062027c4e50aa2007c1c884ed08420dd41628019032e034c13d800301e60a4406381a30b6212fc435402b8aaa13942a8854f072200ac02881dd00ea006404d80f3009d026e06980618e66000c3db402b8aaa13942a7839100560774028402b8aaa13942a783910056014608e817c805704842a985510a9e0e4413980170092014401580ff015100ae2a98551004d007e1c88249003e00ac2a7855109ca15542a9811d02fa0774114807500160484030805180a201ea030c02b0492153c2aa839109ca04740be81dd003e15442a9822900ea002c0908223028a014611d89a2809f059c0d1402b809e09241c8809b023a00ac2b0855d059a0edc052402b8722013c04d802b0452037a015c09b0722013c08e824900a20edc00f802b014a0a0420c806115a9029608082f480a30e44027805080570e440278051014a00ac1c8804f023a092400f82a702f904761148152814b026c027801f0722135411480010202018420c82968137013c00f82490722002c2b0821101360c6423e8569014a08a40ed82b8813708a404d404f803e09241c88373009e002c2b080898422268c03fc13305460c72027c39106e60b641c88373003e022402785590ab601fc013811d01c60404134800c823b0bd43ef826910420fb407140858432081c024404f86e60e44027807f85c6050a027c01f0112013c16681010645013e00f8089010a11cc49680e3009e019c410404f81c601fc126804e8203038c068c0f301770ffc3d24085810a15a43f38249004e03fc05d408981260224005409389aa0efc2b088b481130074518808e8017002c514871c810b049423e82dc8057007c268802b0ac20b3423f800b01ae021400e8a3105a9021600580d7049203c4042402b80560dcc268801f04920e4403280930abe11f41e283bf010a0b8c18e40858016035c124807701560214044804906860584259409389a209242b4821103fe1f9c00580d70242009c07f8457028e02bc1a1811c80cb134414b828308e6040416e402b8722) (q (ReplayFast.packedGroup 6 0x714187830d0f2602bc129821700fa00ea024c3fb09ee2a4c35286e906c62052008c03100060074133800b000a0124008815504a6229c1888b5a8023160c25e8349091a0454254850f067a0044041808d0cde110c2f5810908e10126018800304ce00142468283050e143c0ec8115114e05541294015800a011401884bd09ee002c001803504ce152c24687890f921c442c8884b06c61b8c37486a90d4a2a4c24c814b029a204c0eb82390f3e071400a829502fe135c13c82530106229c0ec80fa808b000c00e82670a96084426a805d000605b41088267062a087c1db4035803a099c095807b0161000e01a800b0072002c00187df07f2038a001c1a501c6000c02281ed0016001427b805b051a044c0e587c90e22212c024812d0dc61bbc37486eb0d5221dc352860305fe089c11782b3009a0fac04b404d89ee123425e8a950932145c0a681d70b3a0aea022c0e300160014001884b09fe016c02486ef0c461b8c326842d03961c443e4811300ee01343cf8045161a025a022c031003a099402280f50fcd0116019803109aa00741328181041a017426b8043008a09f40618270809b0a342cf8911042e0aac135804d03ca07ac0c4807302350176484820c80b7002c01c81a5001601ec13280e307f21f7c00e8b0d1312208201dc1550479000e01a803b0006038a024c42d052216c201dc00b001a00e61fd80e2806b002c57080e2804f00c408b80ba804b001426380308017002c01282350092009c01a873500720224411403987ee212a01ac2350272037a013c00b004a212c11a8085004e09a449680350e69009e042884b0276208c1fb803b0e6900960128039001608d40138031042201240e180e10372017414082690d2d009e0128039001608d413082b9004e0a1c09c823504d2275400c4027800a00e42638025001608d418d831703c6229c11f82810a1e082c36186e50136032a012c00b046a021409d8025004e18cc018402780c2016c149800509fe00940058085027600e411a84c700be009c21083ab0b621bac30185450a1e0a5a012c00b010a04ec10c88a7037e071401c8005046a09a4024805b00ca00c41e2802480cb019427f827f098e019c04e84f3063d02762cf83f70f29019e09d801907de00ec394405b8016021411a804900b50186005823500c20126130800a807301240058039046a0a1a024c00500160aa40e28219010a229c0338048811709ac1368187011602d40d5406780961e7c0e587110f9208d4130806504fe019c05c881300f313fc10b859f00de10c42d786e30dde1bb4326862304d609b408281890316061c1ae815d07c2031419685e3029e027c2c74067846a01fa030c219114e01fa02ec1b90125016e05c8064807300e413481d0807308fc0058235009200e409c87328093002c042813b0e6600ee13380f08073229c18d82670e6500d62ed88fa802b0a5413b400d80021cca005c10101c6001400a800d026e0ffc123803504d22ccc0018735051e13fc38c800b007200c416683bf000e009c24081e30206108445740398b0e0a3c02e83d3033900d60808061001b005407180c10019007e0e4807b1399003600f8b3f003e04040028111007200c41668035001900e6132811f039201ec4e6800c803f00cc425801f00622ba419887df006b0efc01d8173027e0d140d1401f82020a3c00284ff03da099441087890792007c21880a107da1b8c37786e90fbe1a2443b86a5003a00d40dd810302420bfc15480390976244c0414039800a0284375860301fa143c0414035803a164c22181bb020611e445782ff045a0f6c19e835906a612ec0ad84d2803f072403d89cd00cd005608080e3000a04740928143002a007c018815304ae0464054844b07fe091a014c0070055007e092810101c6001408e8143002a054c12b811901520634024801f028a01e401c401f80061cd4063825709ea131c14884310b6200ac37186e90036016c35486a502f6123424c8155064e12a419e82a4802b038c001873502861bfc38f82690e32002c2c38029006200d4166871b01a60054143804b0a1e068c15484bf091a165c36986d50d521b942538159003e0a440ba81070449007e098801f005500a600187190dfe1c7c39a84c7013a035401580290e35050e09b80e2824b001408080c10239001e1df80070bcd04760718003024a0b34018811d04260fbc399411d85be000459f89a901220a44218811c824b0494030c21301c60fbc09b402980c204c41028028826f000c399412581c6049412f80a9024204dc12c8048826f08fc0ea412580022cfc04883ff023e00c408b83ef0fa9047e2188291135204765a5805d898e13d402e409182a609940a28090823307cc4e9410182021c743db810d8806038a080c0e30f6e0fbc06087ac81ff0fbc3d640d384d2005406982868153057c05440e98f5a1edc08c81bd023e161c074818d024a13a2074c01d02a610c40c1817b09a6135c24680e904fe08742d8859f042e1ba436586a501f30f4424c40e98366029c0d840a5839201ec13289cc8077011407c401f859a0efc013848b047e00ec163801f06ea06a40744061828a0184052804881a7077c10d80488193096c16481f50192034a003c007090103e611f820081bf0c6c453823f050d02f605e88a681a7080c12d8312819709fc05c829503e1) (ReplayFast.packedGroup 6 0x4cc3c98029855200da009c003000e14cc004803b005609840078009002609fc1498289026600a401f4037806e0c4a01fc4d30266098420189d50e360d0401b831301ce0e6201bc20f03fa02aa014c003001e166400380090a66009400284f70a2a123400e88a90d9e0aa418981e30416286c36183d3158d004e1308003001e166400380090b02001430986e308062754454802909a6014c1a080230e320aa415e871b052a06d401b84d3002600fa014c0090006003c2cc8005000e100c37f871f0c261b8c01482f10e3100fe0028003001e166400380090c261b8c4548533004a160450a868f021d00f601c8003000e14cc004803b0272098c0dd87d304c604e40dd800907de0b0c3ea403b87f60ad400c40398072000c07180f300c500e601c800301ae043400440398072000c0078599000e00242c0800501c603cc3d187010f4a029414983ef0c261eb40de86e3005222a42a0403980720022007c00f007a0022008c00700060024299802500760012007c8150fc2003c00880090532007e20187348023000c079800900221ee43c5854b00890046004800f0fc20114130800300120fcc41180070a660ad43e587130c16028c00887a10296007a01dc5191589007e00180070a2a002429980250b02001427b85a5057a095444f815503c6094a008c007000600242998025000a13dc2f982f31526079c0f786a10d4a1aa445486c5151e241411583af0c09002600487df1026000c1fc803f0f6e007c20083ed0e66208409c82c28017000c2cc8007000a184c37486a509ee145424684bd10f20f545088499029e07bc05640098022212c40980030b32001c00282930c261b8c45487110f9200fc3db81cb0b1a007c005802909a604a439983f110420d04004879f052a008c154803b114e115c1f3853100d2066c13a403b807e1edc14a82a900e2039401bc47b07bd008e2cc85b70027143c298400980de10c40018599000e001414986130dde188c371864d0dd20af406d80790046053c1998013001100a60018599000e001430986e3115221e41ea86cf029a053c0f781e08017072c409884b00061664003800500220a4c30987110f920fac00583fd012e1cca00fc003007e09843db4011800600fc3db82a3002204cc42581cb006602941308733003e134c014879f006a2cd405f806b159a09e201ac4d3068215e4252822302d60e0a014c0030b1a001c2cc80d9057a1b8c32188a90b6e143c258853102aa20840408a86803f000c01f87b704c20a8c0038599036e1e7c00e88a90d9e0aa407280bd04f100760028007097a000c28a84f70d421b043718a95033e16f2008c003007e1edc1518005000e13dc4258599102607dc37188a90a660ad438887c90396098400584d307d620841a08b3512da12d429881690a1e00441bd879e8017000c2c686eb0c061ba435286e311521aa40038599000a13dc28a848d097a2a5448e885b0a8e15140e68198800f00c400e800711f6204c00387df08020072003c00b0052158400c801f1026002c1df80290ac2007404c8003006a166400284ff006e0a4c21882cf0b5e0cbc02386e30b1218b445481cb000e09840498443039e143c119879e806f002c014856104c2021a014c0e300060bd400fc403003b002c00e85610032002c00e8261006e001401a8003003e1584108807f0526237437188a90b0216641ff87210126143c2da8443005100de00280350006007c00e800b04c21584108807f0526237437188a9039e16042a582fd0552043c28780930032000c2c08005006a0a4c46e86e3115223fc08786e90d4a19342cc84ff00160ffc3c78777042e07e413680eb038e062c05b82eb067e123425f80f90afd007e00e87331026002c00f87df04c604e41618330803f00dc027810a803b000c06b800305ea007c00e800305ea002c0b980e301e60d0407f401d80060bd400284bf091a007400fc0e301a2000a00ec265000a00d427f800b0006007c00e8293011e237419388d8806b00c440a8149102a000c00580f30f721cd4425805105820332005c031001600ec01a805d0812038c0028293000625bc37486a5080a13fc10880050e4e1f4c26a821507e6052c227805a80bb00d440a403b8016102401d803500160164130872702560fcc0d6880880b301ec393403b81c600d61fd800a801f003c001401587fa1cca005c00b0069004618e8315025e0e62005c0311026000c01f87b71096002c149801107d6025c1fc87de8023001427f8263102600141f58a35104201643ef400b800600fc3db82a30256212c0018599000a13fc131854b042203dc0e580e5102607dc1fc86e30fbe22a426a801d0da2017404b40038006002c2048003002a002a001c011001a002c2518011053e000a008c03b0016128c008803b00160fcc1fd812300b7182c404403b801600ec01a404d842e022c11e403b9026002c00883f90fbe134c01d40498a961df201dc01d00160fac410834107050046005803b0022128a022c4090e6900ee0058011006b1ccc00ac3fd1025004600a800b080a0054008800b07f61f4a00ac00b00222b243ef4011802a002c1f98005000600d402280310092052c2a583fb0b0612f427b801d091a006440a87050efa202421683630dc61ba437586ed0c861aa435286030d3a216c0e980110006152c3be82670552))) (q (ReplayFast.packedGroup 5 0x1c009cb3505350036006801103950036009800d000b10c4001859901e600443db800703ea0014399820300de09840f481cf002a0c6401883f10b52039441086e30dd222a434386a50d9e0ba401a87de801b00443cf8013051610c400185a501e600443db8007001a054c05c81cb040600542d784010dc61f7c321864d0a5607e40aa818504ba02cc0d9801b014d005600180f300221edc003800509da13d409e801e8027212c008c0110026038a008c003002600440038091024d004e0088007026900460088015000e004c14f87268027004440a8015003215842f08811002609240018599000a001c127877d01921e4c16886e311f609bc12540138006004440a8599002a001c10187bd0e0a160400280f3003202e413085611022178401282b1124a004c4e3828b0da610cc21387930c8622a406481e90efa0c642f4831300960aa408788ff02f2146428985ef01de0502008c015000e02e4008801d086200a400b82490806009c00382030006166405c8581000a13d41f785a90e521b8c454802305520c4c18c813b03d21c6c15e80dd0e31008e2cc86cf09a6008a00bc029003a005400380b9000603cc20180ed004e001426380168053004401540278062064c03a81df0125007e0a9820304c202e415c80570639007600f80118022005600a80e3000603cc0038027003a092400a80e3000a000c07980070a66131c3dc82ad0b3210c403184f507de1e942d487ad01d21b8c22188a9123a182a00ec015000603cc0718099000e03b40a987b900c61e940bb8031004a005e001852f0009005607181270005004e00280030b020afc36d86030da622a435484c709ea1664003848d0a2a17b402a891c801f001c007829f01c50046003829e801f0fec005c813002a002600080078006001c2998009001e00ec005803908160ffc1fa8727101204e400982930072002c004840b07fe0fd44048003000e14cc002800f00761c9c09c801300921c1413085990b02184c37188a9003a00440168793060e229c18982a905960e642dc8977002e110c110818302f612ac1ef401d8dd21a9437186a9001e001c0018005091a257c1a6840e80271c9c1308059035900460028003001e166400380090c261bac301801109ee14cc01286e90d4a0c9437188a90c9a190c0058581128a0af410b8443082a03ac1f180b7012a01f452281ef0099002e01e80390006001c299800509ee0024012800f0076166413080130fa61c9c00580530efa13cc127827f05260a2449287930da622a409984d30b02092c01480228017004c1308003000e14cc004800f0076166400e800b115209fc14982890d9e) (q (ReplayFast.packedGroup 2 0x600888130022212c00480010492000c07980110f6e001c2cc81cb0066080c05c80150536054c036800d000a10c43cf828b0b5e1b8c377864d0c4607e40c280b3036600841ca80cf005e040c0218041055e0c4a006c011000e000c07980130f6d002600880088003004400380010022000c07987b7001a) (ReplayFast.packedGroup 0 0x6002c00040038006003c00040038946))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295020 : (runProg 6 (evenMask 217) (s2295020,get4 s2295020 0) p2295020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  intro h44 h64 h73 h84 h90 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2295020 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R Z4128 u126 126),(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1217,(R u44 Z2238 44),Z3384⟩,⟨Z503,Z1502,(R Z2482 u108 108),Z3691⟩,⟨(R u71 Z751 71),(R Z1631 u64 64),Z2772,Z3909⟩,⟨(R u84 Z1021 84),Z1931,(R u57 Z3000 57),Z4043⟩⟩,⟨⟨⟨Z247,(R Z4144 u124 124),Z247,Z247⟩,(R u122 (R u90 Z1334 90) 122),Z2329,Z3454⟩,⟨Z567,(R u90 Z1537 90),Z2594,Z3775⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),Z2833,Z3948⟩,⟨Z1088,(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57),(R Z4063 u126 126)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4160 u126 126),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1388 u89 89),(R (R Z2381 u106 106) u126 126),Z3550⟩,⟨Z635,Z1569,Z2650,Z3826⟩,⟨(R u1 Z814 1),Z1799,Z2872,Z3968⟩,⟨(R u7 Z1137 7),Z2055,Z3245,Z4089⟩⟩,⟨⟨(R u71 Z370 71),(R u90 (R u84 Z1431 84) 90),Z2432,Z3619⟩,⟨(R u7 Z710 7),Z1594,(R u37 Z2716 37),Z3868⟩,⟨(R u84 Z950 84),(R u37 Z1880 37),Z2906,(R Z4008 u106 106)⟩,⟨Z1177,(R (R Z2218 u105 105) u108 108),Z3318,(R Z4112 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4132 u106 106),Z61,Z61⟩,Z1222,(R u44 Z2242 44),Z3390⟩,⟨(R u73 Z523 73),Z1509,(R Z2486 u108 108),Z3716⟩,⟨Z762,Z1635,Z2795,Z3925⟩,⟨Z1028,(R u101 Z1935 101),(R u57 Z3010 57),(R Z4047 u124 124)⟩⟩,⟨⟨⟨Z287,Z4148,Z287,Z287⟩,Z1343,Z2341,Z3473⟩,⟨(R Z594 u108 108),Z1553,Z2618,Z3784⟩,⟨Z795,Z1724,Z2841,Z3952⟩,⟨Z1102,(R u101 (R u71 Z2000 71) 101),(R (R Z3179 u58 58) u64 64),Z4069⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4164,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1394,Z2392,Z3579⟩,⟨Z673,Z1580,Z2659,Z3830⟩,⟨Z833,Z1818,(R Z2883 u64 64),Z3973⟩,⟨(R u7 Z1146 7),(R u57 Z2067 57),(R (R Z3260 u123 123) u125 125),(R Z4097 u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1447,(R u44 Z2440 44),Z3641⟩,⟨(R u7 Z719 7),Z1600,(R u101 Z2742 101),Z3876⟩,⟨(R u84 Z997 84),(R u101 Z1889 101),Z2910,Z4012⟩,⟨Z1191,(R (R Z2222 u105 105) u123 123),Z3324,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4136 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1226 84),(R u37 Z2281 37),Z3434⟩,⟨(R u73 Z531 73),Z1516,(R u57 Z2497 57),Z3752⟩,⟨Z772,Z1652,Z2807,(R Z3933 u124 124)⟩,⟨Z1058,(R u101 Z1939 101),(R u57 Z3014 57),Z4055⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4152,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1358,Z2348,Z3501⟩,⟨(R Z598 u108 108),Z1558,(R (R Z2642 u113 113) u123 123),Z3801⟩,⟨Z799,Z1731,Z2858,Z3956⟩,⟨Z1123,Z2027,(R (R Z3184 u58 58) u64 64),(R Z4073 u114 114)⟩⟩,⟨⟨(R u7 Z342 7),Z1413,Z2409,Z3593⟩,⟨Z687,Z1584,(R u84 Z2680 84),Z3854⟩,⟨(R (R Z885 u20 20) u26 26),(R Z1865 u108 108),Z2887,(R Z3977 u124 124)⟩,⟨(R u71 Z1163 71),(R u44 Z2119 44),Z3299,Z4104⟩⟩,⟨⟨Z455,Z1473,(R Z2459 u64 64),Z3661⟩,⟨(R u7 Z725 7),Z1607,Z2758,Z3880⟩,⟨(R u84 Z1004 84),(R u101 Z1896 101),(R u57 Z2921 57),Z4016⟩,⟨Z1202,(R u44 Z2227 44),Z3332,(R Z4120 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4140,Z185,Z185⟩,(R u57 Z1250 57),(R u101 Z2304 101),Z3446⟩,⟨Z546,Z1529,(R Z2562 u58 58),Z3756⟩,⟨Z780,Z1656,Z2815,Z3943⟩,⟨Z1077,Z1958,(R u57 Z3106 57),(R Z4059 u114 114)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4156 u114 114) u126 126),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1365,Z2359,Z3534⟩,⟨(R (R Z621 u5 5) u9 9),Z1563,(R (R Z2646 u113 113) u123 123),Z3822⟩,⟨Z803,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2863,Z3961⟩,⟨Z1128,Z2034,(R Z3234 u64 64),(R Z4077 u126 126)⟩⟩,⟨⟨(R u71 Z365 71),(R u90 Z1423 90),Z2418,Z3614⟩,⟨Z702,Z1589,Z2700,Z3861⟩,⟨Z935,(R Z1869 u108 108),Z2896,Z4001⟩,⟨(R u71 Z1171 71),Z2170,(R (R Z3312 u124 124) u126 126),(R Z4108 u114 114)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),(R (R Z1496 u89 89) u125 125),Z2470,Z3668⟩,⟨(R u71 Z745 71),Z1627,Z2767,Z3884⟩,⟨(R u84 Z1016 84),(R u37 Z1906 37),(R u57 Z2925 57),Z4039⟩,⟨Z1210,(R u44 Z2234 44),Z3351,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),(R Z4129 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1219 84),(R u44 Z2239 44),Z3385⟩,⟨(R Z515 u9 9),Z1503,(R Z2483 u108 108),Z3701⟩,⟨Z758,(R Z1632 u64 64),Z2773,Z3918⟩,⟨(R u84 Z1022 84),(R u101 Z1932 101),(R u57 Z3001 57),(R Z4044 u114 114)⟩⟩,⟨⟨⟨Z261,(R Z4145 u126 126),Z261,Z261⟩,(R u90 (R Z1335 u89 89) 90),Z2332,Z3458⟩,⟨Z577,(R u90 Z1538 90),Z2601,Z3776⟩,⟨Z790,(R u37 (R u1 Z1677 1) 37),Z2834,Z3949⟩,⟨Z1092,(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),Z4065⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4161,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1389 u89 89) u123 123),Z2382,Z3572⟩,⟨Z652,Z1571,Z2652,Z3827⟩,⟨(R u1 Z817 1),(R (R Z1813 u67 67) u97 97),Z2875,Z3970⟩,⟨(R u7 Z1139 7),Z2056,Z3257,(R Z4091 u114 114)⟩⟩,⟨⟨Z386,(R u90 Z1432 90),Z2434,Z3620⟩,⟨(R u7 Z713 7),Z1595,Z2722,Z3873⟩,⟨(R u84 Z952 84),(R u37 Z1882 37),Z2907,Z4009⟩,⟨Z1182,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3319,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4133 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1223,(R u44 Z2243 44),Z3422⟩,⟨Z525,Z1510,(R Z2487 u108 108),Z3742⟩,⟨Z764,Z1636,(R (R Z2800 u114 114) u126 126),(R Z3927 u114 114)⟩,⟨Z1032,(R u101 Z1936 101),(R u57 Z3011 57),(R Z4048 u126 126)⟩⟩,⟨⟨⟨Z289,Z4149,Z289,Z289⟩,Z1346,Z2342,Z3477⟩,⟨(R Z595 u108 108),Z1554,Z2630,Z3786⟩,⟨Z796,Z1726,Z2843,Z3953⟩,⟨Z1104,Z2011,(R (R Z3180 u58 58) u64 64),(R Z4070 u106 106)⟩⟩,⟨⟨⟨Z334,(R (R Z4165 u124 124) u126 126),Z334,Z334⟩,Z1400,Z2394,Z3586⟩,⟨Z675,Z1581,Z2661,Z3833⟩,⟨Z864,Z1819,(R Z2884 u64 64),(R Z3974 u114 114)⟩,⟨(R u7 Z1148 7),(R u57 Z2070 57),(R Z3262 u123 123),(R Z4099 u126 126)⟩⟩,⟨⟨(R (R (R u73 Z436 73) u89 89) u105 105),Z1469,(R u44 Z2442 44),Z3644⟩,⟨(R u7 Z720 7),Z1604,(R (R Z2748 u113 113) u125 125),Z3877⟩,⟨(R u84 Z999 84),(R u101 Z1891 101),Z2911,Z4013⟩,⟨Z1196,(R u44 Z2224 44),Z3325,Z4117⟩⟩⟩,⟨⟨⟨⟨Z152,(R (R Z4137 u106 106) u124 124),Z152,Z152⟩,(R u84 Z1227 84),(R u37 Z2285 37),Z3439⟩,⟨(R u73 Z535 73),Z1520,(R u57 Z2503 57),Z3753⟩,⟨Z774,Z1653,Z2808,(R Z3935 u126 126)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u101 Z1940 101),(R u57 Z3015 57),(R Z4056 u106 106)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4153 u114 114),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1362,Z2349,Z3503⟩,⟨Z599,Z1559,(R Z2643 u113 113),Z3816⟩,⟨Z800,Z1732,Z2859,(R Z3957 u124 124)⟩,⟨Z1124,Z2030,Z3211,Z4074⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1418 u20 20) u26 26),Z2411,Z3596⟩,⟨Z689,Z1585,(R u84 Z2683 84),Z3858⟩,⟨(R u90 (R u84 Z901 84) 90),(R Z1866 u108 108),Z2888,(R Z3978 u126 126)⟩,⟨(R u71 Z1165 71),(R u44 Z2128 44),Z3300,(R Z4105 u106 106)⟩⟩,⟨⟨Z458,Z1487,Z2463,Z3663⟩,⟨(R u71 Z733 71),Z1611,Z2762,Z3881⟩,⟨(R u84 Z1006 84),(R u101 Z1901 101),(R u57 Z2922 57),Z4034⟩,⟨(R Z1203 u20 20),(R u44 Z2229 44),Z3335,(R Z4121 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u84 Z186 84),(R Z4141 u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u57 Z1253 57),(R u101 Z2311 101),Z3449⟩,⟨(R u44 Z553 44),(R u90 Z1531 90),(R Z2563 u58 58),Z3757⟩,⟨Z783,Z1657,Z2817,Z3944⟩,⟨Z1079,(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57),Z4060⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4157 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1366,Z2370,Z3545⟩,⟨(R (R Z625 u5 5) u9 9),Z1565,Z2647,Z3823⟩,⟨Z804,(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z2865,Z3963⟩,⟨Z1129,Z2049,(R Z3235 u64 64),Z4082⟩⟩,⟨⟨(R u71 Z366 71),(R u84 Z1425 84),Z2420,Z3615⟩,⟨Z703,Z1590,(R u37 Z2703 37),Z3862⟩,⟨(R Z938 u20 20),(R Z1870 u108 108),Z2897,Z4002⟩,⟨(R u71 Z1172 71),Z2196,(R (R Z3313 u124 124) u126 126),Z4109⟩⟩,⟨⟨(R u90 Z478 90),(R (R Z1498 u89 89) u125 125),Z2471,Z3670⟩,⟨(R u71 Z746 71),(R Z1628 u64 64),Z2768,Z3885⟩,⟨(R u84 Z1017 84),(R u37 Z1907 37),(R u57 Z2926 57),Z4040⟩,⟨Z1212,(R u44 Z2235 44),Z3353,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z4130,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1220 84),(R u44 Z2240 44),Z3386⟩,⟨(R u73 Z520 73),Z1504,(R Z2484 u108 108),Z3708⟩,⟨Z759,Z1633,Z2776,(R Z3921 u106 106)⟩,⟨Z1023,(R u101 Z1933 101),(R u57 Z3002 57),Z4045⟩⟩,⟨⟨⟨Z264,Z4146,Z264,Z264⟩,Z1341,Z2335,Z3469⟩,⟨Z583,Z1540,Z2615,Z3778⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),Z2837,Z3950⟩,⟨Z1094,(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),Z4067⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4162 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1390 u89 89) u123 123),Z2385,Z3574⟩,⟨Z654,Z1572,Z2655,Z3828⟩,⟨(R u1 Z823 1),(R (R Z1814 u67 67) u97 97),(R Z2880 u64 64),(R Z3971 u106 106)⟩,⟨(R u7 Z1141 7),Z2057,(R (R Z3258 u123 123) u125 125),Z4093⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R u90 (R u84 Z1434 84) 90),Z2435,Z3632⟩,⟨(R u7 Z714 7),Z1597,(R u101 Z2729 101),Z3874⟩,⟨Z961,(R u37 Z1885 37),Z2908,Z4010⟩,⟨Z1184,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3321,(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4134 u106 106) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1224,Z2276,Z3425⟩,⟨Z526,Z1514,(R u57 Z2490 57),Z3745⟩,⟨Z769,Z1641,(R (R Z2804 u114 114) u126 126),Z3929⟩,⟨(R Z1046 u5 5),(R u101 Z1937 101),(R u57 Z3012 57),Z4050⟩⟩,⟨⟨⟨Z293,(R Z4150 u124 124),Z293,Z293⟩,Z1347,Z2345,Z3495⟩,⟨(R Z596 u108 108),Z1556,Z2639,Z3787⟩,⟨Z797,Z1729,Z2850,(R Z3954 u114 114)⟩,⟨Z1110,Z2023,(R (R Z3181 u58 58) u64 64),Z4071⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4166 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1401,Z2401,Z3589⟩,⟨Z677,Z1582,Z2664,Z3835⟩,⟨Z871,(R u44 Z1820 44),(R Z2885 u64 64),Z3975⟩,⟨(R u7 Z1149 7),(R Z2086 u9 9),(R (R Z3263 u123 123) u125 125),Z4101⟩⟩,⟨⟨Z440,Z1470,(R u44 Z2448 44),Z3645⟩,⟨(R u7 Z722 7),Z1605,Z2753,Z3878⟩,⟨(R u84 Z1000 84),(R u101 Z1892 101),(R u57 Z2919 57),(R Z4014 u124 124)⟩,⟨Z1197,(R u44 Z2225 44),Z3327,Z4118⟩⟩⟩,⟨⟨⟨⟨(R Z164 u20 20),(R (R Z4138 u106 106) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1228,(R u37 Z2291 37),Z3441⟩,⟨Z538,(R u90 Z1527 90),Z2542,Z3754⟩,⟨Z775,Z1654,Z2811,Z3939⟩,⟨(R (R Z1075 u69 69) u81 81),(R u101 Z1941 101),(R u44 Z3072 44),Z4057⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4154 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1363,Z2351,Z3506⟩,⟨Z602,Z1560,(R (R Z2644 u113 113) u123 123),Z3820⟩,⟨Z801,Z1734,Z2860,(R Z3958 u126 126)⟩,⟨Z1125,Z2031,(R Z3232 u64 64),Z4075⟩⟩,⟨⟨(R u7 Z344 7),(R u90 Z1421 90),Z2414,Z3610⟩,⟨Z699,Z1586,(R u84 Z2692 84),Z3859⟩,⟨Z917,Z1867,Z2889,Z3979⟩,⟨(R u71 Z1167 71),(R u44 Z2132 44),Z3310,Z4106⟩⟩,⟨⟨(R u73 Z467 73),(R Z1494 u89 89),Z2464,Z3665⟩,⟨(R u71 Z736 71),Z1612,Z2764,Z3882⟩,⟨(R u84 Z1008 84),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2923 57),Z4035⟩,⟨(R Z1205 u20 20),(R u44 Z2231 44),Z3336,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u84 Z187 84),Z4142,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u90 Z1331 90),(R u101 Z2317 101),Z3451⟩,⟨(R u44 Z559 44),(R u90 Z1532 90),(R Z2566 u58 58),Z3762⟩,⟨Z785,Z1658,Z2824,Z3945⟩,⟨Z1080,(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57),Z4061⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4158,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1367,(R (R Z2378 u106 106) u126 126),Z3547⟩,⟨Z628,Z1566,Z2648,Z3824⟩,⟨Z806,Z1765,Z2866,Z3964⟩,⟨(R u7 Z1132 7),Z2051,(R Z3236 u64 64),(R Z4085 u106 106)⟩⟩,⟨⟨(R u71 Z368 71),Z1426,Z2427,Z3616⟩,⟨Z704,Z1591,(R u37 Z2710 37),Z3864⟩,⟨(R Z940 u20 20),(R u37 Z1873 37),Z2900,Z4005⟩,⟨(R u71 Z1174 71),Z2214,(R (R Z3316 u124 124) u126 126),Z4110⟩⟩,⟨⟨Z493,(R (R Z1499 u89 89) u125 125),Z2476,Z3677⟩,⟨(R u71 Z748 71),(R Z1629 u64 64),Z2770,Z3886⟩,⟨(R u84 Z1018 84),(R u37 Z1910 37),(R u57 Z2927 57),(R Z4041 u106 106)⟩,⟨(R u84 Z1213 84),(R u44 Z2236 44),Z3359,(R Z4126 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z45 1),Z4131,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1221 84),(R u44 Z2241 44),Z3388⟩,⟨(R u73 Z522 73),Z1508,Z2485,Z3710⟩,⟨Z761,Z1634,Z2783,Z3923⟩,⟨Z1025,(R u101 Z1934 101),(R u57 Z3003 57),Z4046⟩⟩,⟨⟨⟨Z267,(R Z4147 u114 114),Z267,Z267⟩,Z1342,Z2339,Z3472⟩,⟨Z593,(R u90 Z1543 90),Z2616,Z3780⟩,⟨Z794,Z1712,Z2839,(R Z3951 u106 106)⟩,⟨Z1098,(R u101 (R u71 Z1999 71) 101),Z3178,Z4068⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4163 u126 126),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1391 u89 89) u123 123),Z2388,Z3575⟩,⟨Z656,Z1579,Z2658,Z3829⟩,⟨(R u1 Z827 1),(R (R Z1817 u67 67) u97 97),(R Z2881 u64 64),Z3972⟩,⟨(R u7 Z1145 7),Z2060,(R (R Z3259 u123 123) u125 125),Z4095⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),(R u84 Z1437 84),(R u44 Z2436 44),Z3635⟩,⟨(R u7 Z716 7),Z1598,(R u101 Z2736 101),Z3875⟩,⟨(R (R Z969 u67 67) u81 81),(R u37 (R Z1888 u5 5) 37),Z2909,(R Z4011 u114 114)⟩,⟨Z1186,(R (R Z2221 u108 108) u123 123),Z3322,(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4135 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1225 84),(R u37 Z2278 37),Z3433⟩,⟨Z529,Z1515,(R u57 Z2493 57),Z3746⟩,⟨Z770,Z1642,Z2806,Z3931⟩,⟨Z1051,(R u101 Z1938 101),(R u57 Z3013 57),Z4053⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4151 u126 126),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1348,Z2346,Z3500⟩,⟨(R Z597 u108 108),Z1557,(R (R Z2641 u113 113) u123 123),Z3789⟩,⟨Z798,Z1730,Z2855,Z3955⟩,⟨Z1120,Z2025,(R Z3183 u58 58),Z4072⟩⟩,⟨⟨(R u7 Z340 7),Z1404,Z2404,Z3591⟩,⟨Z678,Z1583,Z2679,Z3837⟩,⟨Z883,(R u44 Z1829 44),Z2886,Z3976⟩,⟨(R u71 Z1161 71),(R u44 Z2118 44),Z3298,Z4103⟩⟩,⟨⟨Z453,Z1471,Z2450,Z3651⟩,⟨(R u7 Z723 7),Z1606,Z2755,Z3879⟩,⟨(R u84 Z1002 84),(R u101 Z1895 101),(R u57 Z2920 57),(R Z4015 u126 126)⟩,⟨Z1198,(R u44 Z2226 44),Z3328,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u84 Z184 84),(R Z4139 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u57 Z1248 57),(R u37 Z2294 37),Z3443⟩,⟨(R Z544 u67 67),Z1528,Z2560,Z3755⟩,⟨Z777,Z1655,Z2813,Z3941⟩,⟨Z1076,Z1957,(R (R Z3074 u58 58) u64 64),Z4058⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4155 u114 114) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1364,Z2354,Z3524⟩,⟨Z609,Z1562,(R Z2645 u123 123),Z3821⟩,⟨Z802,Z1735,Z2862,Z3959⟩,⟨Z1126,Z2033,(R Z3233 u64 64),(R Z4076 u124 124)⟩⟩,⟨⟨(R u71 Z362 71),(R u90 (R u84 Z1422 84) 90),Z2415,Z3613⟩,⟨Z701,Z1588,(R (R Z2694 u114 114) u124 124),Z3860⟩,⟨Z932,(R Z1868 u108 108),Z2895,Z4000⟩,⟨(R u71 Z1169 71),(R Z2142 u58 58),(R (R Z3311 u124 124) u126 126),Z4107⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R (R Z1495 u89 89) u125 125),Z2465,Z3666⟩,⟨(R u71 Z739 71),Z1617,Z2766,Z3883⟩,⟨(R u84 Z1012 84),Z1905,(R u57 Z2924 57),Z4038⟩,⟨(R u84 Z1209 84),(R u44 Z2233 44),Z3339,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4143,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u122 (R u90 Z1332 90) 122),(R (R Z2325 u105 105) u125 125),Z3452⟩,⟨(R u44 Z564 44),Z1534,(R Z2567 u58 58),Z3763⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),Z2829,Z3946⟩,⟨Z1087,(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57),(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4159 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1384,(R (R Z2380 u106 106) u126 126),Z3548⟩,⟨(R u73 Z631 73),Z1568,Z2649,Z3825⟩,⟨Z808,Z1787,Z2869,Z3965⟩,⟨(R u7 Z1135 7),Z2054,Z3237,Z4087⟩⟩,⟨⟨(R u71 Z369 71),(R u84 Z1428 84),Z2430,Z3618⟩,⟨(R u7 Z707 7),Z1592,(R u37 Z2712 37),Z3866⟩,⟨(R u84 Z948 84),(R u37 Z1879 37),Z2901,Z4007⟩,⟨(R u71 Z1175 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3317,(R Z4111 u124 124)⟩⟩,⟨⟨Z499,Z1500,Z2477,Z3689⟩,⟨(R u71 Z749 71),(R Z1630 u64 64),Z2771,Z3895⟩,⟨(R u84 Z1020 84),(R u37 Z1913 37),(R (R u57 Z2929 57) u58 58),Z4042⟩,⟨(R u84 Z1215 84),(R u44 Z2237 44),Z3382,(R Z4127 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295020 ok2295020)
