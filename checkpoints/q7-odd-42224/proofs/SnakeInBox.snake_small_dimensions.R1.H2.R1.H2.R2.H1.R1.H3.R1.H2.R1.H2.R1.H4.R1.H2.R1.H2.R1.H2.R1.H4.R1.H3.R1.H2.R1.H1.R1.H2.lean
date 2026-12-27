import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1387137825643986964) (lf 132507057823949) (lf 1695936)) (node (lf 10805715081) (lf 106115691405495) (lf 17114816747) (lf 10805715081)) (node (lf 106113677893785) (lf 1794255) (lf 3383707) (lf 106113677893785)) (node (lf 8560118005452542083208) (lf 1144036915530023070) (lf 11274936360) (lf 8560118005452542083208))) (node (node (lf 13221568645) (lf 7010591510958326464662) (lf 132507192058031) (lf 2064579)) (node (lf 117108257235077) (lf 106115691421873) (lf 1148555360443547838) (lf 117108257235077)) (node (lf 55528894308389) (lf 1712335) (lf 1753223) (lf 55528894308389)) (node (lf 8707709976289488437388) (lf 130307766132901) (lf 13892943916) (lf 8707709976289488437388))) (node (node (lf 1188959098322862084) (lf 864792845495992488) (lf 2023669) (lf 15436734566)) (node (lf 6789122479188201341064) (lf 1459208065340948484) (lf 3457321) (lf 6789122479188201341064)) (node (lf 125906229436549) (lf 134705007206549) (lf 1597592) (lf 125906229436549)) (node (lf 132503030849705) (lf 8781695141208057757862) (lf 125356405981236) (lf 132503030849705))) (node (node (lf 647185) (lf 106115557187741) (lf 16980549861) (lf 2064598)) (node (lf 1279055281468375052) (lf 110514274869385) (lf 3342663) (lf 1279055281468375052)) (node (lf 127005338427555) (lf 16846151899) (lf 13423050780) (lf 127005338427555)) (node (lf 3959873587) (lf 1080992019110232232) (lf 16912924726) (lf 3959873587)))) (node (node (node (lf 1597573) (lf 9002857885867424759972) (lf 132507057627309) (lf 15436611686)) (node (lf 7674638256168252833928) (lf 106115691372719) (lf 139105067180221) (lf 7674638256168252833928)) (node (lf 1335331) (lf 1925339) (lf 11543830572) (lf 1335331)) (node (lf 129204361715875) (lf 15772459235) (lf 125355600674856) (lf 129204361715875))) (node (node (lf 11074183301) (lf 9076653869361651826838) (lf 140203773452463) (lf 1736904)) (node (lf 1252017190627065862) (lf 869299194305118384) (lf 3482023) (lf 1252017190627065862)) (node (lf 99517145063587) (lf 132505178579145) (lf 1966215) (lf 99517145063587)) (node (lf 11879702695) (lf 8707908163813707907236) (lf 16107536428) (lf 11879702695))) (node (node (lf 110511187435657) (lf 9224227824150620029098) (lf 2007219) (lf 2064591)) (node (lf 828750302635278472) (lf 117111478853765) (lf 3391797) (lf 828750302635278472)) (node (lf 8412526037914533249156) (lf 1098995421161226388) (lf 1736856) (lf 8412526037914533249156)) (node (lf 106114751766673) (lf 132506789404901) (lf 17047126068) (lf 106114751766673))) (node (node (lf 1302673) (lf 106115557138605) (lf 16443547829) (lf 16913301604)) (node (lf 4228112407) (lf 1044949476249747652) (lf 3391845) (lf 4228112407)) (node (lf 8486285992611741450374) (lf 121510733455517) (lf 14362574876) (lf 8486285992611741450374)) (node (lf 12550840499) (lf 16846282987) (lf 13423296570) (lf 12550840499)))) (node (node (node (lf 1597587) (lf 9002857885867424645268) (lf 139104127393965) (lf 1638595)) (node (lf 12013723795) (lf 140200686117023) (lf 1139548161054703804) (lf 12013723795)) (node (lf 15235063971) (lf 14832771277) (lf 12483354682) (lf 15235063971)) (node (lf 1417261) (lf 15772442787) (lf 17047027752) (lf 1417261))) (node (node (lf 188423) (lf 101717107974297) (lf 132507057856721) (lf 1966280)) (node (lf 118208171548823) (lf 869298094524989600) (lf 3227913) (lf 118208171548823)) (node (lf 125906229436579) (lf 941365585509941392) (lf 2080903) (lf 125906229436579)) (node (lf 12819226795) (lf 1892455) (lf 102266661453876) (lf 12819226795))) (node (node (lf 7379454313395251101828) (lf 9224227823600260169882) (lf 2023603) (lf 15302557796)) (node (lf 32437539397651) (lf 8412634141899923931268) (lf 3359031) (lf 32437539397651)) (node (lf 30239724216359) (lf 1108007568553951430) (lf 1966232) (lf 30239724216359)) (node (lf 132504104607913) (lf 132506789404841) (lf 13423263798) (lf 132504104607913))) (node (node (lf 1433759) (lf 139101174472877) (lf 17114783927) (lf 17047535718)) (node (lf 14966595743) (lf 1044949476249731208) (lf 3408231) (lf 14966595743)) (node (lf 1333088032240467976) (lf 139103053717661) (lf 17046929436) (lf 1333088032240467976)) (node (lf 12282388643) (lf 59930565189677) (lf 125356808634426) (lf 12282388643)))) (node (node (node (lf 4630585349) (lf 1396146124410372118) (lf 1648378493627121710) (lf 15302418532)) (node (lf 117110136283283) (lf 140200551833775) (lf 1139544861982818492) (lf 117110136283283)) (node (lf 8338730055520019054755) (lf 13758931085) (lf 1638535) (lf 8338730055520019054755)) (node (lf 103915460059301) (lf 1603340847750594596) (lf 12886310956) (lf 103915460059301))) (node (node (lf 1237127) (lf 106115288703145) (lf 1085498367919390896) (lf 1736911)) (node (lf 7896026205551422750854) (lf 1630403) (lf 3326231) (lf 7896026205551422750854)) (node (lf 125906229469349) (lf 14698602707) (lf 12080840756) (lf 125906229469349)) (node (lf 1450033) (lf 1612349146650951718) (lf 12080242740) (lf 1450033))) (node (node (lf 95118293082253) (lf 33539064438813) (lf 1859795) (lf 2080980)) (node (lf 981886983952621714) (lf 7896134315035445444742) (lf 3350935) (lf 981886983952621714)) (node (lf 100617059377319) (lf 14832853203) (lf 94568469331996) (lf 100617059377319)) (node (lf 8855234388183685070992) (lf 128108474212521) (lf 14362787894) (lf 8855234388183685070992))) (node (node (lf 3288473609) (lf 9298010295745849426076) (lf 17114833147) (lf 3288473609)) (node (lf 14966841503) (lf 12175328519692063703106) (lf 3482023) (lf 14966841503)) (node (lf 128104447385737) (lf 140202699612375) (lf 102265856147496) (lf 128104447385737)) (node (lf 6863008549520194945170) (lf 139104127639781) (lf 17047175226) (lf 6863008549520194945170))))) (node (node (node (node (lf 1106053) (lf 1387141674136010772) (lf 132507057823917) (lf 1736896)) (node (lf 14026940553) (lf 106115691405487) (lf 17114816731) (lf 14026940553)) (node (lf 106113677893777) (lf 1925327) (lf 1245319) (lf 106113677893777)) (node (lf 8560118009301034123400) (lf 1859683) (lf 13892911144) (lf 8560118009301034123400))) (node (node (lf 10000375941) (lf 9076653869361651925158) (lf 140203907735727) (lf 2080963)) (node (lf 117110136316053) (lf 106115691421857) (lf 1148555359906676926) (lf 117110136316053)) (node (lf 55528088969221) (lf 1695943) (lf 15301640199) (lf 55528088969221)) (node (lf 4228259887) (lf 134705812644005) (lf 14228488236) (lf 4228259887))) (node (node (lf 92919001325701) (lf 833265998702641304) (lf 2056437) (lf 1966159)) (node (lf 720660063086346376) (lf 117111747322053) (lf 3522857) (lf 720660063086346376)) (node (lf 6641602578041397330052) (lf 1098999269653364932) (lf 1638552) (lf 6641602578041397330052)) (node (lf 132504104607919) (lf 9076843046387410583718) (lf 126455917625396) (lf 132504104607919))) (node (node (lf 647199) (lf 139101174472891) (lf 16980549845) (lf 2080982)) (node (lf 6936696433977169445004) (lf 128107132035271) (lf 3195211) (lf 6936696433977169445004)) (node (lf 127005875298467) (lf 14967070875) (lf 10469629980) (lf 127005875298467)) (node (lf 3691405347) (lf 1080992018976014504) (lf 17047142454) (lf 3691405347)))) (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 139104127590605) (lf 1966272)) (node (lf 1543675923) (lf 106115691372703) (lf 139104664527037) (lf 1543675923)) (node (lf 11208532131) (lf 1053962173398220994) (lf 12080701492) (lf 11208532131)) (node (lf 837765199746654370) (lf 15369789603) (lf 126455112319016) (lf 837765199746654370))) (node (node (lf 13221666949) (lf 9076653868811560468630) (lf 8855513644349823500462) (lf 1753288)) (node (lf 100615582834835) (lf 869299194305118368) (lf 3514795) (lf 100615582834835)) (node (lf 125905424130211) (lf 132505178579089) (lf 2064391) (lf 125905424130211)) (node (lf 12819243183) (lf 9003056068993060733092) (lf 16912842796) (lf 12819243183))) (node (node (lf 110512261177481) (lf 9224227824150620029082) (lf 2056439) (lf 2080847)) (node (lf 828750302635262088) (lf 125908377247941) (lf 3473717) (lf 828750302635262088)) (node (lf 8412526040113556504708) (lf 9003002017000365523092) (lf 1753240) (lf 8412526040113556504708)) (node (lf 132504104607917) (lf 128108608659657) (lf 102266795671606) (lf 132504104607917))) (node (node (lf 1433745) (lf 106115557138589) (lf 16443416757) (lf 17047519332)) (node (lf 10805829787) (lf 936859236700815496) (lf 3457381) (lf 10805829787)) (node (lf 8486322024707295297670) (lf 139103053766813) (lf 126454307012636) (lf 8486322024707295297670)) (node (lf 12148170915) (lf 16040943787) (lf 13893058618) (lf 12148170915)))) (node (node (node (lf 1597603) (lf 1499191) (lf 8855504637150434525356) (lf 1736899)) (node (lf 1220629) (lf 140200551866551) (lf 1139548161054572732) (lf 1220629)) (node (lf 11476983971) (lf 15906513101) (lf 1572871) (lf 11476983971)) (node (lf 59927477755949) (lf 8634112179769926238370) (lf 98967589650476) (lf 59927477755949))) (node (node (lf 319495) (lf 106115288719529) (lf 1085498367919587536) (lf 2064584)) (node (lf 118209782161559) (lf 565315) (lf 3211535) (lf 118209782161559)) (node (lf 99517413531813) (lf 14430150867) (lf 10470227996) (lf 99517413531813)) (node (lf 16040452267) (lf 1612349146651181126) (lf 12886376500) (lf 16040452267))) (node (node (lf 1155085) (lf 1548349) (lf 2056419) (lf 15436775526)) (node (lf 102815008792731) (lf 1630279) (lf 3408183) (lf 102815008792731)) (node (lf 56628540153895) (lf 1108007568553951382) (lf 2064536) (lf 56628540153895)) (node (lf 132503030800529) (lf 128108608430249) (lf 12214460470) (lf 132503030800529))) (node (node (lf 1695903) (lf 139101174472861) (lf 16577781975) (lf 2064624)) (node (lf 12819095707) (lf 647245) (lf 3457383) (lf 12819095707)) (node (lf 1333091880732491784) (lf 139103053652125) (lf 94569274638376) (lf 1333091880732491784)) (node (lf 12282388627) (lf 132507057873125) (lf 126456320278586) (lf 12282388627)))) (node (node (node (lf 2483200005) (lf 1396149973036613654) (lf 132507192090855) (lf 15436636262)) (node (lf 99516339658901) (lf 140200551833759) (lf 140203773386943) (lf 99516339658901)) (node (lf 1351717) (lf 15906611405) (lf 1695879) (lf 1351717)) (node (lf 103915460010125) (lf 1603336999258325028) (lf 13087637548) (lf 103915460010125))) (node (node (lf 1368199) (lf 106115288703129) (lf 1085498367650955440) (lf 1753167)) (node (lf 88520954929301) (lf 1728707) (lf 3490077) (lf 88520954929301)) (node (lf 125905424130181) (lf 14430134419) (lf 12215058486) (lf 125905424130181)) (node (lf 26941055115281) (lf 131407143297191) (lf 13893009460) (lf 26941055115281))) (node (node (lf 112710479126669) (lf 33538661785629) (lf 1859763) (lf 15302574180)) (node (lf 1286173) (lf 8486430125394151096454) (lf 3547567) (lf 1286173)) (node (lf 127005338443943) (lf 16846135515) (lf 100066027552796) (lf 127005338443943)) (node (lf 1466419) (lf 132506789159081) (lf 125356540198966) (lf 1466419))) (node (node (lf 9731940489) (lf 9298023808193998979228) (lf 16980599019) (lf 9731940489)) (node (lf 106113677910173) (lf 1679555) (lf 3252619) (lf 106113677910173)) (node (lf 6789194545579406164104) (lf 140202699612319) (lf 12886278184) (lf 6789194545579406164104)) (node (lf 1482805) (lf 130307900350637) (lf 1597632) (lf 1482805))))) (node (node (node (node (lf 1204357) (lf 134702859460773) (lf 139104396091597) (lf 1753280)) (node (lf 11879587985) (lf 106115691405471) (lf 17114816699) (lf 11879587985)) (node (lf 106113677861009) (lf 1794243) (lf 10470088732) (lf 106113677861009)) (node (lf 8560118009301034107016) (lf 6913040483) (lf 14228455464) (lf 8560118009301034107016))) (node (node (lf 11074117765) (lf 9076653869361651925142) (lf 140203773485287) (lf 1638479)) (node (lf 117110136283269) (lf 106115557171361) (lf 1148553160883421374) (lf 117110136283269)) (node (lf 55528894341157) (lf 1827023) (lf 15301927012) (lf 55528894341157)) (node (lf 7449485359) (lf 9003074085041039229124) (lf 14362705964) (lf 7449485359))) (node (node (lf 110511187370117) (lf 105016045559979) (lf 2007267) (lf 1966287)) (node (lf 828750302635278484) (lf 125907840344261) (lf 3457325) (lf 828750302635278484)) (node (lf 8412526040113757855906) (lf 990909030104334484) (lf 1245263) (lf 8412526040113757855906)) (node (lf 106114751766697) (lf 9076870068535266164902) (lf 16107601972) (lf 106114751766697))) (node (node (lf 647215) (lf 139100906021045) (lf 16980549813) (lf 126459138850916)) (node (lf 8117414157133615939732) (lf 128106595147913) (lf 3318163) (lf 8117414157133615939732)) (node (lf 127005875364007) (lf 9224371956933029675162) (lf 13892812828) (lf 127005875364007)) (node (lf 3691405331) (lf 16040960235) (lf 12886425658) (lf 3691405331)))) (node (node (node (lf 1335431) (lf 9002839869819446395028) (lf 139104127590573) (lf 2064576)) (node (lf 1812127763) (lf 140200686117047) (lf 139104127525053) (lf 1812127763)) (node (lf 11476967587) (lf 7315497029) (lf 12214255623) (lf 11476967587)) (node (lf 1053937981860438178) (lf 15772475619) (lf 16107503656) (lf 1053937981860438178))) (node (node (lf 13221798021) (lf 106115288719541) (lf 9372026984762365821102) (lf 15302459492)) (node (lf 118207768879251) (lf 869299194305052832) (lf 3547567) (lf 118207768879251)) (node (lf 99517413499043) (lf 132505178546321) (lf 2064519) (lf 99517413499043)) (node (lf 16040468655) (lf 9003074083391570215076) (lf 17047060524) (lf 16040468655))) (node (node (lf 110512261243017) (lf 9224227824150619963546) (lf 2023651) (lf 2080975)) (node (lf 1269787) (lf 125908377182341) (lf 3506485) (lf 1269787)) (node (lf 8412526040113757855876) (lf 1098999269653250196) (lf 15302066276) (lf 8412526040113757855876)) (node (lf 132503030833297) (lf 128108608659625) (lf 12886392886) (lf 132503030833297))) (node (node (lf 1302663) (lf 139101174472885) (lf 17114783975) (lf 16108011622)) (node (lf 10805829783) (lf 1044945627757707400) (lf 3539301) (lf 10805829783)) (node (lf 1384489) (lf 139103053717709) (lf 16107405340) (lf 1384489)) (node (lf 12148170899) (lf 9224444023324234498218) (lf 14228602938) (lf 12148170899)))) (node (node (node (lf 873787397950718084) (lf 1396149973036711974) (lf 9298226494919463764140) (lf 1753155)) (node (lf 99516071190675) (lf 140200551866543) (lf 1139548160517701820) (lf 99516071190675)) (node (lf 12013854883) (lf 14832738501) (lf 1572999) (lf 12013854883)) (node (lf 90673421238059478307602444) (lf 1876069) (lf 100067101294636) (lf 90673421238059478307602444))) (node (node (lf 581639) (lf 106115288719513) (lf 1085498367919587504) (lf 2080968)) (node (lf 6715326495144419672198) (lf 581699) (lf 3244303) (lf 6715326495144419672198)) (node (lf 95119098552453) (lf 14698586323) (lf 11275534376) (lf 95119098552453)) (node (lf 12819226791) (lf 1612349146651181094) (lf 13087703092) (lf 12819226791))) (node (node (lf 24740957921293) (lf 33539064504365) (lf 2056403) (lf 1966292)) (node (lf 837756402579759250) (lf 1468216364241534982) (lf 3473719) (lf 837756402579759250)) (node (lf 100616656707747) (lf 1108003719927611542) (lf 2080920) (lf 100616656707747)) (node (lf 132504104607889) (lf 132506789388489) (lf 13893025846) (lf 132504104607889))) (node (node (lf 927837191354318982) (lf 139100905971885) (lf 16577781943) (lf 2081008)) (node (lf 14966579355) (lf 745551) (lf 3539303) (lf 14966579355)) (node (lf 92919941079177) (lf 995415378645057692) (lf 98967321215016) (lf 92919941079177)) (node (lf 12550824099) (lf 139104396091627) (lf 16107651130) (lf 12550824099)))) (node (node (node (lf 10000343173) (lf 105015642841239) (lf 140203907735787) (lf 1966275)) (node (lf 117108525703317) (lf 7084410014100092207262) (lf 1148555360443678942) (lf 117108525703317)) (node (lf 29140078370853) (lf 647239) (lf 1736839) (lf 29140078370853)) (node (lf 130304812884133) (lf 1603340847750348836) (lf 13423181868) (lf 130304812884133))) (node (node (lf 1630343) (lf 101716973658265) (lf 1085497268139327664) (lf 15301640271)) (node (lf 84122774184073) (lf 1859779) (lf 3375401) (lf 84122774184073)) (node (lf 99517413499013) (lf 14698569875) (lf 12483493946) (lf 99517413499013)) (node (lf 106114751783085) (lf 9076870068535266394310) (lf 14228553780) (lf 106114751783085))) (node (node (lf 918828891648401540) (lf 106115557187765) (lf 1728691) (lf 15436791910)) (node (lf 1279055281468424212) (lf 8486466157489704943750) (lf 3195205) (lf 1279055281468424212)) (node (lf 127005875314855) (lf 14832853147) (lf 12886179868) (lf 127005875314855)) (node (lf 3691421747) (lf 1080992019110461608) (lf 126456051843126) (lf 3691421747))) (node (node (lf 10805715085) (lf 1564735) (lf 16980599003) (lf 10805715085)) (node (lf 106113677910169) (lf 1794253) (lf 3219847) (lf 106113677910169)) (node (lf 8560118009301034123428) (lf 140202699579551) (lf 13087604776) (lf 8560118009301034123428)) (node (lf 1387141674136125476) (lf 139104127639725) (lf 1638592) (lf 1387141674136125476))))) (node (node (node (node (lf 1335429) (lf 6936804533563976614036) (lf 139104396091565) (lf 15302393956)) (node (lf 14027202705) (lf 140200686117051) (lf 16846119099) (lf 14027202705)) (node (lf 864779649745649808) (lf 1925315) (lf 11275395112) (lf 864779649745649808)) (node (lf 129204227498147) (lf 15504023779) (lf 14362673192) (lf 129204227498147))) (node (node (lf 13221601413) (lf 9076626847213796245654) (lf 140203773485231) (lf 1695944)) (node (lf 1237015) (lf 7121298999747529801888) (lf 3195139) (lf 1237015)) (node (lf 95119098552483) (lf 1958095) (lf 15436144742) (lf 95119098552483)) (node (lf 11879702699) (lf 9003074085041039229092) (lf 125355869110316) (lf 11879702699))) (node (node (lf 92919001391241) (lf 7010609527555859234970) (lf 2007251) (lf 2064463)) (node (lf 828746454143238280) (lf 125908377215173) (lf 3375413) (lf 828746454143238280)) (node (lf 8412490009117514285188) (lf 1098999269653364884) (lf 1695896) (lf 8412490009117514285188)) (node (lf 132503030833321) (lf 9076870067985174806694) (lf 16912908340) (lf 132503030833321))) (node (node (lf 9961593105864873607174) (lf 139100906021037) (lf 16443547861) (lf 16107995236)) (node (lf 8117414157133615890572) (lf 128106595131529) (lf 3375461) (lf 8117414157133615890572)) (node (lf 6715398561535624495238) (lf 139103053766869) (lf 14228357148) (lf 6715398561535624495238)) (node (lf 12282405043) (lf 15906726115) (lf 13087752250) (lf 12282405043)))) (node (node (node (lf 1335443) (lf 9002857884217955877012) (lf 130307497500845) (lf 2080960)) (node (lf 10134659219) (lf 140200686117039) (lf 1139548161054703836) (lf 10134659219)) (node (lf 12013838499) (lf 14027432133) (lf 12214919222) (lf 12013838499)) (node (lf 1053944579064422562) (lf 15504007331) (lf 16912810024) (lf 1053944579064422562))) (node (node (lf 73735) (lf 101717107974313) (lf 132507192074449) (lf 15436677222)) (node (lf 100615985504407) (lf 869299194036617376) (lf 3211529) (lf 100615985504407)) (node (lf 125905692565667) (lf 1080978823360118984) (lf 2080775) (lf 125905692565667)) (node (lf 11745452199) (lf 9003074085041038983332) (lf 100067638165556) (lf 11745452199))) (node (node (lf 6198790635083801870468) (lf 9224218816401005428890) (lf 2023635) (lf 1753300)) (node (lf 32437673631771) (lf 7822338331541218279556) (lf 3522869) (lf 32437673631771)) (node (lf 1368103) (lf 122609976533143) (lf 15436284006) (lf 1368103)) (node (lf 106114751733905) (lf 132506789404873) (lf 13087719478) (lf 106114751733905))) (node (node (lf 1433735) (lf 106115557073053) (lf 17114783959) (lf 16913317990)) (node (lf 12819112095) (lf 1044949476249747592) (lf 3359079) (lf 12819112095)) (node (lf 1333091880732508196) (lf 121510330736797) (lf 16912711708) (lf 1333091880732508196)) (node (lf 12550856883) (lf 1941613) (lf 14362820666) (lf 12550856883)))) (node (node (node (lf 1409359877) (lf 1396149973036711958) (lf 1957999) (lf 1753283)) (node (lf 117108257235091) (lf 140200551866527) (lf 9335178535360133824700) (lf 117108257235091)) (node (lf 12013887651) (lf 15906480325) (lf 1597575) (lf 12013887651)) (node (lf 103915728511147) (lf 1603340847750594628) (lf 102266124582956) (lf 103915728511147))) (node (node (lf 1122439) (lf 101717107875993) (lf 8892402629997261095088) (lf 1736783)) (node (lf 7895918115861830975622) (lf 1614019) (lf 3293455) (lf 7895918115861830975622)) (node (lf 99517145063557) (lf 14295916691) (lf 11543969836) (lf 99517145063557)) (node (lf 16040452263) (lf 1612345298024710182) (lf 13423247412) (lf 16040452263))) (node (node (lf 24740957888517) (lf 33539064504349) (lf 2056371) (lf 2064596)) (node (lf 981871590655615122) (lf 127008023060679) (lf 3522871) (lf 981871590655615122)) (node (lf 127004935774371) (lf 14967087323) (lf 92369446043676) (lf 127004935774371)) (node (lf 7084346957107568115856) (lf 132506789388457) (lf 14228570166) (lf 7084346957107568115856))) (node (node (lf 1187857) (lf 7084401006900703232156) (lf 16577650871) (lf 2081020)) (node (lf 14966579351) (lf 876623) (lf 3309935) (lf 14966579351)) (node (lf 97318121824393) (lf 1135028616763637916) (lf 100066832859176) (lf 97318121824393)) (node (lf 12550824083) (lf 132507057873069) (lf 16912957498) (lf 12550824083)))) (node (node (node (lf 11074084997) (lf 105015642742935) (lf 140203907735783) (lf 2064451)) (node (lf 99516071190661) (lf 106115691421881) (lf 1148555360443678910) (lf 99516071190661)) (node (lf 55528357437477) (lf 909391) (lf 1753095) (lf 55528357437477)) (node (lf 6936768500368374268044) (lf 130307766132933) (lf 11543371820) (lf 6936768500368374268044))) (node (node (lf 1122313) (lf 106115288604825) (lf 811059) (lf 15302516836)) (node (lf 88520954929289) (lf 1613893) (lf 3408169) (lf 88520954929289)) (node (lf 125905692565637) (lf 121510330785941) (lf 1573016) (lf 125905692565637)) (node (lf 106114751783081) (lf 9076870068535266394278) (lf 14362771508) (lf 106114751783081))) (node (node (lf 918828892453707908) (lf 106115557187757) (lf 9224480056518695862450) (lf 1966294)) (node (lf 1279055281468424204) (lf 128106595147973) (lf 3211591) (lf 1279055281468424204)) (node (lf 100617059360931) (lf 14967070931) (lf 13087506460) (lf 100617059360931)) (node (lf 3959857203) (lf 1049465172316979368) (lf 16107618358) (lf 3959857203))) (node (node (lf 14026940557) (lf 34638576148527) (lf 16980598971) (lf 14026940557)) (node (lf 88521223381137) (lf 1925325) (lf 3416479) (lf 88521223381137)) (node (lf 8560081976655523119240) (lf 1004422578034032798) (lf 13423149096) (lf 8560081976655523119240)) (node (lf 1387141674136125460) (lf 139104396091621) (lf 1572943) (lf 1387141674136125460))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5225cc4d90971019e2728066800313f400044c389fa137225bc4db098512d627c84f280cf12dc0334419896a019a02bc25900ad034e20c80d2875f08dc373414d875e1cda075c2b7029901ce03980ea8d4f0af43534691847e1a4220cc1cb0e990d9619a836485ab0ae437742c184661b02159c31f0831010615982c0805f00bc02040a9806a0b52018c031015110861e88420835b0c9c0d6470988ce1c220a2c4630289135e23584d6859f0adc1674051806e0142027c037009d0cc61908330865f0c8419740b7807202da05cc039017102d601c80b482d300ec0b4442b864e10aa0b3c03b02cd05ae01d816a87030c941c042d1856e0b42216c32708590e4e15e839286ff0c941bf42dd85720b7216cc2b905b10b6e15c82da8e6306cc3984757851a0aba1dac3850769129e23982d70779000625380008d8f0214363411987160462345c0490d151d2e22b84a086b70d6c1ab84a08cfb17ac33e40d384c2034c3a54755822a117a3a9c2870945034e242828704c2070c29980d3048e092c22881f50e62127a126c41f0869091e1268457048d1d4609085a68e870774108435d86b60d74125468b865a1a2a39bc7370e851d3e13e82ac8e9b097c3a5c28705591d261e7841f08751d1e20e83f708711d1611f82b08dcf089411180af0dcd1d0e21d843d06360f94185435986b20d5c1a84741862a0c44174473f85160a2403a473d84c2156a39dc327064a17542c18641094609f41084739824a04742c44737856e0ae417444ff839e13fa14dc299053601d239ac0b30191129602380888947129422584a2875f0c9c190843a87530ebc22283a88e670f541d2467d8a2201d22f3c4850bce19f2398c3eb03191086220844502b610841df44fb809a060a258c4fb09611cbe202848e8d8708cc361472d838a0aa2395c239040d1ca619983488e330e140b7871907311c9e0ee821886cb0d9c1b246c5844e08940da86c48e4b0884112817508820832391c46b041a0d3622e8348868b0d14223834c840304840ee82008e4307240de8074898311e426086348e3f09b42b8c0a30415130623c85710cb112a625484c08e3b0574111471b87920e9a38cc4e9097d1c5e05983548e2b02cc11240bf817e05ea378c3db087915c623c86230c9a1bc423d8455088615c2389c155044509fe0a783b682a3054413f82148ac311542218560831f06bc089818e8e030e1c1e687008e1f02cc1134687870e11cc16b83cb078508460a98214840f081c2248210806700c4019821882df054c0b7414d8d0e124418a86f0828b0d9c3874007828a001c0a64711820a073c11f82ae8e1f0cd41a5470d84da1a6a385c26d09251c261c382c707960eaa383c46702760b341d54705815e01d2381c33506851c0609583a68383070403a46ff87e61bee1c483a48dbb02841a44685808a0b2417645718d0a15822b4c4790db903ce07985708acb0d3c17540f381e615a22b0c2c3068514ce0ea81c300e903ce2b2855f0a0a11bc2b3856d0aba15bc2b0853308c60ccc23c80f306fa0de437d83f5083a1a6c24f82a1051e10e437ec32d00e91bee231868506160c5c1a140f388f20ccc231846f0aca157c1a9849d094202b420e828701e61a141b2848f080a0c2a0d6c085035a01d237cc38507311bbe16e83d305b103ce07980d48d0f125424983f5080a1bba24cc68703f9125624a844309311bde0da818289770b1c1d244ab895612ea37ac47104491bce2e582550b290a5e14a829700e91b9630383ff0c150a1604e837108c60a0e1998346849f11fc242867681df0a0c14240eb81d6092c12780ef0dc91bc623d86ef88fa0c2a376c46306e209cc24946eb851e0a4403a46e98306042c0c246e782b201d2372c1b100e9083e199846f06a904b6096820e862f0c5c18a848e8dc705740c046e188ca09d410446df88f2123a36ec41f093d1b6e16b847306a91b6604b86d7866e0d2236ac467058e0eaa369c15503e2089a368c38507351b3e1468471093d1b3600a82b705720bb2365c68707350a1614280748d87056436182890d93114411446c783561b1607780748d870a2411046c1837e05640c146bf86420c8c17744c589f2131227fc1bf00e913a627f84e88d7b06140c1810b02951aee09482088d7307ac10446b7880e1242353c46708b20e2c35383488d6b11bc1a946b383da1ac604a820a8d5f0714099823902f51ab635681c5038e182a356c59903a216a2355c461081a1242354c097018d184e30980148d4f025c00a46a58bce144400a46a38b820f542e246a18146031a34fc23b047a15ea271c1d1087512ce07a80d685f3019c17c84b309fa138a34ec37109251a6e23c84908d330ccc1aa44d783da026410544ad895a135a34bc1530769133e25684ce8d2b0ccc1a84693812e0cdc1a3467f851a19fa348c1d101fa0aba347c3b5087e0862346c11d03f91a2e02c80888d1304940fe467f847e0a440e88075008e19fa280c12103f913be19e845e89a30e1408f815307320ed427381478a0213ba068c50109a1033e002800f028d015e07080dd00ae0344067800100ce129c27e84b28d0f132c275c4f909d507fe0ee81fe8d0b0d9c1b6830a8d0701a4035829c8d0309b4248467f83060614085816a899313fc264467d8902120c185467b87a205740c14307860e005233cc2c70685) (q (ReplayFast.packedGroup 6 0x8fc02380c08d931bf436447a588d61e92362c7a90d8915e61e685788d0f0f2c34346fb88ce1bea38bc4770e2d1c6e1c3871a8eb70e1c3ad42c588020b12373c7650dcd01b6034806c8f2f0f3c3cb479d87fe1e723acc4610eb11d961fe87648ec70fe43b146798b4219e216ac03d05a90b7601e82dc85b700f416d47b38c9a00243d947b9813e04dc10640b98f3e02e2028c08100a11ede16383488f6b0ff424847b38c9a004c00884e48d63057423a87048503073c35841ef850207bc11146fb858e0f6437d4705879a1c123d8c3f909210b6601e82d88e5b09c439647a785fe1e9a3d7c49f093a03e41bf47ad866e1eac22e820c8f5704a409b82ba85a30d241a3831505a11ea601c803b044d05f60be801f03051c4e0f887128d7707ac35d47a786120dd23d2c3470686026415b47a3851e1df6211849e8dfb0c9c192849c8d9301d437582af01e2128235cc04d03091ac602581848d230e3420d83c68cfb07c40b182268bdf031400e80c88bd307c415c45e7800a003c0a44579870e04ec09582b90785088636482208a23103434d44bf88d204c435c44af83da08ec358424d80260044004830b03f21d42020c5eb0a22179402085f7098217d42fc81d10bd214f42f783db049a01cc388869108de127c211867c845308fc0e781bf0e7e01d40578228849b09343a4841f06260cb42f3430d88da1e8a020c53d0af201042f4407788ea12ba020c5e50bd614442fa85f90bee15a42f98385008201da128c41d0d9d01de23c81210bda17bc231877d066611bc365849f083a0942020c385024217ac288827d0dd60a3403b81d5020a172c0ee8153042212fc26984e907321b4418680408ad311e43c8846d0ad214cc14786fc8efb094c12d877d0b2d1e8e214828f093d1b8e11b86e28f4308dc05780c88f3f032c07680c68d970d1c1a18093057e1b2c101479d87921e6e1c3879988c20e9224bc12107390dce1b98405092d1e5608187948f2f106c1c684a68f2b03ec03a45e788da179c375849e8d0f0e1c3438773094d1dee230877a8dfb1d243c886fc8e8b04043a2477d88c61df205ac28d08e20aac15480b503591e4e16b81e28977119c25d4791883e11b424e80f9093d1e3e15f83428f1b03440a38219076e029c16983548f1702741a2474b889e0d2205ac0ed01e202d20c0c01d0052060205ac74b0449023e1aa835101ee023c05a46e182661b823c4c33306851e1e1c6845e804302841a48021018d1e161b383468f070b2436e478182421be2280c1dd0a011dfe23e83670925188631085968efb1df431083fd04a11df6248849508f609462f5836704a11dee1ff849101d6114c1d24705870e0f0a30ec4c10ed509461b6861c81af0944124826101ad07060e981c0898700ac16844bf82e212f425f80d1099208540fe827d04a60ab2221c5b5062a110a257c2350e7e088c11281650e09078e23b80b30d3100060f181e50001010600c802f0082130c257477988ce0b1c1d58611888a18423bbc41707651dd60e5826f05591dce0db8166867b0cf40f6845e82a307840a8477188ea0e3c0b183be8deb0784108450d851a1bd2019c0330a191dbe136870b092a10141fa847d09b91c2e232870a8edb0e2c1d6463988d219a2311c6490026002400885408b3718e42cd454788fa11ec2a380090c451dae23083ff091d1da623d847d0cfd1b063b186c08ecf19fc202860a8ecb101c20887608ec70ffc20587618c8a004c004801100291b06333863f080a004c00486c08ebf17141ff85c08ebb11ec23e851a8afb15f42cc46238a8e11ec23e86228ea30aec15e845e89bb160c26e413d827a081a26ec0090026004426e473384e21d42162c2c50e651d6e16283cb07491d6623d83f9092d166e004859a8ea30ac4155828b0e4119fe300867e823b04743a845bb896a132a28dc5bb0a351d3608f83988e6f175400980090022157a377c153070a0eda30ec0090c3906561388407092901560dd805503291b9e2d085a9080a19e600486788d83004427946a58b76125424983f5080a11f428dc0130022002428d467f80260044004851c8afb124c23e849508220ff4300867f002615f2310c5eb0c4219fe249849508f611f420880088cf3004400984da8c47004c00885028c43124c24a847b08fa104430ec01300221a922cdc0130b35110e2218455068d186e0e2823f054d186626484d28c2f012419680888c27119c33c461188b20d222fdc4850491173e23383ac8b6b110c22a8348878b112422e834a87830f0422683c48b37004428b457d80221472039c28f0cfd01b60368072802b14a400a45418a5a173a281c5030a81157e28785b48a3b14542cd451b8a1615f228bc51d0c251416290855e89fb149c27e44f98a0a13e2279c52509e5139629884e489bb141c26e44db8a12136a26cc51909b10d9623e836485ab0c8c16a430b8a360c2a15cc03d05710b7619182dc85b30c8c16c42db86460b6a054c31d056a02a2185c5170615004e009830a80130024185401180220c2a00ac61d0029173e31080148a83150400a45b58b9e00522cdc5fb002915f62da80148abf185c00a44fd8c36005227cc55f002913ce30c801489cb188c00a44dd8afa005226dc59b002913663088014860b0c1400a42b98572005215dc2bb00290bee17d8014856f0adc00a42bd857a) (ReplayFast.packedGroup 6 0xb415b481b880a1f2a30cc5010c321d0a40cc0a10029205e24984050a8d2056026804305a108be117871c8ea3002400987509027118423285c08f2b11d43ca473788ce1cda0c0c4750301201e23c86ec8a23118428847db88de1f6a3f6c46b100d1e56119879486d3118c1b4430d88ce0c3239bc4750e6d1f6619987d883030f340c047d188ea1f420bec45102f9012e02587ec8fbf11843ef47c988f2124a3d4c1050f51144613885108e73118439c476788de1d9a35dc26d0d7505ce13481728f83101c3e0470f87fe1f22089c1af02250f9e23b870e87270f9c1c94645802200243224811808e032a13fc2d304fd203e0988141002920361c2874c8e3b11d438e480b826e04a400a480983da136a310c49308fe188224ac40509290b3e3b582cf0f391ede33183330f6e18d2403c0a30d66081c105845d03d61ee43c184e4900b027c0a08206861b0b1c384830d06911ef625d87bd10070284353480183da0254106473987121ce23c2c463066a1e123d6c46b0f591ffe02180c68fe7025c3f947fd872210ca3fdc6d10c111f9e1428604886707d43f340878866021c21a47f986ce0b2a09ec09f027913be0fb84ee876b054c1da47f7805a0bb23e9c3c3077a042c3b943a1874212423dcc7d305a10b9617282da8607079c11b83030fee1ee2181c04d008600dc051846b041a04a409c830305a11ee6051846b018e08343dc803902521eac15b83488fef025405580c68feb1aa405082b88fe7028428e46e382ba11d41e685790dc51fc602682c707b20bb23f6c3db0fd91fbe1c483ec8fdb0cb4177462786ce189a3f5c605010311dc05980c7018a020425847e987aa1ef23f3c47f08c6117a3f2c4670f6d1f8e22e87178bd21c5a2b8c46b0ae1073623f81cc89c700dc27147e1880a146a3efc3ff07aa0e9a167c315059d19f623a867c859f1e741ff82cf005a1c6a3eec47f09211e1e23d87868fb71c443e7c7cf09411f6605981e300420ae23ebc36d0a051aae13886aa8a07002400985028e0b120424180128dbb119c36e4181846e05740c087050bd2089a3eac23702ba088236ec2cd0db91d2619687488fa3057411447cf86fa01d23e2c1d508791e560ae8229030504fe166813f0b9d1dee08280fd00e91d9e24183790939021e04383308a0700442814753818a032c058804700e91a2e0048011002613ca0e6c267092103fe0e680ff0d151cfe21980870869138e02480748303010c11b815d0442089c0be818109c6030239dc37909410b561e382d5077d02d623c80b48e730fe41d6417d88b605741e1817d0bd11cde1e683870e0e117c0ae85e90e091cce16583aa89ef0ccc27b472186da1c561b387b28dfb0cec22f45e983e617a2375c0090022004c28246c78012050a165c2cd05961b1618586bf8022004c15b464d8022004c00484fc8c930e2c22f414d83aa0cb40a6464580261362320c60b07ea1d9a05ac0b50d9d18fe20f83be8c4f0db433f4613814e1a6208ec739023a15ca27fc3330c2500fe01f84fe8bbb00fc2ee4601807e1f42114c03f0451093601f824c8bd700fc3ca4569807e15a22eac03f0ef501de01f8076838300fc0e045a1807e1cca004c03f0011004601f80108adf00fc3904013807e004a299c03f0e7d138e01f86c6853700fc14d4297807e0a5a261c03f0dd5034e01f80d2875f00fc1d744b1807e1b1220cc03f0a6503ae01f80ea81df00fc0774073807e01ca03ac03f00e900ae1a1802b068d0da61a18347062e130a1b0c083010e060a193c36108bd0c8e184836706450c9616383448647195c2b7836f06d2188a190c23b0ae10c36098814106070cdc15d41138226059a180c4770e2900be01784b1083104d609a8023034105ce099872a807f1804324864d064200fc193864508720c9425186fd0542110434d403f8c8a00fc0b983d50c4d05ce30084e307de0c0418186490dce0c340b9864c861b18fc08f816d0c9a1bf42368641061a1f1437c430d8baa1d4c39d81e10bd505ce19283270e6d00fe27186450f9e180431f83ef06420c9c21d81b90396168408f830d0c821be427684b702e600fc35f430d82da0c8c193830d0c991f3e18087630c911f3609081708e6f0a34251458381160862271c5830c8a0c8419384e28dfb11e437e405d80ba132a271c73709c6180235fc6bf0c4d1d4e19283270ea51cde1ed86268de7048424c87808d7708e423286ba8d3b13a43c045fb88c61a722eec3fb081e004a27bc2c306de0d0a1f9c4910636124a1b5c36706da1cda18cc2870bf5009e3e7802686270b341e240e5890a1e8a02dc43b062610d2013c3f3004e06542f0402787e6143c2ea80270f9a039c072805b0bc6034c2f085cb0bc616541f9849509ee130430e83ef0e6e0dac24985db06c616bc22081250de6077c24e81fd083e132c2ee805d89d61be2013c7cd07e6039c01383190fa9009e1f980e700ba009c3eac3450bad13de1fa849480cf019c27b47d3805a0d223e8c2b10556075437547cf820214ea3e6c5d7013a14ea1f9c5e106e2175a1b9c3f3074d0dae232870b09220dcc1b587cb87ea1cda186c46d07820ef4229838f0d9e0c340b347c988020fcc31147c7846a08923e2c4ad09d91f0e1c28153040216ec1db47c188120fdc31147bf88ce18441d247bd89760b1c30847bb8982118c1b3848e8f53))) (q (ReplayFast.packedGroup 6 0x14a0c0c18100a50b5616a805289671a4402944a78af2014a23ac4a700a511ce343805288db1e5c029444b8e36014a214c79d00a510963c88052884315a4029407780ee014a20fc75b00a5106e3b880528813108402943f78e02014a1f0c70900a50f7e36d805282c30584029416582ca014a0adc15b00a50eee1dd805282af055c029416382c6014a16bc2d700a50f76214805287a7109402943d18836014a1c7c38f00a505760ae8052879f11b402943cd88e6014a039c3b100e50f2e1e8805287930f3402943c787a6014a1e1c3b107bd0f0623a8052877f0f2c02943bd879e014a0b4c3b102d105ae1d8816a871b0f1c02943878782014a1b1c3bf00a50c661e1805285bb0ef402942db883e014a123c38d00a506561c3805282ff0ec416e406f87620f7202ec3b105b500f633d805280770f24029403987620f8201bc287090a0d32001c0030a5900360ee8689024a0172001c529000600dc23d83f50076123a005c4650d01000e01b847b061205fc037803d001a000c01c800b0f4e145429484e508c60fd420e80df0406062c1f6844d0d321eba01bc00d0016000c01b81950a2d082e232870c832b0d9c1234037806e14c201dc0030016003418c40378a52003400580030a3a1dac23c8003001a1c2c0ca814b0076141c01b85188077082c23c870b0a1607743b58525032a1424001800b001a05fc27c825b0d12132c275812500760fbc36f831988c6145a01dc20b03ba00f401d86f30732149c1c1846d063105fe0068003001614b428a84e5100e145a01bc03b006e0f6c0e8817e8633107c1e3430b8896110435b424786da0c2a105c20b0a42003400580030a2e00f401c86988417143c23b8520839308fc131881f0556073c077418d890a127c250818d0e62092412381f70965063600781f50966092a07ac04d01661cd4361877a81c311c423c828d0941037e13887b4819b0134065407d809a08fc0c2406d85620aac0e480ee80a719b410585c30c9a19942c581210c12149c03685f303be01f42b582570cde07f426684ab0a9e197431786530ce21304237833308c61e8c3a287830ef60754196861700a6037c07080cd012620841a3834906da1afc3a3805e80fb19bc304865304e60dc420485fa80db153c304806d0a4e0404069867080db182403682630cdd01b6304852700da075433880f509f901b633886650c9a0e5430484fd050e0ab4242820b0a4e112422080f50632092c03687a3093e128403e83eb06c612cc1bf800f0bce06341fb81a089fb1214329866f09260fcc27e849081eb1214224844101e91ef611f881e8f170d9c37346658cca153a3a2c46f09861f3a332c6650c120744337823f098219c42938073055e1dec211834d0cb9066e1398744804b066c012814a8ccb0f6c317464d8cca153c329862f07aa149c163866f07fe1ef2105c20b0c11085e13e8216892b0f5425d420b841608ec2a74409892a1022105c20b04da19ba27ec36707ea1932204c47d08f619321a6c46f093d082e329846b069a07ac204820a869b135c235852709fa0294103820b103a0d323b6c2b105560a2c01f473b87de0afc1ce44098146153a1fbc46f07ee102439d864c8bbb17743b6436f86de0b0c3c547f5809a08dc23b80b303c61b4c3fa80c686730ce41a883790c1d20ae1e8817d0e390cee19d80ad06a910061468400903f0ac4154810501dd1f7608282b08063086410a80e900611f5e3cd81fc8d7f0b2416186be8efb200c1ec87f10e0e04ac15c4007800e042c16a467f8616004c0048011056e0aec1a1463f889e1de22eac3d50ba903d614b877d094203d4125412d83d604b213dc32d087509160ce84928407098c3ee419d86ce1f5a0ccc1df024a09540fe4149848a06c40c54111805220ac101863f04f620c40038149033a183c08881990c16183426087bb0dbe0db440f867e84f720ac4168111024e080c417827b04ee183c302833308de10ca101c2030c7f118c3064203905620c410180070c16183426086b6840714fc41585b31062181c30580290126046c04b809d0a3a157408581270222166412d8203099613ac30788350c120f4431f48358df20fbc30688338982124231fc46d0c7d20c62fe853f058e20c430580290a2a1a9c25d83ff0c1920c630583d50bf920b6014882d0a3920be04e853e905b025c29f482b814614fa414c2fd0612104a413c47f0925209617e8309082902e605c80c68283181c2cc811f0af504c60a08131057502de07680b68ff71fec30348238216043c11147658ef6183a159c1e7045a088a033c31f00ce0aca0e6c267039a124c1b387648a37107428d482186f20d921d2c2cb07491dae23c876a903f10741f646e78eca1b9c1fa85a890270ce41bc83528c73204c31c85c68efb01d414b877c8de30cb4378479b83ba077c2e546c18ec61b041fa8666862f0c5c205879a86b7127c249835b07e612441f2877888570fac0d9842a8f970fcc3e584908ef30c2c00887508c2b11e424285f68a3f03d41b1837e85f318ec17c44b386c612ca17cc6150a3e0be2362c3ff092110060f3823106010ba615f82d305d500ae015834305861b12027c2c705da0ba4041804f003e00743bc43a588020e92168c33705a11e9601587a48133029404c801486e70e241b94803858e0f6436a88030ef1057e0af8220903b) (q (ReplayFast.packedGroup 6 0x7cc0f884fd0cba02ec065802909b102ee05980bb0692193a323c23702f602fc02386cc81eb18c407a865e8c87159c308463d866e0aea13bc19104ed182639d848e82af0e3c0ab85628adf0d242b3c097103114862318492886f06fc2f7435d84c6209c101835d0d810996132826d0bc90c563748314831b08cc0ae818c877707b437e42f58bde032a12fc4c104be124212ac4670f6d090e1dd843684170f6436a40d38e6a02cc06984b0812b0254055860881ff11a411e82f481cb0fbc32a8659072a195c260852102da18942de85d704a6124422080e50bda180c12b82550f46159c2d1856f03961dd42d0820b0986090c39f80ff0785039612984910882180c07282870396082c24f45218c4a16f42eb86590766186420b827d069a193a0c0c1810156148231dc23b0c6f12fc23486b3100a145a312c5490cb2189403886030bde195432b8603047609b42d046258caa195c301823b083209b438645ff84ea1a6a2ddc465106516e632b84070ca90f8e16b83e28ac30f3416b83588417194420b83b509ea12b413885490cb2082c21185bd0bde1d3c3a1454788d209b42a2c4c10d89147e02485330601062603a818907d90dce23383730e6512ee1fa8720874b079c1e0845e80cb0f34199806486a309b4395412d814604b205cc46308f2124c06f836a80c30a0c34980b8805f0184017405780c2015a007c005001e050a193c5330f8d0c762a3819d0ac10c3e00986c685f3147c35f42f786be0c9a17ac13910010186030864685e70d5c1af834285db0efc0ca84ba80cb0b5c1a8406180c217fa031c2ef05da0c3c0044061863a16e4136846505ee0bd4179806500c601842a282f90c6e028c340823b095e0ccc1038349021e197217ec2fd074902fe11f80be807b08fc01e40e5850e039228fc2350dc512161ed874484c308fc38d424b820a1a1a07ac23501e9000e119800281a701ac336403781a615bc1d884850f46114413081030496108c01b851e863b189418e85ba8ba70fe425d441f88c2102c20f45bb8bfe192c21086428b3f098c0e886708ac70f3416b8318876714042dd83b4863b189431b831d070a18f41c186430e2a125218ec5ff0c8e0ecc31e831d0c86192c31b84f5099e130437684630ac6151431d846f0f4617bc33781d50d92174c0ee85810b3e09c435b458184b61a221d9c64307661cdc2c0474583a213ea39bc3d70a8a18dc09d862487670c7427a84ad0a8a0ecc38ac3ff0c8d0ece31b863b06661b7418f805d03c6174c0ee81530432029c34c846f0c950c7e1ea853109750c7618e831f0765097e1f9849307fa1c52036c25f00d91c961ea82c7092a0bb402787bf003a14c616385308a5b11043a540bf8bde056405f86c2807b14b401e46b98f4619ba047c3cd05ae023a18ac1b702d507be1ed86b8831b0f040f740e581ca0c540c6471f87aa1b5238ec1eb025208e4106471b820a2042386c5a105520414261460983ce08c436187a90bde14cc39280c089cb0f1c02684e4862b15bc06942f1862a0c44178413b858e119c02686090fe204ac09d817f0a9e0ccc04b834889f708fc27d4709832a117a380c65d06911b8e371844b81fa106219dc2d70675067e1ff844a831f0ff40c7819e873b1e3c1ce46fb88720b8c21a43af88f6091c1e883ec867f0fe437d4229847e1174227833f0452032c0238533075d08a6227845d0bde041414483ae82ab08fc0aa871304520a2429986e90bde01ec04184a4853b0e3c1e081f108bd0a6e3fa805d03c50a5e0ef825703f906ae24f849d086a1cfc07c829703560a6c14e424b81de092a371c6bf05520a242f746db84c619c2296c52d008e14ca366c533055d1b2611a87568d7f08d415582b103aa14ca358c46107f21b7a353c4610f61149e0578220835308dc29341a3815e01d2042c0a3050501e615581a901da021403a402f82a6077410c874301d205bc3e681a300f200ba036c06d0c9a03f42b44691813e12bc00a4687839e1292340c46304761c7a33ec333079a117a190c46b064119ee1b683670ec1000e001876c8393000c0e440f5800603d2036c00300d919c600187bc8cdf000c3a2466d80061d92098c0030261199600186be8cbb000c40e465380061df2326c003103d18be00187508c13000c401460180061e92186c003061917ce00187ac816b000c05a4509800614222f7c0030ef517ae00187528b87000c3ed44e5800613920c0c003030100fe001803e8b43000c3004229800608a22c5c0030f5515e600186c88adf000c2f544218006108203bc00300ed070600181c08ad7000c2d04569800615ba15bc003056d0af600182bc860b000c182454f80061b32183c003060d0aee00182ba85f7000c17d4533800614ca14dc00305350a5e00182968987000c26140d38006034a1d7c003075d06b600181ac8833000c20c40ef800603ba298c0030d4d01ce001807280eb000c03a442b8fc602cc11a85ee804f17342ad80270bbd0ec6211828f0945014e1d8842a800f001c029452d9056014a294c3b10ff50c5e18b805287270ec41c9422f845e014a293c71d00a514963588052861b0c3402942cf859e014a172c3b105c9148637180528a331f4c02945158f26014a287c67d00a5142e3c380528a131f44029417d82fa014a283c74900a513f63ea805289f31cdc02944e58f2a) (ReplayFast.packedGroup 6 0x1544119828d0e2602d4138826d08f2118c0e8812b0f460f6c3ab819d0af20a04021814b00520d1a03bc46300ed0a2e23285fe818f0b6c3b38479077a11b406384050a050986235867c84a311ec18e40f786660cdc31e82d9094e03da124c40300f9085629c84c303aa0cb414385b1051a16bc0f08291051e09f4271821509a6135427484b50492126c21c843b07de1a8c1ed83850aea0e5c17486ee8493130c0ea832d04921704351843d07fe171a124c27d0b66130c143828d03aa16c42d7850703c20e142e38479042a135425a85bd0b7e11bc34a849d05a61dda10ac2150422053c2428574846f118c1b686de845f19a42e0863903d20d72114c247079a0fd41f2838d07c60d8a113c47b07ca0fac248844904910886230826d047612bc25f880f0d22081a0e4c42908c218743fc81c8843f04bc03e421d8fca0c9422e8337066a0c6c317420b8026002400882b883fb0e3c15e41e586620d84035808302d71ba40b541cb8166110422482350f8e143406980490a65072626082ce838f15ac03e41b585fe0c240ad86b104e60dd20d7c1cb00f906ae1fa87e083530db43974119847e04642f7828f037e0aa20cdc731031606bc1b1417d84e201f208cc2ab05620a4401f41118b1e161c29a8557050a1612063c425079e0b6c21a8419035503162fe81a9058e0314233860b07aa1bfc1d4862702220d2a062c48d023101460628051018d04662fe84ff0c0900e60f38459089e0ccc19b833502620e9c1d682cb058e0b3418382d90072058c0be811882f315ec00385cc806f00dc0cd817883530ccc302419b84e6118c1b8882f033505e601b81790bfa201c31a4179806e118c1b881790bf611ec23e867e834713fc2a5419b850618120bcc03706de118c27b854a806f180c03e865502f2195413986290baa194431285bd006e068c0cd8584806f049437c84ed099e19640cc80370bd9068e32a82730c521754328854905f203920cdc1d1033615220bcc629084219620adc47b0d4d05660ad817a80fb16742d2807d0b450476229824709220fcc2094089886e072203ec179066601f42ac81a9023a116c22880890b26095c2d58597086607dc26d87830a6d04762ac807d0b3204742cb82570b5605642c9411d8352068c08e41a988c616aa0d1c47f0b55047603e82530b560474413417982f214da03ec07d0b45055e0ad84fa80fb167403e8593011216640ab83210a6d055e2c9859904da16aa060c5610181022622e80e1011104a611d80a300920bd2070c46b059202941a4407d8b5216b42d584790b3a055c2d3859901c21654210807d0f7604a420e818d0ae6186413e834d0b49063635683db086901f62d6859d02ae169c2d5859908420e142318479024e03842ca81dd07de1b9c24686f3066a15cc1a182bf072e13b426781fd023601f20abc5ab02ae16a203ec5990b521ab41ed807d0a6d03061e680c08303028c11e80cc82fb0fac1c641798b4a0a142d54177871607d422f408983d6202200dc10503aa022200bc017003605c20bac1e50b0503d626080f480f301e415440ed81da01d20acc6810a6d038607085ac82af118c30e83d5058e0db41b386ff0cf10556231826306b503862d485a301c216aa095c48104a103862cc847901c21b3c20e812906f21692094c4630dce19e41b6848e824f1f2408ec78b0921042e1e3815681ef0e2c10540f588c21c22060c33305ae0f7c34a80f7070102fe0a98726816f03e401e4095872a0474017408186ce11f419a836880ef0d9c38140478166078c23b833300ba00841a985e906020f9c06981b501f2138a021c45d089e0cdc19980b70449007e0e381ee800f001c11b847701661b4c001801f0086147405086028087001c00f8003012e180a00fc23708ee02cc3698003003e14740f98080803f02cc11b87fe800f1814001c007009a011c05e8003003e04ac0bc8155089e11043dc8628803f000c0038047016602ac00f8504800f08dc04a82c10bde02fc00380430a2e02ac0644043812a0b0400180290085001e003829b00ee18aa05fc003046e042c374803f01770a2c2934077800e0a6c0bf8077058217bc11b86850f42153c01f86e8812b02541ed80f4812b025431440778156025c03b4095800e01740f1862a80ef08dc36185ef0181011e001823702ea011c2998220800708dc03b80950192000c03b8237008e05dc36640958006056404a400380ee000c11b8647007e0a842934095815e087c388807480ef10dc05f40438bde08dc13081a3018900f61ab837e804b195c0508540800f08dc272815d0a12001c0bd8043008e01dc0f981f109b1001e2848237000e011c0bc817d00ed001e284803d02ba0f0411b80bb00d6001c0f3822f012a04a409b83e7051a0872003c0bb020a01ac0c08509007a06340ae83c1046e00940d483e7051a089c093838f000e10b41f283e90c9e08a4065809d04f2000a114c3c108c6142c114848e844f057411b802507ce06a414683c1044e02ac05d810500d6142401e821d0052032a10ec307057a10b416a40258176041411b845d004a02cc06080290e2d00960f881f308b602ec082806b0a1200f40ae83c1046e0b54012828d043a10b40608029060d00960f981f1017604140c08509007a139411b82a7004a1294065802905f60cba05dc4e5046e01dc299844908ba)))) (q (q (ReplayFast.packedGroup 6 0x195400a80e103f1008e30580030aa1007630582390bea02a42b6825304b202f403e86ad0ce607b40f581730266005400e8023026a063c35740bd815215b412c825700fa171437086728173023432f40a98aa202a411f860a815302a404e86548153182c08080cd0c61026635d826d09ae02644058350811713043554089847e01c407e85ea80e7022436d401b8a7617642eb85d10666035c00d85e080df0f6409d401b803615dc05485d90ba214ec2ef85e3098217341ed846f00e61e8c2e1401b8152175c2ec83330ba214ec00d85e108c60a142ad806f0bb60e14090808b0d96094c12d82570c41022e2ec85d70ba2006c2f0836b06ce11ec2ef85e30b9a11bc0a686b880df00cc27f85d306d5006e0b680a90bae176419985d10a7607ec05e801b0abe02b404b80c30d521f94120806f054a17842318785103603ac1a4401b8bb203042e8801b07aa177a00dc5d1017a02e417182df02da02a403785d70bb214ec06282ff0b9a17842f184c101161ae4142805f003503162eb80c506d6178205cc0a90ba2175c2ec853b0d2a037415f82c70bb60e14090839b09da133c2f085e301720de41c8866481bb176429d85d70d3202c40b680a90666174417580dd0fca18441a285b500de0d64188832d085e10c40c4801281bb176429d85d70d3202c434a80a902da0ccc2e8809d018a0d6418883410702004c1bb87050722117c087873900de0cb435c85cc818b175c2ec80c50f1102f62ec80bd018311bc2f140bd8ba20b9c05482e50bae1764199853b0d3202f406283488153175c2ec83330ba214ec16b83cd07be0cec05880d70abe07f405480bd09c605842b1838d05ce0f74060834481af1e0c062c4630bc102a629d85d90ba20f3419d81fd01520ef42ef40b986660a14219855b052e172a054c53b0bb2175c2e8833307be02c41e682d705de0b7418c81b700ea0cb42ef408d879a0cec16b804d078e042c342854e811709c405c407f856e0d2203dc23b0c6e12bc25f8233059a0ada033c55d0fce180a027c23b04d204f409684af0a8100be0dd8066805700ac017403388ce11643c18530805f119c2e7813f025e18f42b7402b87f6103c3b0401782a60ed409084f5099e12b425b801704010006015816d000205fc302864f0c56198432f8663098200bc2df803304a60ecc32d83ff0e4900ce231865f0922175409383ef09a2196a017c23b04da068c2d04001805600041ca802f0c7200c419986dd0066171c2db85c50ebe0c7a019c0a3009e1f9431940318c4a16f2017c0010056054c0b681fb005e13d434b83b907060b4c05484e1097200c430186290cb2195c32a87df08de14443b58461036a0b141ac830e8063014c0188633042219dc339846f092a0d6438740318666119c0ee839502a60a1401980f3098e133406884ab04321d0c01880a704fa022c046835501ba1144237825706ba17e2029c3950bfa183430586e5092900be0ee8395099e12b410c80a7005e0ccc36e8053006617f430586e5063d014e19986dd08ce18cc33b8673058e14c435a80c5092900ce23384c1033a12440ad849307fe19ea017c6030cae19540ce84610a89000610980010ca218942de83b501ca1a742784001805600bc05380b1015a014c01a82b505a602a426f800109a6135426484b50d2e0ed421f862d0c0e19ac334866708de118c26086b90f46106434a81050c2e01ec03f812906f215942e086c1033a03aa000c1530432086c347872703c2000413e84f509e200cc25b84e9024605c400c86d080a7054c1dc84f5095a12dc10c821b0e4e083c0ed81e104fa11bc30a80530b661834235826506b5014e30a846f09420de424f817501ae055402981b30c66171c09486b882eb17dc34085b08067181c11785f0805f0ccc015815302ea0ee427a84f1095a12dc274820f08de1ad41be837906aa017401786070cd2199c360846309820a1435c8419046e12443c181050c2e09c402f402f80ba094413a802f0b8e171410a84c10356127c11b851a805f084c0ee8033005d09d6289802f0b6509461c2805d08d6028c1a482bf05c21b441cb86a1023e0fbc11d807d05161832107c66b0c1e14bc33b802f0b9208ec13687ec805f054c3e18121002f005c01741758666054c16980a906aa083c270845108de12e43358677076a1a0427a85c9099e12b40ee820102ea00c2107c603041e183a122c5dd00f908ce233823b01461c8c098834884430ccc3f242118cc218cc27f8656834711e42f780fd07621e8c01e84410f91067612982710d1a01f2027c625009e088430540c585e61c3a027c4c107fe151c06284908057154c0a9816d0056135425a83b50772153416985490a8615441ea804e8057068c29c815303ba0864053821104fa152c2a485430aa213042aa846f0666204c231849f083a067401541a38a7e154c095c1a302560d9c2a4412b82561c2a0d1c12b08ca09b41f9850303461242095c54304a21522063c27101be091205ac27500f9010e2a4854300861534163855107aa02d2021c5430256010c2318251091d010e02185350a8614fc1f7823304a609b413185390a7a077c379854b0aa2031c2aa42338256118c40b8550825714fc095819c83470fd42a8412b8aa204ac2aa414b88c61242021c0430a860cfc0ce81a2816b118c30e86ff0339010e2aa85430a7e) (q (ReplayFast.packedGroup 6 0x4c0fe82dd071a0f2c0b3402d843a1304111827104b208bc116841904aa01d4146802d010604b4314408388c609ec24883f5049900b6111821d098209c412c841904aa01d4146822d045e00640be826d053e0a8c01683cb030a0dfc0418463066609340e381a70a15020e146859b07ea068421c834f010603242a4428d880a0cac21c4185843a1304111827104b2106412a8075025a021c00c835706be091426083690c9d00b610e84c1044609c4151829f04da05f412c841904aa01d40968087045a08bc00c843500b610ec1fa848b010609341af824505b20e1c1458167025e06140168029019605142a4428b871e1d5213dc4630efd07261b686448357118c352836d06ce1d740d58490810f13040e483ff007608041e8808681c7118c1b386090289036611f81010561030607180c10bce03620d3c117018904b61de827a81bb1834305860308c60374260848f0c8208741118019048a181206ec60308c6182c0b6836d06ce189c3b48641038e0f4424880dd077a17f206ec73f086a04b40d380dc8507023414142878242126424b4285843e09c206fc57d01be1242140c7290c0909de114827081b7036c13b410781b6041a079c0db06e902f606d80bc80bf036c02f40d581b60352071c0e301e503ee07d80f280b301640794103820603ca080c10101e509e61b880f284e709cc079426b84d603ca04dc09b01e5006624e801884eb128400c4271893e0062137c4a3003109a61e9801884cf0dec00c425f884e006212ec29500310966148801884ab0a3c00c425185320062122c379003108de1be801884670f7400c422f850e0062116c28d003108a62118018844b107400c422385b6006210fc293003108761e780188437120c00c42198902006210ac46f003108462388018841f119c10e4039888e00e204ec0050139031e23180c6834b0fe4114402f834a00ba08ec445023903b61e080ec812b08c404a407b88d201ea027c46b009d080623083168287118c0a141d3890e13ba069c3a301a5066623481988353118c0d4419b83a6066a0fcc63b0c0507b61c485d283b3074c37841d788d618020e2c47b03890216235808482ab05f40aa40bb846a02ea0e6c3cd0675067e230819e838f0fd41d741c587f21fba0c8c0330321027604b809c80f308b40f382b300f208920dec46705fe0bf20ddc03b07120f441b141b584da081a0d9c1370e55068e11d854c81cf039c07940ef847603ba089c32d0f89022e235823b011502b608983ec80a302b4028416581b60dda076c223044a059407641a187ea0ebc08984b281cb03942c241618bc200042c740d389820e82055c57b04da163a04ec0ab00a102560f3840108ee0252031c04d07b611b41e682d702ba0ce403140958a3e034a048c0eb02fa0ac2046c09d01e5011e04880f28033155432c8677011a164402381a10b9214bc0d1866b0242058401b8501098e132c26080d1095213ac33a86350cc60ccc0d9872108da02540a986d100321f320d9c463091e0fbc1ce41618cee118c0b0817d0c1d068e31a8677058e00cc03b81a307f2102c3d941a3892a19d20c8c467058e1b64329415d879a0642046c08d0cb219dc33a860f02ba05f40d086770c1e19d40e8823f08c60e5431a8663009a0f6c1998783025d05762608463092212ec249403784b600dc079408d8cd61964331863500de023207bc525079205740ca83c109f21c1c07b40478bc6155430782350cee1964331863508c6011c28a41a18342155432c80a304a9068633b860f04da155432c860f04761fb20cec04102420a5a0cdc3db04f5052608b8148833307ac3244197858e119c05186d7046504a6035812883230f1c026810b0676153a093c23502fa071c2f78289024e0aa205ac0b9016a16ea01ac0350dde148a0c7c21f0489062e0ee879b0e7a009a077c25d031619340ea80ee83170aac225864c81cb00c42eb81dd01ca1bca0c4c2b7075505ae0b58182830f077c379417f803a1632091c39102460fb20bdc2bb056e05ec1a4851682f7028c28b40df8232189a067c47b01bd022e067880080fb022c03e404f809e01f2015c02b00f9031e063807c82eb06440cd4173832220a201bc191006d04760c8811c812b064404a401f803e01f20b8c5b900f9058612f807c80db01b403e415b83220c3a007c191001d037e06f807c82ab0c2c03e4149832205220a6c1911049033e0c880ce828306440a04143839a01f209fc7c100f904f6396807c8277186c03e41358ad201f2099c1910e6104be0c886bc80b3016403e412d832e01f2093c1bd00f9017e0c8805e8247061c03e411987fa01f208ac1910829043e0c8841281d7071403e40e18322050a06ec19103ad035e0c881d8818b06440c540c3882201f2060c1a100f902f60c882788173101c03e40a9881a01f204cc26700f90246137807c804709a403e401d8ce6154430580730ce6026433a85510c160464138807d08f2195423180910b8a008c00e85f50c6201bc32f8667066611bc0928199070a117c26586cb09d619ec3688391057e190a04cc5510c6202e432a40918caa182c11c80990ce5008e0118630803b17d4054856d04ae00742e240238caa182c05e80230122154411f804d0d5102f630580bd047e154205ec10f022a182c2a8804d02f600fc07e80c90162197a011c02308ba) (ReplayFast.packedGroup 6 0x198410a8245046e09c420c821908720ca431140af82a60e1440684e70bee189433081e1042a0ccc3c6402184761304232870b04da01e405785df09821f2c1ab802105560aa413780fd035902be260800b07de09b411d8719037218941548129034100c602d858f00b605fc025801b01561304232876f00160fcc1fa84dd06ce1612010c25903f6068200dc04b00b600c4057801b004219cc108802f05f204b405e4021846a08b426081b1016e1954231865f060202cc19980210fc502de114802e8037020402580170b8a16bc2e38153052a047c260801b07de0a4c01ac259034210640f4401b870a0e6427385bd0b7e06ac10a833304c61e340f08040802f096c00d80810a02005c2638147006902be025805b006205fc05b8211015d02de025817f0aea096c0408577001a163c1f784c101ca161c23187bb0352085424884dd044a0a42057c2f9005e08a409681b1098202f2017c235045a08442f78233015e01d200bc12503ba140400b8619098e132c37980d109520fc405f816f01d200ba018c04b0202016c04080310b8a02d411682350ce609cc15540b5816a1304139865500c709e429040318096016c0808031042208b411a80628063012c04080310b8e02d61c281250316006c2c786570cc2054c10a83330f1a12f426384e702de14040c9874c8063012c1398085035600c2042c04b04e61304040818b006e044437980e500d70fbc0a54063855e10640e180ae80b705b40bf80810096013411f8003070a07441ed848500c607bc06f816b0dd2053c07e811b055208a421a805b04de0fbc1c986f909ce051c1db82d3010a09b409b8205029a04541bf821900d60c1a042c04d0fee04ba035c2150775019e080823f04e60aac0b980d880c707441ed80df055d012e02585fc80c307ac15b404b8a7e0214030801d00ce03140258067010a0184301816d0d3e013400e80a303021e143cf864101c501863068085003a019c06284c100c2087411180630086066c00c80b501f201d412e840901b6124a030c08502da05e4040808502da03142d9806704b601841f784c1024a07742c084cb0c0618142758463016e08541998529091e036c3c182bf0c4e0a043fe8097060d018600681788097180c026823d07b6028c235818106061e7c03082f10382041c0b2818300d60cb4025814d02d6090a079c23704e9038e0ec810681bf1bdc0b540dd800e1742009c463028a0f1431f834a8013004c00440c58c1a021429f816d02f2007405c86ad0982084c301846302861eec247836d0c4e08940c68439066201a4341827104de08541bf4085810a15ea05bc463092209ec32040b58446010c05b801881330fcc24880f30925010e10e828e802308440214009801200440bd40858c1a020429f8067013202d430180a3010a079c11887ea810b180c051860d08ca050404084c10b9a182c14a808501c619042478627018a14a415f8280818b130410e81c704be091c00c80c501f2098401e40858b9a182c14a80a308ca130427380d10f0a18142fe8641042a021424882710c4e099413e86f5041102d626085b304b603743018463016a173406f83ef0c16124424780db0c4e08940d340df842203741c2874d0de6139c0ed81df028e18142f280b303c6087c13f822a816b096c26081f08133019c29f860d0132183405a860a8133020426085b30242180c231818707de037c04c80dd033a132c247860b09d6189c2948605044a048c15f83330fe60d220c3c0df04a6026406e81870bc907c630c800104fa105c302821504e1037e260846301bd019e30680670a7d05a616b8475039a1a140fe40bb89220fcc1f2810e808301042d840af815e02ec0b481f10f8d097e10e821904d209c206bc21d0342035a128c09b0d3e081a10bc25f04a1082612382d70159069e12781a68347085c138412d849e097413b4119877a04b402d8132818720440d040818cd2181c0d182090232153411f865b0ca2118c19980c30cce1b040e882a101010a1611782708233082408c8489050a176c36080c9048a196a142c5890232082424486670d820a5432d824505090466104865104f61b02061c20902fa0464061829b0d150826104847b0ca2118c248862d0cb6199c112821505230a4413842a187b61e0c026812e853f089421a42098ca2118c104868b06da123c22a8343058618b214dc27b0ca1082623e829b0412123a14dc4630ca108261b3865083f710643ee41a38ca2181c334826d03f618e40d184d70412153434080a3053311740f587008347068c3034295882e00041114079845a084403c420989ae11ac1038209014a07ac2794173839e0682079c17301e50a4e13882150b7d0a460d082a103d30cb421c41b1845a08441384133843a088c0d08083051d03160f581e908ae11440628133036209c2056c21d04d20864056838c8467075415740d7851e09c4157823301ad0a3e111827081db0f0411a81af044608b413882af08ae0414076415782ae17ba146c33304f202341a3400588d600143dc83330b16161a002c00505a10946108825104e103960728650850b085400c41a784220a120d0c25904aa01d20c2c469032a0e92064c211045a09d2041c21d08a6086c10c820b05b900b610e84c1044609c400c825904aa08b420c8075051a00b4385800b06ae0fd4004820b0022))) (q (ReplayFast.packedGroup 6 0x17c12581a10016097c126401b84da006a002c0630152030c01780050c1500be03e80628053001c10e80a5044600ec074841b05ba020c04782d9013200bc01480e0810f00c419a81d3010e020418240bd814a0c643b982dc811f00ec05280e9000e0f04008803103c602cc199835301021f8c17b80bd041603840b180e2800f001c008c08f0022154a055c04d00c21de201cc4c101be03ac19b8039011202aa020c0410039023e2a585430666023c06c4087890e031a002c087000903ae0c2800481d306f400240e7838a0012072c3130009038e0dd800481bf03dc00240dd83220012069c0d3000903661108004819f065c00240cd83320012019c033000902a6054800480fb01f4002402b80560012065c20f0009014e0298004818f05dc00240c581ea0012061c2ed000900e601c8004818307e400240bd86e6001205dc1ed000901be037800481731bfc00240b7892a001205ac71f000902be20f80048157067c00240a787920012052c1950009027e1fb8004813b0804002409b877e001204cc3e1000902562398004807700ec0024091831e0012045c799000902260988004810b1fa400240818dba001203dc2cb000901e63ac800480e31874002406d8ec60012032c707000901861fc800480b30e7c002404f87aa0012026c40b0009012e1d68004808f0e24002404384920012020c3d7000900fe1ff8004807b11840024035858e0012018c467000900be002803b08ce0b1c17686ff041d009e002819508ce0eb405682ca80470014051830c803f0014051819508ce0f24383823d027203fc1d580610419006e03d800480330014051819508ce0f24383813901fe1c740c44017800608d428a80b3013a143c3ec400d85ae1462005c2150436091413a4009845210d2002c005001a00240258553009e195a004c0050096002c260804b000a008c23283f3019e09ec00480c6801713040b8800a801b00140258081001a006c00c801f0aa6171c0b680170bc208d4036819d099619cc27581af01da1e043308633016e0fbc37d81e2802f171c0138633002e19ca013c21302da058420b8153070a07743308215066600dc3c684c70339007e0258005001a006c2a980270b1e154c11f811b0c66007c3394027801a006c2e3804b00320204002858f000608fc075806d0bee0a5c26584eb02fe010c37c83ef0c660134242818d07b60c5200cc00d0036154c006801b0ce6012c002800d011a009c0808047035e0ab40d0805901ce0c8c09f8018804f0404023823f018604ea00dc463000a012c0be827b09821b9c248400d8cae152400685bd005e012c0028027024e006c2eb8001082e012c00280810caa03940aa8257006e0102017c04b000a1614013c23f012204f408281a0801b003432b4017844606bc08c400d8a92012c00d8017001a195200cc0050096011c1178259034204d402c80c0801b012c0028127020205b402380b9035e009c1568295001a10d200bc5490096019c2c2400d806a0f0a002c00502da00bc006821d0096005c339865509821194005870b04da09ec05d867b00f209c400c825904aa0dfc19981a50516059a00bc00d009600b42a9800d009600b40178657014600c2002c0050a6a012c017800501561a7c2c2846b0116028c2b88299040d001601e8005001a00bc00b8543078e15242a5806502160b5c199824503ae1d040b24017809600340178239002e18a423580a30be618ac3dc88150112032c01f81590bdd005e11c80170146027c0ae864e802f0f1c06685ef037e055a002c04b005e005c025802f04d6026c1288005005e012c11c809b0202033201ec02f001a087402584c108ca002c385826d005a0c6c08e80790176043c138801904b2095401e83bb00e2026413081eb060e02940d98167034901c613c8624805f00bc006804b0b8e00b42e2402f801a00bc035c65700c719cc1118633077a154c0b486608087088c2c7863303a20462018c0310c6500de12782848063088c1de81190832075412c81330886010a017c00d009600b42a8802f04b60034025802d0982020410e817f02da1954231803107de123c33d824704be09a41168259003202b401e82d70c6100c623184c1043a197c31885150666073416b85df0f06077400a81fd050e0a2c15f838d0f1209a433d402f809613041398063001a006e0168654801b003400d8552802f14d41358239002e073c01f81a101f60aaa00bc26b0552005c158400d801a006c095804a802f040c0d0400d8036154c00d800d0a72006c008801702da006c0088084801b012c040801b005e14e40bf825b098214d400881d10a7600342a483ef0a8606a43dd83db053e140a017c53904e613040088027006e003403585488037006c0178632800b0014314402f805e006c312804b08ca08ec0518681036a11743dc402f803618cc00d802f0b6e05b4025801b0062005c02dc63100431304010403182da012c040810104e600c405a822d046a0aaa018c04b04e605b417c8084805f012c040801b02fe00bc260805d0afe16dc06e80030b3e049412d81dd0fae003426383ef0c5218ac06887bb0352085434c8645014e08940d1402f80ce15fa010c0b70361006e00d805b00960204018811f004219cc07780af0bc208441168095005e02dc138826f00e2086c1bf40af852a02bc1f7803504de) (q (ReplayFast.packedGroup 5 0x2c0038005006a01dc01984c1007a177c0bf806d0002123c02584170cf6039c32f810d0ace0362006c00d0a91002610a800b098200fc0278008801b1544003c0350016013c260803d007e06a404587bb000d002e33085530016033c32b400b801608d400684770166072c2f7810509620a240af81f30fb2195a005c5c70cae00142f0800b006200d4037803301b2163c0b08093012e105c0128109042a004412b825b0bee021c04840118c3e14ac00581ff098e133426580370ce6034425584c50bee02dc05a804302a20fbc08d805500ad002608981a101e60022005c00b0aa5003611a847701661cd4024842b064d002e32b8673009e00c401a808d010a02e42da852d0195002620c800900e9001e226845308b6011c3bc4005800a180c035802d0caa0016005800500c600341e0803103ce004c01c400580160014014860b00c600340038005098200440188235002e03241bf80f100d2035a009c4c1015500361e084c1002200c419a8367053a03140f980190609002e10e80630022002c0068023003e0b64017803b0392004400f802f043a00ec03d80a3098200c41a58013066e022402680268077004405184c10062029419a8367067a031406680e5060900be052806101590036006800b0c55006605080e4801b004406e805e8017087403184c1002200c405283330102002c05183bb019a01fa005c01100c600ec052821d0032003419980810062130433e800b000a00bc06d805906da0934030826907da0194056811704820ae404b805080cb0294053809f02e90166018878900f201ea01dc031051900be0fa81f709b10066199803106ce091404382830d2600641b2400d80220374006401986a602c406a400b80c60874008800b003200bc01180a304da1a0411d81eb05b2081c06980bc805f018c10e800b003200bc2608031014a017c16c803b009a0184126833506ce0d0c02c8319051602f201dc21d00c6130401880a5091e1eec01d80ad06da1de202fc00500c600d404d8099015e02ec03b815a805f13040188263045e00dc113827b07e61baa00cc063043a00b400284c1002200c4052801901ba029c032807300ce0b6404e831900be0b7419781b7049609a40d08075049a099c13a400b80c6087426080110062029433e801b005e00ec0268061049a0d9c122800b0d260a0c1b2825901a900ee10e800500c6130401880a5091e1eec248836d049a09a412f814907d90036052809b001a0262017c02f00c6029401884c10666004410e8263045e021c2198037044e0fcc04a8644805f0044199808100c6006c10e802d000a130401880dd014e01cc033809d065e) (ReplayFast.packedGroup 3 0xc000860280070004305860d00e2189c023805280030004004801b00190006002800d00020024003800300b5001e0008631001a00240058001000e174401e803f04061e6c260849104a6000403e800500ba15fc34684c70c5218ac06882150c2602fa006c0010c65002e11f800500020074020803f00e2074421e831103c900260008542800f16dc000c00d00160004067826d01810006002800d0002000c005800700421952003c2350006002c260803d006a00cc0038077005601b4025800f045a084424788230cf6159c00a8217008a0bd2000c0010caa00243274001801a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h48 h60 h64
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u46 := (R u64 (R u48 (R u44 Z2447 44) 48) 64)
  have u16 := (R u64 (R u48 (R u44 Z2454 44) 48) 64)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u58 := (R u64 (R u60 (R u44 Z3064 44) 60) 64)
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u28 := (R u64 (R u60 (R u44 Z3071 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u48 Z3270 48) 60) 64)
  have u62 := (R u64 (R u60 (R u48 Z3276 48) 60) 64)
  have u56 := (R u64 (R u60 (R u48 Z3281 48) 60) 64)
  have u32 := (R u64 (R u60 (R u48 Z3283 48) 60) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1312 u28 28) u58 58),Z2791,(R Z4069 u32 32)⟩,⟨(R u71 Z365 71),Z1580,(R u121 Z3142 121),(R u71 Z365 71)⟩,⟨Z796,(R u101 Z1895 101),Z3881,Z796⟩,⟨Z1020,(R Z2432 u112 112),Z3988,Z1020⟩⟩,⟨⟨(R u65 Z65 65),Z1388,Z2839,(R Z4100 u62 62)⟩,⟨Z481,Z1634,(R Z3260 u128 128),Z481⟩,⟨Z879,(R u101 (R u71 Z1988 71) 101),(R Z3924 u43 43),Z879⟩,⟨Z1128,Z2580,Z4007,Z1128⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1442 u124 124),(R u121 Z2930 121),Z4123⟩,⟨Z593,(R (R Z1734 u36 36) u42 42),Z3512,Z593⟩,⟨Z910,Z2162,(R Z3947 u12 12),Z910⟩,⟨Z1215,Z2643,Z4028,Z1215⟩⟩,⟨⟨(R u7 Z306 7),Z1529,(R u121 Z2977 121),(R (R Z4145 u43 43) u62 62)⟩,⟨(R (R Z678 u16 16) u46 46),Z1848,Z3651,(R (R Z678 u16 16) u46 46)⟩,⟨Z956,(R u101 Z2316 101),(R Z3968 u36 36),Z956⟩,⟨(R u57 Z1248 57),(R Z2698 u124 124),(R Z4048 u62 62),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1336,Z2795,(R Z4074 u32 32)⟩,⟨Z386,Z1584,Z3193,Z386⟩,⟨Z811,(R u101 Z1901 101),Z3902,Z811⟩,⟨Z1062,(R u121 Z2519 121),Z3993,Z1062⟩⟩,⟨⟨(R u65 Z69 65),Z1392,Z2850,(R (R Z4105 u36 36) u42 42)⟩,⟨(R (R Z515 u12 12) u43 43),(R Z1654 u128 128),Z3335,(R (R Z515 u12 12) u43 43)⟩,⟨Z892,Z2049,(R Z3932 u56 56),Z892⟩,⟨(R u71 Z1161 71),Z2590,(R Z4013 u56 56),(R u71 Z1161 71)⟩⟩,⟨⟨Z185,Z1495,(R u121 Z2934 121),(R Z4129 u62 62)⟩,⟨(R Z597 u108 108),Z1753,Z3564,(R Z597 u108 108)⟩,⟨Z914,(R Z2167 u108 108),(R (R Z3951 u12 12) u42 42),Z914⟩,⟨Z1222,Z2674,(R Z4033 u63 63),Z1222⟩⟩,⟨⟨(R u71 Z320 71),Z1537,(R u121 Z2981 121),(R Z4156 u62 62)⟩,⟨(R u7 Z722 7),(R Z1865 u108 108),Z3776,(R u7 Z722 7)⟩,⟨Z966,Z2362,(R Z3972 u43 43),Z966⟩,⟨(R u121 Z1268 121),(R u101 Z2740 101),(R Z4053 u36 36),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1340,Z2799,(R Z4080 u36 36)⟩,⟨(R u65 Z427 65),Z1589,(R Z3206 u128 128),(R u65 Z427 65)⟩,⟨(R u65 Z847 65),(R u101 Z1933 101),Z3908,(R u65 Z847 65)⟩,⟨Z1076,(R u121 Z2532 121),(R Z3998 u63 63),Z1076⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1423,Z2897,(R (R Z4110 u36 36) u56 56)⟩,⟨Z526,(R Z1658 u128 128),Z3353,Z526⟩,⟨Z899,(R Z2059 u112 112),(R Z3938 u63 63),Z899⟩,⟨(R u71 Z1169 71),Z2594,Z4018,(R u71 Z1169 71)⟩⟩,⟨⟨Z190,Z1499,(R u121 Z2938 121),(R Z4134 u42 42)⟩,⟨Z605,Z1761,Z3572,Z605⟩,⟨Z922,(R Z2217 u108 108),(R (R Z3956 u12 12) u56 56),Z922⟩,⟨Z1226,Z2680,(R Z4038 u36 36),Z1226⟩⟩,⟨⟨(R u71 Z330 71),Z1541,(R u121 Z3038 121),(R Z4161 u63 63)⟩,⟨(R u71 Z740 71),(R Z1870 u108 108),Z3786,(R u71 Z740 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z2374,(R Z3979 u63 63),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z1276 121),Z2760,Z4059,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1365 u28 28) u59 59),(R (R Z2830 u56 56) u63 63),Z4092⟩,⟨Z476,Z1597,(R Z3210 u128 128),Z476⟩,⟨Z859,(R u101 Z1938 101),(R Z3916 u36 36),Z859⟩,⟨Z1107,(R (R Z2563 u52 52) u58 58),(R Z4002 u32 32),Z1107⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1431,(R Z2909 u128 128),(R Z4115 u42 42)⟩,⟨Z545,(R u101 (R u65 Z1698 65) 101),Z3430,Z545⟩,⟨Z905,(R u121 Z2102 121),(R Z3942 u12 12),Z905⟩,⟨Z1182,(R (R Z2619 u52 52) u59 59),Z4023,Z1182⟩⟩,⟨⟨Z287,Z1508,(R u121 Z2942 121),(R (R Z4139 u42 42) u63 63)⟩,⟨(R Z651 u69 69),Z1813,Z3613,(R Z651 u69 69)⟩,⟨Z948,(R u101 Z2307 101),Z3961,Z948⟩,⟨Z1231,Z2689,(R Z4042 u43 43),Z1231⟩⟩,⟨⟨(R u7 Z340 7),Z1551,(R u121 Z3132 121),(R u7 Z340 7)⟩,⟨(R u71 Z751 71),(R u37 (R Z1888 u5 5) 37),Z3830,(R u71 Z751 71)⟩,⟨Z1012,Z2420,Z3983,Z1012⟩,⟨Z1282,Z2784,(R Z4064 u63 63),Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1314 u28 28) u58 58),Z2792,(R (R Z4070 u32 32) u42 42)⟩,⟨(R u71 Z367 71),Z1581,(R u121 Z3143 121),(R u71 Z367 71)⟩,⟨Z798,(R u101 Z1896 101),(R Z3896 u12 12),Z798⟩,⟨Z1021,Z2488,Z3989,Z1021⟩⟩,⟨⟨(R u65 Z66 65),Z1389,Z2841,(R Z4102 u63 63)⟩,⟨Z482,Z1635,(R Z3261 u128 128),Z482⟩,⟨Z880,(R u101 (R u71 Z1997 71) 101),Z3927,Z880⟩,⟨(R u7 Z1137 7),Z2582,(R Z4008 u42 42),(R u7 Z1137 7)⟩⟩,⟨⟨Z181,(R Z1444 u124 124),(R u121 Z2931 121),(R Z4124 u56 56)⟩,⟨(R Z594 u108 108),Z1749,Z3515,(R Z594 u108 108)⟩,⟨Z911,(R Z2164 u108 108),(R (R Z3948 u12 12) u36 36),Z911⟩,⟨Z1217,Z2644,Z4029,Z1217⟩⟩,⟨⟨(R u7 Z315 7),Z1530,(R u121 Z2978 121),(R (R Z4146 u43 43) u63 63)⟩,⟨Z699,Z1850,Z3663,Z699⟩,⟨Z958,(R u101 Z2317 101),Z3969,Z958⟩,⟨(R u57 Z1250 57),(R Z2699 u124 124),(R Z4049 u63 63),(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1337,Z2796,(R (R Z4075 u32 32) u56 56)⟩,⟨(R u1 Z389 1),Z1585,Z3202,(R u1 Z389 1)⟩,⟨(R u65 Z840 65),(R u101 (R Z1904 u69 69) 101),Z3904,(R u65 Z840 65)⟩,⟨(R Z1070 u69 69),(R u121 Z2523 121),Z3994,(R Z1070 u69 69)⟩⟩,⟨⟨(R u65 Z70 65),Z1393,Z2855,(R (R Z4106 u36 36) u43 43)⟩,⟨Z522,(R Z1655 u128 128),Z3337,Z522⟩,⟨Z894,Z2053,(R Z3935 u62 62),Z894⟩,⟨(R u71 Z1163 71),Z2591,(R Z4015 u62 62),(R u71 Z1163 71)⟩⟩,⟨⟨Z186,Z1496,(R u121 Z2935 121),(R Z4130 u63 63)⟩,⟨(R Z598 u108 108),Z1755,Z3568,(R Z598 u108 108)⟩,⟨Z915,Z2168,(R (R Z3952 u12 12) u43 43),Z915⟩,⟨Z1223,Z2676,Z4034,Z1223⟩⟩,⟨⟨(R u71 Z321 71),Z1538,(R u121 Z2982 121),(R Z4157 u63 63)⟩,⟨(R u71 Z733 71),(R Z1866 u108 108),Z3780,(R u71 Z733 71)⟩,⟨Z969,Z2365,Z3975,Z969⟩,⟨(R u121 Z1270 121),(R u101 Z2742 101),Z4055,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1341,Z2802,(R Z4086 u42 42)⟩,⟨Z440,Z1592,(R Z3207 u128 128),Z440⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),(R Z3909 u32 32),(R u65 Z849 65)⟩,⟨Z1091,Z2537,Z3999,Z1091⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1425,(R Z2906 u128 128),(R (R Z4112 u36 36) u62 62)⟩,⟨Z529,(R u37 (R u1 Z1666 1) 37),Z3384,Z529⟩,⟨Z901,(R u121 Z2093 121),(R Z3939 u12 12),Z901⟩,⟨(R u71 Z1171 71),(R (R Z2615 u52 52) u59 59),(R Z4019 u32 32),(R u71 Z1171 71)⟩⟩,⟨⟨Z247,Z1500,(R u121 Z2939 121),(R Z4135 u42 42)⟩,⟨Z628,Z1765,Z3574,Z628⟩,⟨Z926,(R Z2219 u108 108),(R (R Z3958 u12 12) u62 62),Z926⟩,⟨Z1227,Z2683,Z4039,Z1227⟩⟩,⟨⟨(R u71 Z331 71),Z1542,(R u121 Z3039 121),(R (R Z4163 u56 56) u62 62)⟩,⟨(R u71 Z745 71),(R u37 Z1873 37),Z3789,(R u71 Z745 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z2375,Z3980,(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z1277 121),Z2780,Z4060,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1366 u28 28) u59 59),Z2833,Z4094⟩,⟨Z478,Z1598,Z3257,Z478⟩,⟨Z864,(R u101 Z1939 101),Z3920,Z864⟩,⟨Z1119,(R (R Z2565 u52 52) u58 58),Z4004,Z1119⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1432,(R Z2910 u128 128),(R Z4116 u43 43)⟩,⟨Z573,(R u101 (R u65 Z1703 65) 101),Z3456,Z573⟩,⟨Z906,(R u121 Z2106 121),(R Z3943 u12 12),Z906⟩,⟨Z1194,Z2639,Z4024,Z1194⟩⟩,⟨⟨Z288,Z1517,(R u121 Z2943 121),(R Z4141 u43 43)⟩,⟨Z652,Z1814,Z3620,Z652⟩,⟨Z950,(R u101 Z2310 101),Z3963,Z950⟩,⟨Z1235,Z2692,Z4044,Z1235⟩⟩,⟨⟨(R u71 Z361 71),Z1552,(R u121 Z3136 121),(R u71 Z361 71)⟩,⟨Z787,(R u101 Z1890 101),Z3854,Z787⟩,⟨Z1017,Z2424,(R Z3984 u32 32),Z1017⟩,⟨Z1288,Z2786,(R Z4066 u32 32),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1332,Z2793,(R (R Z4071 u32 32) u43 43)⟩,⟨(R u71 Z368 71),Z1582,(R u121 Z3144 121),(R u71 Z368 71)⟩,⟨Z801,(R u101 Z1898 101),Z3898,Z801⟩,⟨Z1022,(R u57 Z2490 57),(R Z3990 u42 42),Z1022⟩⟩,⟨⟨(R u65 Z67 65),Z1390,Z2843,(R Z4103 u36 36)⟩,⟨Z486,Z1644,(R Z3262 u128 128),Z486⟩,⟨Z882,(R u101 (R u71 Z1999 71) 101),Z3928,Z882⟩,⟨(R u7 Z1139 7),Z2588,(R Z4009 u43 43),(R u7 Z1139 7)⟩⟩,⟨⟨Z182,Z1475,(R u121 Z2932 121),(R Z4125 u56 56)⟩,⟨(R Z595 u108 108),Z1750,Z3531,(R Z595 u108 108)⟩,⟨Z912,(R Z2165 u108 108),(R Z3949 u12 12),Z912⟩,⟨Z1219,Z2645,(R Z4030 u56 56),Z1219⟩⟩,⟨⟨(R u7 Z316 7),Z1533,(R u121 Z2979 121),Z4153⟩,⟨Z701,Z1854,Z3756,Z701⟩,⟨Z961,Z2325,Z3970,Z961⟩,⟨(R u57 Z1251 57),(R u101 Z2729 101),(R Z4050 u32 32),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1338,Z2797,(R (R Z4077 u32 32) u62 62)⟩,⟨(R u1 Z398 1),Z1586,Z3204,(R u1 Z398 1)⟩,⟨(R u65 Z843 65),(R u37 Z1911 37),Z3905,(R u65 Z843 65)⟩,⟨(R Z1072 u69 69),(R u121 Z2525 121),(R Z3995 u56 56),(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z71 65),Z1421,Z2856,(R Z4108 u36 36)⟩,⟨Z523,(R Z1656 u128 128),Z3339,Z523⟩,⟨Z895,Z2056,(R Z3936 u62 62),Z895⟩,⟨(R u71 Z1165 71),Z2592,(R Z4016 u63 63),(R u71 Z1165 71)⟩⟩,⟨⟨Z187,Z1497,(R u121 Z2936 121),(R Z4131 u63 63)⟩,⟨Z599,Z1758,Z3569,Z599⟩,⟨Z916,(R Z2169 u108 108),(R Z3954 u12 12),Z916⟩,⟨Z1224,Z2677,(R Z4035 u32 32),Z1224⟩⟩,⟨⟨(R u71 Z327 71),Z1539,(R u121 Z3036 121),(R Z4158 u56 56)⟩,⟨(R u71 Z736 71),(R Z1868 u108 108),Z3783,(R u71 Z736 71)⟩,⟨Z970,Z2372,(R Z3976 u56 56),Z970⟩,⟨(R u121 Z1271 121),Z2748,(R Z4056 u42 42),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1363 u28 28) u59 59),Z2804,(R Z4087 u43 43)⟩,⟨Z469,Z1594,(R Z3208 u128 128),Z469⟩,⟨(R u65 Z851 65),(R u101 Z1936 101),(R Z3910 u32 32),(R u65 Z851 65)⟩,⟨Z1102,Z2541,Z4000,Z1102⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1426,(R Z2907 u128 128),(R (R Z4113 u36 36) u63 63)⟩,⟨Z540,(R u37 (R u1 Z1672 1) 37),Z3385,Z540⟩,⟨Z902,(R u121 Z2096 121),(R Z3940 u12 12),Z902⟩,⟨(R u71 Z1172 71),(R (R Z2616 u52 52) u59 59),Z4021,(R u71 Z1172 71)⟩⟩,⟨⟨Z261,Z1505,(R u121 Z2940 121),(R (R Z4136 u42 42) u56 56)⟩,⟨(R Z646 u69 69),(R (R Z1787 u36 36) u43 43),Z3577,(R Z646 u69 69)⟩,⟨Z945,(R Z2220 u108 108),(R (R Z3959 u12 12) u63 63),Z945⟩,⟨Z1228,Z2685,Z4040,Z1228⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1544,(R u121 Z3040 121),(R (R Z4164 u56 56) u63 63)⟩,⟨(R u71 Z746 71),(R u37 Z1879 37),Z3792,(R u71 Z746 71)⟩,⟨Z999,(R Z2377 u112 112),Z3981,Z999⟩,⟨(R u121 Z1279 121),Z2781,(R Z4061 u56 56),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1379,Z2834,(R Z4096 u56 56)⟩,⟨Z479,Z1600,(R Z3258 u128 128),Z479⟩,⟨Z875,(R u37 (R u7 Z1971 7) 37),(R Z3922 u42 42),Z875⟩,⟨Z1120,(R (R Z2567 u52 52) u58 58),(R Z4005 u36 36),Z1120⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1434,(R Z2911 u128 128),Z4120⟩,⟨Z574,(R u101 (R u65 Z1704 65) 101),Z3508,Z574⟩,⟨Z907,(R u121 Z2109 121),(R Z3944 u12 12),Z907⟩,⟨Z1210,Z2641,(R Z4025 u42 42),Z1210⟩⟩,⟨⟨(R Z296 u69 69),Z1527,(R u121 Z2944 121),(R Z4142 u43 43)⟩,⟨(R (R Z675 u16 16) u46 46),Z1817,Z3633,(R (R Z675 u16 16) u46 46)⟩,⟨Z952,(R u101 Z2311 101),(R Z3965 u32 32),Z952⟩,⟨(R u57 Z1239 57),(R Z2695 u124 124),Z4045,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z362 71),Z1553,(R u121 Z3137 121),(R u71 Z362 71)⟩,⟨Z790,(R u101 Z1891 101),Z3868,Z790⟩,⟨Z1018,Z2427,Z3986,Z1018⟩,⟨(R (R Z1310 u28 28) u58 58),Z2788,(R (R Z4067 u32 32) u36 36),(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1335,Z2794,(R Z4073 u32 32)⟩,⟨(R u71 Z370 71),Z1583,(R u121 Z3150 121),(R u71 Z370 71)⟩,⟨(R Z808 u112 112),(R u101 Z1899 101),Z3900,(R Z808 u112 112)⟩,⟨Z1056,(R u121 Z2516 121),(R Z3991 u43 43),Z1056⟩⟩,⟨⟨(R u65 Z68 65),Z1391,Z2847,(R Z4104 u36 36)⟩,⟨Z493,Z1653,Z3319,Z493⟩,⟨Z891,(R u101 (R u71 Z2000 71) 101),Z3930,Z891⟩,⟨(R u71 Z1158 71),Z2589,Z4011,(R u71 Z1158 71)⟩⟩,⟨⟨Z184,Z1494,(R u121 Z2933 121),(R Z4128 u62 62)⟩,⟨(R Z596 u108 108),Z1752,Z3563,(R Z596 u108 108)⟩,⟨Z913,(R Z2166 u108 108),(R Z3950 u12 12),Z913⟩,⟨Z1221,Z2646,(R Z4032 u62 62),Z1221⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1535,(R u121 Z2980 121),(R Z4154 u56 56)⟩,⟨Z704,Z1860,Z3775,Z704⟩,⟨Z964,Z2361,(R Z3971 u42 42),Z964⟩,⟨(R u121 Z1265 121),(R u101 Z2732 101),Z4052,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1339,Z2798,(R (R Z4078 u32 32) u63 63)⟩,⟨(R u65 Z415 65),Z1588,(R Z3205 u128 128),(R u65 Z415 65)⟩,⟨(R u65 Z845 65),(R u101 Z1932 101),Z3906,(R u65 Z845 65)⟩,⟨(R Z1075 u69 69),(R u121 Z2529 121),(R Z3997 u62 62),(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1422,Z2891,(R Z4109 u36 36)⟩,⟨Z525,(R Z1657 u128 128),Z3352,Z525⟩,⟨Z897,(R Z2058 u112 112),(R Z3937 u63 63),Z897⟩,⟨(R u71 Z1167 71),Z2593,Z4017,(R u71 Z1167 71)⟩⟩,⟨⟨Z188,Z1498,(R u121 Z2937 121),(R (R Z4132 u42 42) u43 43)⟩,⟨Z602,Z1760,Z3570,Z602⟩,⟨Z917,Z2214,(R Z3955 u12 12),Z917⟩,⟨Z1225,Z2679,Z4037,Z1225⟩⟩,⟨⟨(R u71 Z328 71),Z1540,(R u121 Z3037 121),(R Z4160 u62 62)⟩,⟨(R u71 Z739 71),(R Z1869 u108 108),Z3784,(R u71 Z739 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z2373,(R Z3978 u62 62),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z1274 121),Z2753,(R Z4057 u43 43),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1364 u28 28) u59 59),Z2806,(R Z4088 u43 43)⟩,⟨Z470,Z1595,Z3209,Z470⟩,⟨(R u65 Z854 65),(R u101 Z1937 101),Z3914,(R u65 Z854 65)⟩,⟨Z1104,(R (R Z2562 u52 52) u58 58),Z4001,Z1104⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1428,Z2908,(R Z4114 u42 42)⟩,⟨Z541,(R u101 (R u65 Z1692 65) 101),Z3388,Z541⟩,⟨Z904,(R u121 Z2100 121),(R Z3941 u12 12),Z904⟩,⟨(R u71 Z1174 71),(R (R Z2618 u52 52) u59 59),(R Z4022 u36 36),(R u71 Z1174 71)⟩⟩,⟨⟨Z264,Z1506,(R u121 Z2941 121),(R (R Z4138 u42 42) u62 62)⟩,⟨(R Z647 u69 69),Z1799,Z3579,(R Z647 u69 69)⟩,⟨Z947,(R u101 Z2304 101),Z3960,Z947⟩,⟨Z1229,Z2686,(R Z4041 u42 42),Z1229⟩⟩,⟨⟨Z334,Z1547,(R u121 Z3041 121),(R (R Z4167 u62 62) u63 63)⟩,⟨(R u71 Z749 71),(R u37 Z1880 37),Z3824,(R u71 Z749 71)⟩,⟨Z1002,(R Z2379 u112 112),Z3982,Z1002⟩,⟨(R u121 Z1280 121),Z2783,(R Z4063 u62 62),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1384,Z2837,(R Z4099 u62 62)⟩,⟨Z480,Z1633,(R Z3259 u128 128),Z480⟩,⟨Z877,(R u37 (R u7 Z1974 7) 37),(R Z3923 u43 43),Z877⟩,⟨Z1123,Z2579,Z4006,Z1123⟩⟩,⟨⟨Z141,Z1437,(R u57 Z2927 57),Z4121⟩,⟨Z577,Z1712,Z3509,Z577⟩,⟨Z909,Z2150,(R (R Z3945 u12 12) u32 32),Z909⟩,⟨Z1213,Z2642,(R Z4026 u43 43),Z1213⟩⟩,⟨⟨(R Z298 u69 69),Z1528,(R u121 Z2945 121),(R (R Z4143 u43 43) u56 56)⟩,⟨(R (R Z676 u16 16) u46 46),Z1847,Z3644,(R (R Z676 u16 16) u46 46)⟩,⟨Z954,(R u101 Z2313 101),Z3967,Z954⟩,⟨(R u57 Z1242 57),(R Z2697 u124 124),(R Z4046 u56 56),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z364 71),Z1564,(R u121 Z3138 121),(R u71 Z364 71)⟩,⟨Z795,(R u101 Z1892 101),Z3875,Z795⟩,⟨Z1019,(R Z2430 u112 112),(R Z3987 u36 36),Z1019⟩,⟨(R (R Z1311 u28 28) u58 58),Z2790,(R Z4068 u32 32),(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
