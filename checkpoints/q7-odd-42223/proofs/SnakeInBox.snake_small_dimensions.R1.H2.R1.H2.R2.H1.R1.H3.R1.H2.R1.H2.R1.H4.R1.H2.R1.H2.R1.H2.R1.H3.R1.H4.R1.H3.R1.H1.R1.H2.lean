import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117659287601196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 119310502109321) (lf 1957999)) (node (node (lf 1433759) (lf 1597519) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 117112149942421) (lf 141304224522429)) (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 12416639129) (lf 139103053766869) (lf 3408183)) (node (lf 10805829783) (lf 140200551866543) (lf 1062977070778040516) (lf 12886007872))) (node (node (node (lf 13221568645) (lf 14362771542) (lf 13221568645) (lf 13221568645)) (lf 11879637129) (lf 1794255) (lf 132507192107185)) (node (node (lf 7674638256168252833928) (lf 13893173320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 9076798002144061571270) (lf 9445881521099734106302)) (node (lf 88520954912905) (lf 9224218816401005428890) (lf 69825498701915) (lf 3195211)) (node (lf 53330676293661) (lf 141300197744829) (lf 9076870068535266394278) (lf 2064391))) (node (node (node (lf 1630343) (lf 15302311990) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 15906480269) (lf 2023603)) (node (node (lf 117108525670547) (lf 1867983) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995733) (lf 123709622509781) (lf 141304224686305)) (node (lf 10404369013426501148690) (lf 139101174472885) (lf 1843297) (lf 3457383)) (node (lf 123708011454609) (lf 42336097181701) (lf 15638241481) (lf 15302066200))) (node (node (node (lf 112711552868493) (lf 16912957498) (lf 112711552868493) (lf 112711552868493)) (lf 6936768500368374268044) (lf 132505178579089) (lf 17114833147)) (node (node (lf 30238247673875) (lf 123159664394326) (lf 30238247673875) (lf 30238247673875)) (lf 135802505339063) (lf 6376087579) (lf 3260681)) (node (lf 103914654638235) (lf 69823350956079) (lf 9445746397716005191840) (lf 3416479)) (node (lf 11611185315) (lf 127008023060679) (lf 139104127639781) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 16107536428) (lf 1597573) (lf 1597573)) (lf 12282290339) (lf 8560262138234951729288) (lf 132507192090855)) (node (node (lf 3288604689) (lf 14362894422) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 121510330671253) (lf 1153060609606779068)) (node (lf 7896026205551489900678) (lf 12953526425) (lf 139103322218709) (lf 3359035)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 1062977070777794724) (lf 1105999))) (node (node (node (lf 11074183301) (lf 1966260) (lf 11074183301) (lf 11074183301)) (lf 15637717129) (lf 1925339) (lf 141303419347121)) (node (node (lf 10403094675) (lf 15302459464) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 9076798002144061472918) (lf 9408965512754617893054)) (node (lf 119307817394313) (lf 35738222026781) (lf 123710025195735) (lf 3424599)) (node (lf 88521357631641) (lf 141300197728433) (lf 9076870067985174806694) (lf 94568200896536))) (node (node (node (lf 9739988966106397196292) (lf 139650191573046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167022243) (lf 778319) (lf 1859795)) (node (node (lf 117108525703317) (lf 1966287) (lf 117108525703317) (lf 117108525703317)) (lf 101716973625493) (lf 123709622509721) (lf 1157564759124345056)) (node (lf 120407060603027) (lf 139100905971885) (lf 106390194929471083827036192) (lf 3285391)) (node (lf 1335331) (lf 117111478853765) (lf 7449960491) (lf 139648178307096))) (node (node (node (lf 774704907479523460) (lf 109964048269376) (lf 774704907479523460) (lf 774704907479523460)) (lf 8707709976289488437388) (lf 8855446076609906966728) (lf 17114816747)) (node (node (lf 47832447000599) (lf 16913186902) (lf 47832447000599) (lf 47832447000599)) (lf 135802505322663) (lf 14832853147) (lf 3293455)) (node (lf 103914654638229) (lf 106115691405495) (lf 15772459235) (lf 3473791)) (node (lf 125906229436579) (lf 1646665) (lf 132507057823949) (lf 16107405340)))) (node (node (node (node (lf 1597587) (lf 12483723322) (lf 1597587) (lf 1597587)) (lf 15503646887) (lf 745549) (lf 140203907735727)) (node (node (lf 10805715085) (lf 1867971) (lf 10805715085) (lf 10805715085)) (lf 35737416605713) (lf 990909030104334484) (lf 1720445434923434078)) (node (lf 10330573015638421454856) (lf 1414164371881811994) (lf 139103053717709) (lf 3375425)) (node (lf 14966841503) (lf 11806492703664705601584) (lf 1612349146718330950) (lf 14362402902))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 1044931881714614408) (lf 14027432133) (lf 9445818464107210014896)) (node (node (lf 12013756563) (lf 139651399532616) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 6510288983) (lf 70927023611969)) (node (lf 7969822190145161576596) (lf 139101174472891) (lf 140202833862815) (lf 3277151)) (node (lf 123705863954585) (lf 9445602264933327044768) (lf 132506789404901) (lf 105563317338136))) (node (node (node (lf 13490004101) (lf 12482895930) (lf 13490004101) (lf 13490004101)) (lf 1053944578930204834) (lf 1827023) (lf 17114783975)) (node (node (lf 99516339626117) (lf 17047347326) (lf 99516339626117) (lf 99516339626117)) (lf 828761849185206420) (lf 119311307448473) (lf 3195139)) (node (lf 837756402579759250) (lf 9298023808194401632412) (lf 123709890961617) (lf 3375481)) (node (lf 12013838499) (lf 125908377182341) (lf 15906726059) (lf 102265050841116))) (node (node (node (lf 647199) (lf 117660629778496) (lf 647199) (lf 647199)) (lf 7449468971) (lf 14698586323) (lf 16846119099)) (node (node (lf 84023517546408279781031942) (lf 16913268832) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9076653869361651925142) (lf 14698569883) (lf 3375385)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 15772442787) (lf 10469212167)) (node (lf 12148056197) (lf 114912455614661) (lf 139104127590605) (lf 100067101294636)))) (node (node (node (node (lf 1409359877) (lf 13423247432) (lf 1409359877) (lf 1409359877)) (lf 11879637157) (lf 1695949) (lf 9372026984762365821102)) (node (node (lf 14026940553) (lf 2064451) (lf 14026940553) (lf 14026940553)) (lf 16174686383) (lf 1540282755513507862) (lf 141304358953151)) (node (lf 119307280507029) (lf 7010609527555859234970) (lf 8265136760400524181660) (lf 3547567)) (node (lf 53330676293663) (lf 11806492703664571285536) (lf 131407143526599) (lf 1867911))) (node (node (node (lf 581639) (lf 13893025846) (lf 581639) (lf 581639)) (lf 1400875) (lf 15906480325) (lf 9445818463007429755056)) (node (node (lf 86321931657363) (lf 14362992726) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 5973401625) (lf 141304359002305)) (node (lf 1269787) (lf 103916399599773) (lf 8265145767599913156766) (lf 3440993)) (node (lf 123705863938193) (lf 1630403) (lf 16175145191) (lf 13892780056))) (node (node (node (lf 13490135177) (lf 123157785346106) (lf 13490135177) (lf 13490135177)) (lf 26941055131661) (lf 53331750363153) (lf 16577781943)) (node (node (lf 6641530511650192507012) (lf 15436775526) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 170428463505446) (lf 977398781112287384) (lf 3449251)) (node (lf 1286173) (lf 35738356244511) (lf 123709622460577) (lf 3506553)) (node (lf 15235080355) (lf 8412670172895966150788) (lf 15772442795) (lf 109961632350236))) (node (node (node (lf 1302673) (lf 16107700288) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 14698569875) (lf 139105067180253)) (node (node (lf 100615985504407) (lf 2064612) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719541) (lf 53332555816989) (lf 3195163)) (node (lf 1302559) (lf 140200686117023) (lf 130307497681093) (lf 1474695)) (node (lf 125906229502117) (lf 119311039013063) (lf 9298240007368016167084) (lf 13087637548))))) (node (node (node (node (node (lf 1106053) (lf 123156845821996) (lf 1106053) (lf 1106053)) (lf 56628540137507) (lf 8560262142083443769540) (lf 69826438324327)) (node (node (lf 927837191354318982) (lf 1736771) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 121510599237829) (lf 139104127525053)) (node (node (lf 118209782210711) (lf 2064624) (lf 118209782210711) (lf 118209782210711)) (lf 12953526453) (lf 121510733455517) (lf 3424567)) (node (lf 12819112095) (lf 140200551866527) (lf 1062977070778040484) (lf 1597447))) (node (node (node (lf 10000375941) (lf 15033860192) (lf 10000375941) (lf 10000375941)) (lf 15637815463) (lf 1925327) (lf 132507192074417)) (node (node (lf 1204243) (lf 14228717640) (lf 1204243) (lf 1204243)) (lf 16174817457) (lf 8191327264458147414166) (lf 9445881521099733975230)) (node (lf 101715094446217) (lf 9224227823600260169882) (lf 69825498701911) (lf 3244363)) (node (lf 35736342700049) (lf 141300197744825) (lf 8781695141208057757862) (lf 2064519))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 8707854109071898083468) (lf 2056419)) (node (node (lf 117110136283283) (lf 15435874383) (lf 117110136283283) (lf 117110136283283)) (lf 99517816152213) (lf 119311441764553) (lf 141304224686273)) (node (lf 87421711769747) (lf 139101174472877) (lf 106390194929471084095537232) (lf 3506535)) (node (lf 7084274890716363292816) (lf 117111747322053) (lf 16175145161) (lf 126454038577176))) (node (node (node (lf 95118293049477) (lf 139650460008506) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486564) (lf 132506252353737) (lf 16980599019)) (node (node (lf 47830433718291) (lf 15302574166) (lf 47830433718291) (lf 47830433718291)) (lf 105015642841255) (lf 14967087323) (lf 3211535)) (node (lf 103914386186389) (lf 69823350956063) (lf 9445746397716005126304) (lf 3359103)) (node (lf 12148056227) (lf 7896134315035445444742) (lf 130307900350637) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 16912842796) (lf 1204359) (lf 1204359)) (lf 15503515811) (lf 8560262142083443769480) (lf 140203907735787)) (node (node (lf 5436088337) (lf 15033172035) (lf 5436088337) (lf 5436088337)) (lf 8781505959783715651750) (lf 990910679573217476) (lf 1139548160517701820)) (node (lf 7896026205551422750854) (lf 864792845495992472) (lf 123709890928797) (lf 3391803)) (node (lf 14966579355) (lf 9371810785588751483038) (lf 1892455) (lf 1695879))) (node (node (node (lf 13221666949) (lf 2064564) (lf 13221666949) (lf 13221666949)) (lf 15637881009) (lf 1053962173398220994) (lf 132507057660081)) (node (node (lf 12013707411) (lf 126457259802696) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 9076798001593970114710) (lf 2105473)) (node (lf 119309428072601) (lf 33539064438813) (lf 140202833862875) (lf 3473751)) (node (lf 106113677910173) (lf 7121298999747529801888) (lf 1908841) (lf 12080840728))) (node (node (node (lf 9731907717) (lf 105565599039546) (lf 9731907717) (lf 9731907717)) (lf 837765199746654370) (lf 909391) (lf 1859763)) (node (node (lf 99516071190661) (lf 2064463) (lf 99516071190661) (lf 99516071190661)) (lf 103915996881045) (lf 119311441666201) (lf 1157564759124213952)) (node (lf 120409073885339) (lf 139100905971869) (lf 106390194929469984315408416) (lf 3309935)) (node (lf 2886000675) (lf 125907571875973) (lf 16040960235) (lf 94568469331996))) (node (node (node (lf 918820095555379332) (lf 12885549120) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719399) (lf 8265082710607389065360) (lf 17114816731)) (node (node (lf 47832446984211) (lf 15302656096) (lf 47832446984211) (lf 47832446984211)) (lf 135801968320663) (lf 14967070931) (lf 3326223)) (node (lf 121508719763613) (lf 106115691405487) (lf 15369789603) (lf 3506559)) (node (lf 12148121765) (lf 57729796874311) (lf 132507057823917) (lf 16912711708)))) (node (node (node (node (lf 1597603) (lf 12886376512) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 745551) (lf 140203773485287)) (node (node (lf 11879456909) (lf 15435874371) (lf 11879456909) (lf 11879456909)) (lf 11879702701) (lf 990910679573102740) (lf 1720445434923434046)) (node (lf 10330573015638421438472) (lf 1414164371814563866) (lf 121510330736797) (lf 3440961)) (node (lf 1318945) (lf 11806492703664705601568) (lf 1612349146718330918) (lf 15033171975))) (node (node (node (lf 73735) (lf 13087719478) (lf 73735) (lf 73735)) (lf 1044936279761125512) (lf 14832771277) (lf 8892402629997261095088)) (node (node (lf 7748434236364146507923) (lf 1736783) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388643) (lf 53332287348761) (lf 8657838145)) (node (lf 7969822186296669536392) (lf 103916399665325) (lf 140202699612375) (lf 3318163)) (node (lf 123708011454623) (lf 9445602263833815416992) (lf 128108608659657) (lf 13087473688))) (node (node (node (lf 10268844169) (lf 13893058618) (lf 10268844169) (lf 10268844169)) (lf 1053944579064422562) (lf 1958095) (lf 17114783959)) (node (node (lf 117108525670533) (lf 14363033686) (lf 117108525670533) (lf 117108525670533)) (lf 846776247694688404) (lf 123709622395033) (lf 3227907)) (node (lf 981871590655615122) (lf 9298010295745849426076) (lf 123709890961569) (lf 3424633)) (node (lf 15235063971) (lf 7822338331541218279556) (lf 16040943843) (lf 105563585773596))) (node (node (node (lf 647215) (lf 123158187999296) (lf 647215) (lf 647215)) (lf 7449468967) (lf 14295916691) (lf 141304224768237)) (node (node (lf 87421443301523) (lf 139653010145376) (lf 87421443301523) (lf 87421443301523)) (lf 9076626847213796245654) (lf 16846119067) (lf 3424537)) (node (lf 8117414157133615939724) (lf 106115691372703) (lf 8634112179769926238370) (lf 10470088732)) (node (lf 15369412773) (lf 119310502125765) (lf 139104127590573) (lf 102266124582956)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1474639) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12416508069) (lf 1679555) (lf 9372022478413690945710)) (node (node (lf 11879587985) (lf 2064579) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 1540279456911376406) (lf 141304358756543)) (node (lf 88520954929289) (lf 9224227824150620029098) (lf 9298167940976811278492) (lf 3162439)) (node (lf 35736342732825) (lf 106115691421881) (lf 135805726941383) (lf 15435874311))) (node (node (node (lf 1122439) (lf 14228570166) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 13758931085) (lf 2056439)) (node (node (lf 99516071190675) (lf 15033172047) (lf 99516071190675) (lf 99516071190675)) (lf 6863008549520194945170) (lf 6510288969) (lf 141304358904033)) (node (lf 32437673631771) (lf 139100906021037) (lf 9371954918371161129118) (lf 3490145)) (node (lf 106113677861009) (lf 1728707) (lf 15638257865) (lf 14228324376))) (node (node (node (lf 7379382255801213173892) (lf 15302344762) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103915728511147) (lf 12396576851988690042896) (lf 16577650871)) (node (node (lf 7822122132367603810436) (lf 1966292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 170428463505430) (lf 1008925627905540248) (lf 3522821)) (node (lf 18143888236565) (lf 69823350956091) (lf 141302345441441) (lf 3539321)) (node (lf 12013887651) (lf 1630279) (lf 9224444023324234498218) (lf 10469629980))) (node (node (node (lf 1433745) (lf 16913006656) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 119311307530437) (lf 139105067180221)) (node (node (lf 118208171548823) (lf 17047519358) (lf 118208171548823) (lf 118208171548823)) (lf 12416639157) (lf 53332555702301) (lf 3522845)) (node (lf 2214846491) (lf 105015911309487) (lf 125909316706469) (lf 12214919222)) (node (lf 125905692565637) (lf 119311039013061) (lf 8855504637150434525356) (lf 109962706092076))))) (node (node (node (node (node (lf 1204357) (lf 15302230060) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 7969930299079227113608) (lf 69826438291503)) (node (node (lf 1187857) (lf 1736899) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 121510599237781) (lf 1153060609606910172)) (node (node (lf 6715326495144419672198) (lf 17047617662) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288703129) (lf 139103053766813) (lf 3506487)) (node (lf 14966595743) (lf 140200551833775) (lf 1044961022799544484) (lf 1597575))) (node (node (node (lf 11074117765) (lf 1867956) (lf 11074117765) (lf 11074117765)) (lf 15637733513) (lf 1794243) (lf 141303419347177)) (node (node (lf 1812127763) (lf 117661166649416) (lf 1812127763) (lf 1812127763)) (lf 16174686353) (lf 9076798002144061571222) (lf 9445881521099197104318)) (node (lf 119307280490633) (lf 1548349) (lf 69825364418591) (lf 3178833)) (node (lf 53330676293657) (lf 141300197744817) (lf 9076843046387410583718) (lf 17046757502))) (node (node (node (lf 40133852209157) (lf 16107618358) (lf 40133852209157) (lf 40133852209157)) (lf 129204227498147) (lf 663631) (lf 2056403)) (node (node (lf 86321931657349) (lf 15436734566) (lf 86321931657349) (lf 86321931657349)) (lf 103916265447589) (lf 119311441764505) (lf 141304224555201)) (node (lf 102815008792731) (lf 139101174472861) (lf 106390194929471084095537184) (lf 3178857)) (node (lf 8265006124671624773776) (lf 125907840344261) (lf 1080992019110461640) (lf 16107372568))) (node (node (node (lf 112710479093893) (lf 12885450816) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488486540) (lf 132505178546321) (lf 16980599003)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 100617327796375) (lf 14832853203) (lf 3244303)) (node (lf 121506572230805) (lf 69823216705591) (lf 9445746396616225063072) (lf 3383707)) (node (lf 15369281699) (lf 8486430125394151096454) (lf 139104127639725) (lf 15302098972)))) (node (node (node (node (lf 1335431) (lf 139649520484396) (lf 1335431) (lf 1335431)) (lf 12282355879) (lf 8560262142083443753096) (lf 140203907735783)) (node (node (lf 5436219409) (lf 15033983072) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 990910679573217428) (lf 1153060608667254972)) (node (lf 1253401) (lf 1531963) (lf 139103322218701) (lf 3440955)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 61029942616103) (lf 1736711))) (node (node (node (lf 13221798021) (lf 17047126142) (lf 13221798021) (lf 13221798021)) (lf 828759099600830600) (lf 1679437) (lf 141303419314385)) (node (node (lf 14161191059) (lf 16107765832) (lf 14161191059) (lf 14161191059)) (lf 12148170915) (lf 1777753) (lf 8658083937)) (node (lf 6789122479188201341064) (lf 35738221912093) (lf 140202833862871) (lf 3490135)) (node (lf 123705863954589) (lf 9445602264933595545776) (lf 7047274569) (lf 100065759117336))) (node (node (node (lf 10268778629) (lf 13087752250) (lf 10268778629) (lf 10268778629)) (lf 1053937981860438178) (lf 1712335) (lf 1728691)) (node (node (lf 117108257235077) (lf 2064591) (lf 117108257235077) (lf 117108257235077)) (lf 846777897163571364) (lf 123709622493385) (lf 1157564758318907584)) (node (lf 102815008776339) (lf 139100905906333) (lf 123710025212121) (lf 3482023)) (node (lf 11208532131) (lf 125908377247941) (lf 15906726115) (lf 12080873500))) (node (node (node (lf 918828891648401540) (lf 13893107776) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 8855446076609906966672) (lf 17114816699)) (node (node (lf 47832447049751) (lf 126458870415456) (lf 47832447049751) (lf 47832447049751)) (lf 7010591510958326464662) (lf 16846151899) (lf 3227927)) (node (lf 103914386137229) (lf 106115691405471) (lf 15772475619) (lf 3539327)) (node (lf 11611185285) (lf 99135754527527676485877828) (lf 139104396091597) (lf 139648446742556)))) (node (node (node (node (lf 873787397950718084) (lf 1474627) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 876623) (lf 140203773452463)) (node (node (lf 10805715081) (lf 15436636262) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 1761367) (lf 1720445434923302974)) (node (lf 88520954929301) (lf 105016045559979) (lf 139103053717661) (lf 3506497)) (node (lf 53328528793629) (lf 96718788228421268288176160) (lf 1612345848116068390) (lf 15033491552))) (node (node (node (lf 188423) (lf 109963377180726) (lf 188423) (lf 188423)) (lf 1044936280432230536) (lf 15906513101) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 1736911) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 5973401673) (lf 141304359002353)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 122610245099679) (lf 3342687)) (node (lf 88521223381137) (lf 581699) (lf 15638257893) (lf 109961363914776))) (node (node (node (lf 110511187435657) (lf 14228602938) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 1712209) (lf 17114783927)) (node (node (lf 117110136348821) (lf 15034122336) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 1008925627905638600) (lf 3252619)) (node (lf 981886983952629915) (lf 1564735) (lf 141302345474257) (lf 3449251)) (node (lf 11476983971) (lf 8412634141899923931268) (lf 16846282987) (lf 10469531676))) (node (node (node (lf 9961593105864873607174) (lf 15302393920) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 14698602707) (lf 141304224768221)) (node (node (lf 100615582834835) (lf 15436906598) (lf 100615582834835) (lf 100615582834835)) (lf 9076653869361651826838) (lf 9224371956933029675162) (lf 3490073)) (node (lf 8117414155484147122316) (lf 140200686117047) (lf 130307766132963) (lf 11543830572)) (node (lf 15369281669) (lf 128106595147973) (lf 130307497500845) (lf 105564659515436)))) (node (node (node (node (lf 10000343173) (lf 1695924) (lf 10000343173) (lf 10000343173)) (lf 11208532105) (lf 1794253) (lf 132507192107241)) (node (node (lf 14027071633) (lf 17047249022) (lf 14027071633) (lf 14027071633)) (lf 11879686289) (lf 122610110881991) (lf 140203773386943)) (node (lf 119307817394327) (lf 9224227824150620029082) (lf 1826911) (lf 3457353)) (node (lf 53328528777241) (lf 106115691421873) (lf 131407143297191) (lf 15436144742))) (node (node (node (lf 1237127) (lf 117659958689846) (lf 1237127) (lf 1237127)) (lf 58827831877675) (lf 15906611405) (lf 2023651)) (node (node (lf 117108257235091) (lf 15034081376) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447603) (lf 6510288921) (lf 141304358904001)) (node (lf 32437539397651) (lf 139100906021021) (lf 9371954918370892693662) (lf 3514795)) (node (lf 123705863905425) (lf 1859779) (lf 132506789388489) (lf 117657945423896))) (node (node (node (lf 86321394720901) (lf 126456320278586) (lf 86321394720901) (lf 86321394720901)) (lf 103915728511117) (lf 132505178579145) (lf 1144050110474928310)) (node (node (lf 7822230220957683957892) (lf 2064596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 170427993604118) (lf 1008925627771322520) (lf 3547567)) (node (lf 51129505521691) (lf 35738356211743) (lf 9445746397716005191888) (lf 3187075)) (node (lf 15235113123) (lf 56630687899719) (lf 132507057873125) (lf 13892812828))) (node (node (node (lf 1302663) (lf 139650862661696) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 121510330785989) (lf 141304224653533)) (node (node (lf 118209782161559) (lf 16108011622) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974297) (lf 123709890978005) (lf 3227943)) (node (lf 6375858207) (lf 105015911309471) (lf 128108474179749) (lf 12483354682)) (node (lf 125906229436549) (lf 114912455598217) (lf 9298240007368015970476) (lf 13892943916))))) (node (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (lf 10847144907794593103878) (lf 8560226109437932765320) (lf 13503516619794991923246)) (node (node (lf 5435957257) (lf 14362001475) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 119311307415701) (lf 1153060609606910140)) (node (node (lf 7895918115861830975622) (lf 17047715966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416622745) (lf 123709890928845) (lf 3522871)) (node (lf 10671579287) (lf 140200551833759) (lf 1062975421309026468) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 15436513382) (lf 13221601413) (lf 13221601413)) (lf 15637815461) (lf 1925315) (lf 132507057856721)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 9076770979996205891734) (lf 9445881518900173848766)) (node (lf 119309428007061) (lf 35738222026797) (lf 105785658223678075989245982) (lf 3359063)) (node (lf 53330676293649) (lf 106115557171361) (lf 9076870068535266164902) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 16912924726) (lf 40133852274697) (lf 40133852274697)) (lf 129205167038635) (lf 647239) (lf 2056371)) (node (node (lf 99516339658901) (lf 1966159) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447573) (lf 123709622509769) (lf 141303419248833)) (node (lf 102814874558611) (lf 103915996946589) (lf 106390194929471084095471648) (lf 3211631)) (node (lf 8265006124671624741008) (lf 125908377215173) (lf 1925227) (lf 16912678936))) (node (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (lf 8707709974640019669132) (lf 132506252353681) (lf 16980598971)) (node (node (lf 47830836387863) (lf 16107880534) (lf 47830836387863) (lf 47830836387863)) (lf 105015642742935) (lf 16846135515) (lf 3260687)) (node (lf 103914386186381) (lf 69823216705583) (lf 15504023779) (lf 3441023)) (node (lf 99517413499043) (lf 8486466157489704943750) (lf 139104396091621) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 12215287862) (lf 1335443) (lf 1335443)) (lf 15503581351) (lf 647245) (lf 132507192058031)) (node (node (lf 9731940489) (lf 1867843) (lf 9731940489) (lf 9731940489)) (lf 35737416622125) (lf 972894631594852500) (lf 2089087)) (node (lf 10330573015638421454868) (lf 1414164371881812010) (lf 139103322218653) (lf 3522875)) (node (lf 14966579351) (lf 1581121) (lf 57731273252903) (lf 1736839))) (node (node (node (lf 7231862348606289805445) (lf 102266795671606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044936280432230564) (lf 6241787981) (lf 9445818464107210014928)) (node (node (lf 10403111059) (lf 16913072200) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 53332287348809) (lf 8658083905)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 123710025162911) (lf 3539287)) (node (lf 106113677910169) (lf 9445602264933595545760) (lf 197919140266056) (lf 102264782405656))) (node (node (node (lf 110511187370117) (lf 109963645616186) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064430763) (lf 1695943) (lf 1126035161941164210)) (node (node (lf 117110136316053) (lf 17046683727) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571348) (lf 123709622493337) (lf 1157563658807279808)) (node (lf 120409073868947) (lf 7084401006900703232156) (lf 123710025212065) (lf 3252619)) (node (lf 11476967587) (lf 117111747289221) (lf 16846266603) (lf 100066027552796))) (node (node (node (lf 647185) (lf 14228652096) (lf 647185) (lf 647185)) (lf 7449485359) (lf 14430150867) (lf 16846250171)) (node (node (lf 84022336846697872777953286) (lf 16107962464) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 9076653869361651925158) (lf 14967070875) (lf 3277079)) (node (lf 8117288054694580748428) (lf 140200686117051) (lf 15504007331) (lf 10201653272)) (node (lf 15369347237) (lf 99135754527523827993837576) (lf 139104396091565) (lf 12081004588)))) (node (node (node (node (lf 1089541) (lf 1597620) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 8855513644349823500462)) (node (node (lf 11879456905) (lf 1966275) (lf 11879456905) (lf 11879456905)) (lf 12953460911) (lf 1540282755513507910) (lf 14093889002892771967038)) (node (lf 84122774184073) (lf 105016045559963) (lf 139103053652125) (lf 3522881)) (node (lf 35736342749209) (lf 11806492703664705503264) (lf 128108608413863) (lf 1867783))) (node (node (node (lf 319495) (lf 12214460470) (lf 319495) (lf 319495)) (lf 1044936280432214152) (lf 14832738501) (lf 9445818464106941382832)) (node (node (lf 15944596496403) (lf 14362001487) (lf 15944596496403) (lf 15944596496403)) (lf 12550824099) (lf 48934106505241) (lf 141304359002337)) (node (lf 7969822190145161560200) (lf 139100906021045) (lf 140202699612319) (lf 3375457)) (node (lf 123705863938201) (lf 1614019) (lf 132506789404873) (lf 10201194520))) (node (node (node (lf 13490069641) (lf 117660227125306) (lf 13490069641) (lf 13490069641)) (lf 26941055131685) (lf 53331750395977) (lf 16577781975)) (node (node (lf 117110136283269) (lf 1867988) (lf 117110136283269) (lf 117110136283269)) (lf 1499191) (lf 1008925627905638552) (lf 3350935)) (node (lf 981886983952621714) (lf 35738356244535) (lf 141302345441489) (lf 3473785)) (node (lf 12013854883) (lf 8412670170696942895236) (lf 16040943787) (lf 13087506460))) (node (node (node (lf 1187975) (lf 126456722931776) (lf 1187975) (lf 1187975)) (lf 11879702699) (lf 14430134419) (lf 141304224768189)) (node (node (lf 118207768879251) (lf 1966308) (lf 118207768879251) (lf 118207768879251)) (lf 9076653868811560468630) (lf 1810525) (lf 3522841)) (node (lf 8117414157133615890572) (lf 140200686117039) (lf 128108474425541) (lf 1474567)) (node (lf 99517413499013) (lf 110514274869385) (lf 139104127393965) (lf 11543273516)))) (node (node (node (node (lf 11074084997) (lf 1736884) (lf 11074084997) (lf 11074084997)) (lf 15637733541) (lf 1925325) (lf 132507192107217)) (node (node (lf 14027202705) (lf 13422420040) (lf 14027202705) (lf 14027202705)) (lf 16174686381) (lf 135804653084887) (lf 9445881521099734106334)) (node (lf 119307280507017) (lf 9224227824150619963546) (lf 53332690034775) (lf 3490121)) (node (lf 53328528777233) (lf 106115691421857) (lf 9076870068535266394310) (lf 1966215))) (node (node (node (lf 1368199) (lf 123157516910646) (lf 1368199) (lf 1368199)) (lf 96218878664867) (lf 14832738445) (lf 2023635)) (node (node (lf 99516339626131) (lf 1867855) (lf 99516339626131) (lf 99516339626131)) (lf 101716973740197) (lf 5973286937) (lf 141304358772929)) (node (lf 50031738724379) (lf 106115557138589) (lf 9371950412022486253726) (lf 3424615)) (node (lf 123708011454617) (lf 1613893) (lf 16175145189) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 16107651130) (lf 95118293082253) (lf 95118293082253)) (lf 130303739076749) (lf 132506252353741) (lf 206716776808536)) (node (node (lf 1237015) (lf 17047388286) (lf 1237015) (lf 1237015)) (lf 1396149973036613654) (lf 1794139) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 69823350956087) (lf 8302034753247350751392) (lf 3219847)) (node (lf 8338730055520019054755) (lf 98531217785703672605851654) (lf 139104396091627) (lf 14228357148))) (node (node (node (lf 1433735) (lf 13423370312) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 121510330785941) (lf 141304224653501)) (node (node (lf 100615985488019) (lf 16913317990) (lf 100615985488019) (lf 100615985488019)) (lf 12953526455) (lf 139103322218715) (lf 3359031)) (node (lf 10805829787) (lf 140200551866551) (lf 130307497435301) (lf 12885426183)) (node (lf 8412526040113556504708) (lf 128107668906181) (lf 9298240007367613317292) (lf 14228488236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x242641e84b1107d 0x1ef2485c3c70915 0x229a486c4b1097a 0x2292487c8e1096a) (w 0x243e48784b10976 0x147e27c851f0a89 0x934213c4270029 0x84411a4911839e)) (q (w 0x6b404149138b72 0xd0434349158372 0x1b4c3a78722922f 0xe22391c001082e) (w 0x10aa48cc07900f6 0xb6a48dc4ff0a1a 0x10aa48ec4ab01be 0x1c5a48fc5010a22))) (q (q (w 0x1b5436947178dba 0x1d7c37146d38002 0x600080750da2 0x1b463a987550e25) (w 0x18e236ac1d30ae5 0x16fc15282370132 0x1d9437f492183e6 0x193a492c7111247)) (q (w 0x7cc168492788f2 0x9940e782529253 0x17ac2c1492b84d2 0x17ac0fc8582925b) (w 0x24c60ea8216925f 0x1b5e03a86d70dd5 0xec2375c0d505a5 0x52499c2a3035e)))) (q (q (q (w 0x11cc24649358056 0x11bc2504937817a 0x24ee25c88a49273 0x1ca249ec7650e21) (w 0x1d5438147298eaa 0x24d249fc7670e07 0xb3416a82af055a 0x24d62c285830cfe)) (q (w 0x12924a0c5150d15 0x35c00a494388de 0x7f400a49458186 0x66c1cc494783d2) (w 0x161c16484909293 0x19cc33a842b079a 0x190c32286630cca 0x252e29185448ceb))) (q (q (w 0x12624a6c2fb1031 0x4124a7c6df0e4e 0x524a8c187015e 0x22b24a9c2af055a) (w 0x16d42d049558bce 0x254c32749578ace 0x15a42c383d108fa 0x163432f4959923e)) (q (w 0x1d8c3a982d90d26 0x1c4c36f86d90dfe 0xc941c986d98e22 0x159c34588ab0dbf) (w 0x16fc0f9858312b2 0x21a425e81a506be 0x1ad436188a71162 0x1e1c3da88ad0d82))))) (q (q (q (q (w 0x25544a688350d56 0x228440c88a30cea 0x19d640c830710fe 0x22b23a9c7550ea5) (w 0x7cc2c1894d8b7e 0x20644aa86750c7a 0x199c32746759152 0x256e3b2876292ab)) (q (w 0x1cfa383c6dd0e0d 0x24f43b1473f8eaa 0x22a249ec6930ec7 0x30c00a494d929a) (w 0x192c2b583d105a2 0x179c0f989350b12 0x253433a88190f0e 0x22b443f88a91146))) (q (q (w 0xabc06182ce8ceb 0x257623784a6926b 0x1c5439dc73d0e75 0x22ba4afc5450e2b) (w 0x198434346758cea 0x258e28a868892c3 0x25961c9892505b5 0x259e324847b0b09)) (q (w 0x41a4b4c64105a1 0x25ae17782f3031a 0x105c371875f0e41 0x1d94378496d80ea) (w 0x1a5237fc10f0dfe 0x1904167496f86ca 0x15c43274971819e 0x25d64ad873692e7)))) (q (q (q (w 0x24f41c849778d22 0xc1c0f98232927b 0x134409949798b82 0x16f4414497b819e) (w 0xa8c318497d904a 0x260635b887292ff 0x2136426877d0029 0x524c1c4730165)) (q (w 0x22d40414985817a 0x7cc45449878f1e 0x221400a49899032 0x262e0f58804910b) (w 0x4ca4c6c6470d15 0x8c24c7c4d1017a 0xb3a4c8c1ef0b82 0xb3a4c9c2af0176))) (q (q (w 0x30c4c149958682 0x1be63af86f8932f 0x12924ccc4d10269 0x2614247499b8ca6) (w 0x247a4c2c6490ad6 0x2676343868d0cc6 0xb324cfc4710919 0x78c16649a1855a)) (q (w 0x8d40e681fe9347 0xa5c04141ff846e 0x1bee36e86fa934b 0x269e14b820d0469) (w 0x20a4d4c37105d9 0x26b613d89ab8306 0x26be10482b305d9 0xdc44d8c64105e9)))))) (q (q (q (q (q (w 0x20a4d4c20d1352 0xee4204436d86da 0x8b24d9c015076e 0xacc17949b58412) (w 0xf1c2c249b78412 0xbc431d831c9373 0x26f636883989377 0x26fe1f08657094d)) (q (w 0x1a124e0c60d0d41 0xd2416649c38cc2 0x10e421b8684938b 0x19541c382f0938f) (w 0x272e2f385829393 0x160a4e6c1e71389 0x79c16949cf8be6 0x16024e9c34913a3))) (q (q (w 0x79411949d58ace 0x2766140808293af 0x276e14f81ef046d 0x20a4eec24304c5) (w 0x82417949df841a 0x8d40e6823693c3 0xddc1bc808293c7 0x14541a2868893cb)) (q (w 0x27a6332842a93cf 0x192424649eb8cc6 0x8341bd82ec93db 0x27c61bf82f093df) (w 0x27624f9c2930105 0x276618e83210306 0xdb24fac5230d29 0xdf44dd436d86d6)))) (q (q (q (w 0x241a4ddc2b1028a 0x12324fbc6670cda 0x3244fcc51508de 0xd7c4fb831c93f7) (w 0x90c19049fd86aa 0x28062f3887893ff 0xe0e1c083830105 0x2182501c65505e1)) (q (w 0xdec18d4a05864e 0x28260f982d2940f 0x12aa505c56b0b05 0x1ae44b04a0d87c2) (w 0x283e32d82f092c3 0x1602508c6430d15 0x9045034a13878e 0x5141be831c940f))) (q (q (w 0x281e5038083142b 0x235250bc36505b5 0xfb250cc8db0d82 0x14ea043c3ef010e) (w 0x27a250dc18b09de 0x1a3434485df0bda 0xc7427786a893d3 0xf9c2dd83e2943b)) (q (w 0x288618483b0943f 0xa9e153829b0105 0x2702511c5c30c71 0xf2420449c18cc2) (w 0x3342474a25809e 0x28a62b48580944f 0xa640414a2b8bba 0x28be0f28582945b))))) (q (q (q (q (w 0x18ba518c4710915 0x28d63058a338bbe 0x161251bc5e70fd1 0x160a51cc1f507a2) (w 0x16cc2c24a3b946e 0x1a2251ec567078e 0x16c43f44a3f8682 0x290e1a089609483)) (q (w 0x1fac51d8a410fc9 0x1f9251dc7e50ace 0x28ee51d87cd03e6 0x1faa520c4710921) (w 0x1242522c7e5146e 0x19242b58959128a 0x29142c3863d0c86 0x1f343ee87d70ee6))) (q (q (w 0x25163ef87e50fd6 0x12fc24680cf0f4d 0x25663ef87cd095a 0x12d44ac846f0fc1) (w 0x16b434286ab0cbe 0x28ec3f383c70fb2 0x1f7c3f283cd13d6 0x25663eb87dd0fd6)) (q (w 0xd0432f86b30fa5 0x12243f182d30976 0xf444a987eb0a12 0x16b43e687730fae) (w 0x1f7c4a283c70fb2 0x1f6651d87e70fca 0x25143ec8a3712b1 0x1f940f987e50fd6)))) (q (q (q (w 0xf3424547d98f9a 0x61404d8082928b 0x25660fa823292a7 0x28860dd82a11441) (w 0x2902393c7650e4d 0x10dc4f54a378a02 0xf4a4f4c9e90d0e 0x12fc32f4a3b8902)) (q (w 0x291607e82f29483 0x161421c802107a5 0x28e40fa82330b06 0x159c2da8a2e948f) (w 0x29261e58584945f 0x190c2b4891b0d09 0x1d6439e86f49237 0x55a37ac65f021e))) (q (q (w 0x1b044824a4b830e 0x8241774a4d91e6 0x294608d822c949f 0x5da529c2a30c71) (w 0xc041784a558882 0x16d42c14a5781fa 0x296e07e82f094b3 0x129a525c0af1495)) (q (w 0x66c1c94a5d81fa 0xbca530c32914bf 0x16c42c14a638202 0x299e0fc82d294cb) (w 0x29a60f983030599 0x1b0c4824a6b8c8e 0x6844de865e94db 0x84417749bd8d66))))))) (q (q (q (q (q (q (w 0x29c613b824e94df 0x1242539c18b02ad 0x49e322848b024e 0x29d61a580d5059d) (w 0x29de1a080cf059d 0x12442c382cb1059 0x190c2f883cd133a 0x237c48f89eb0c8a)) (q (w 0x19844688663113a 0x1d24cec66111f6 0x1b7437b46e38dc6 0x20b406189468dbb) (w 0x190c1e685870922 0x247c4f587a50c8a 0x2344331889d11be 0x19ce4ce86730cc2))) (q (q (w 0x23ea37bc35714c1 0x1d54379491f8ce6 0x1d5607482da8de7 0x24a3c20912d5) (w 0x1d52070c0e501c2 0x193424740e5924a 0xd5c43149eb85a2 0x8741684a798726)) (q (w 0xa144d54a7b85da 0x13d24d5c2f305e2 0x130c2464a7d8a02 0x177c4824a7f88de) (w 0x2a0e28a848c9503 0xb4a542c4c313f1 0xe4a543c2ab0666 0xb52492c755124a)))) (q (q (q (w 0x48402d4a898606 0x14ea545c095003a 0x2a3625384a908ea 0x1a124d4c2ff1351) (w 0x2a4631d8a8f8bda 0x8d2549c0590469 0x2a5e1528a9580ae 0x98254cc14702e1)) (q (w 0x160a54dc1e10486 0x175c1264a9d83ea 0x159c2b4861a953f 0x2a8e3be80829543) (w 0x2562552c0df0949 0x18542d0495980a2 0x113431b4615841e 0x18ec3524aa788a6))) (q (q (w 0x14c05046a58d4e 0x2aa644b842a8d4f 0x2aae24d87270ea1 0x20a556c0fd0269) (w 0x185a557c385070e 0x191c2ea82ef0422 0x195435286a308a6 0x269615089a48bab)) (q (w 0x2ac61b983710105 0x139627284e30941 0x1622559c20d05dd 0x3e44ef4ab58b7e) (w 0x16124efc2f105de 0x3dc2524ab78042 0x2aee02b80a09573 0xc721ecc3b707b1))))) (q (q (q (q (w 0xc6255ec4e709d2 0x1b9a18cc31f0c8e 0x18fc254431f8e92 0x7bc2c444a38946) (w 0x195c4ab44a98bd6 0x255e2df87e88dcf 0x4b255fc5bf0c71 0x17ac2c44ac180a6)) (q (w 0x2b16026812c9587 0x2b1e219843d0c69 0x2b2633782470635 0x128a551c8531545) (w 0x10fc1324acb81fa 0x138c3514acd887a 0x191c3514acf89ce 0x196c08182f095a3))) (q (q (w 0x2b564ad875095a7 0x181c390875f0e8d 0x19bc18d4417882e 0x1d1e121831a8e43) (w 0x27ca3afc56b03bd 0x26c4d649f3853a 0x1c263b28708935b 0x8b2387c7190e1d)) (q (w 0x18f42c347658096 0xc7e18f807495af 0x2b6642e85ad109d 0x286a4a8c03d12a1) (w 0xec5454a1b88a2 0x247e330891e9517 0xf9254fc283153d 0x114c30d43e58772)))) (q (q (q (w 0xf8e1dc83e28c37 0x14f21f3c3b907cd 0x114429c453d88a2 0x14fe228853e8a73) (w 0x1b522b9c3bd0ae5 0x114c30c46d5877a 0xf5e1db83d68c33 0x14ea1eac3b707a9)) (q (w 0xfc10b453b88a2 0x185e2298616842f 0x422498c27f1261 0xf40824109807a) (w 0x42e01e810a820b 0x11a2083c03d020d 0x11342364469889a 0x11ae226846a88db))) (q (q (w 0xf4a02dc03b00b5 0xab44e643d3876e 0x254e2288952939b 0x3c2550c4531541) (w 0xe41ef40f1806a 0xce01980488073 0x181a024c4490a4d 0x111422d43df8896)) (q (w 0x81e01b820688b7 0x25e2077c03501dd 0xbfc4d3452780b2 0x25e62df89da8c0f) (w 0x27ba4d3c2ad13a5 0xee450f49d38562 0x27be35a8a3493b7 0x28ea50fc4d11449)))))) (q (q (q (q (q (w 0x11c453e4a25876e 0x18563288614946b 0x24ca51dc5c3152d 0xef448d49338612) (w 0x26161de89849237 0x27a250ec6711439 0x112c20b49e9876e 0x281e1588a06882f)) (q (w 0x382523c009148d 0xc044ef40e1806a 0x6e36d801a93bf 0x1d236dc6e500e9) (w 0x1d3438e40758dd2 0x1ba63a687408dcb 0x1cb238ec73d0e3d 0x1d84385471f8e7a))) (q (q (w 0x6e38c801a8e17 0x1bb238cc75d0e35 0x1d3c37e46ed8e9e 0x1b863a486e08dfb) (w 0x5203ac73300e9 0xedc00a43bd877a 0x106e20d8014876f 0x521ddc3bb0029)) (q (w 0x109400a43b98772 0x1c6e3c18014884b 0x52396c8810029 0x1fe400a473390fe) (w 0x1d0644e80148e7b 0x523a4c8910029 0x225400a474d8fae 0x1d7644480148e9f)))) (q (q (q (w 0x523b0c8170029 0x20cc00a478390ce 0x1ece3d980148faf 0x523fcc89b0029) (w 0x225c00a4817911a 0x46008842a802b 0x10aa004c0090855 0x1e1421540138026)) (q (w 0x111c1da80388857 0xf9622783e48073 0xf9a1f1c44f07c5 0xfc49843e7889e) (w 0xee602083b88f0b 0x1cb2018c0310e35 0x1e2c215471b8f12 0x1cb622789da8857))) (q (q (w 0x28d23c4c02b1449 0x1e1c39948338cca 0x1cf63ba873c8e67 0x1d223a0c7a50e81) (w 0x1dcc3a647498f32 0x1d3e3ce874e8e9b 0x22123aec7910eb9 0x1de43b047738f1e)) (q (w 0x1e0e3c087828ec3 0x1eca3c7c77b0fad 0x1e8c3fc476f8ede 0x1f5e3ca88168f67) (w 0x281a00ac79f0029 0xedc24847f98672 0x219e0088772902f 0x169a43fc14f0849))))) (q (q (q (q (w 0xc822d1c5a30c7a 0x19c4212887f0572 0x221632684909103 0x2204444c2b70641) (w 0x2ca440c4e90ce2 0xae423980f3029a 0x223602580a081e7 0x2246338887f0639)) (q (w 0x225621e84390921 0x225e15c82b70849 0xf9244dc5690c9d 0x227625184a50cae) (w 0x24c625a84bf0f79 0x24c6498893b0f69 0x13d245cc4b11171 0x12f43b7493b8ce2))) (q (q (w 0x12e43ae49db8fae 0x22e445e4a078ede 0xae456480109173 0x90c3908012944b) (w 0x274c0298082946b 0x2f407a80f3025a 0x14c14e822c94fb 0xbbc07c837b0106)) (q (w 0x8240ef863d05e6 0x2a5e158824303c2 0x222c45d87930001 0x8c4091822e8003) (w 0x2b26322848c8247 0x2b6e194832d0fe5 0x16142c1843907a5 0x1f2c19387d095bb)))) (q (q (q (w 0x1c7c24d4adb95b6 0x219e009886695bf 0x2b8600980110e99 0x2b8e00980111099) (w 0x2b9600980110edd 0x2b9e00880130e79 0x198c33285f70011 0xb3a574c6890d1a)) (q (w 0x1eca575c2af017e 0x243c14aed855a 0x1d82577c0130022 0x2bc600980110012) (w 0x1a242ef85ed0cca 0x1d22579c81d0d1a 0x245734af58022 0x1ff440485ed15cf))) (q (q (w 0x2be62f7868c95ef 0x2bee0c4819109e9 0x193a571c00915c5 0xa1c30c4afd83a6) (w 0x20f257fc59f0b4a 0x1c06d4b0193ea 0x443c74b03801e 0x20e641c80130012)) (q (w 0x2bc2582c5cb0c2d 0xd6c4fa4af1903a 0x17c42f08af0960f 0x2b860048ae09613) (w 0x1a22577c86d15dd 0xd6c5304b0b8696 0x219e0048866961b 0x2c3e33185e10d15)))))))) (q (q (q (q (q (q (q (w 0x2c4609c851d09e9 0x2c4e1e285b30b01 0x1a5258ac0df021d 0x18042d04b1786b6) (w 0x284650885869633 0x204a58dc5f30d15 0x29b258ec82d0d72 0x1ad443c4a6d8d72)) (q (w 0x231a58fca6d10fa 0x23ba590c8bb0d82 0x1522591c6c50d86 0x193a592c4450892) (w 0x197a593c3bb077a 0x17cc47b4b298ea6 0xd241a587ca9657 0x1adc35a88ee965b))) (q (q (w 0x21f2526ca4d165f 0x1b1447949819302 0xbe416746c58d72 0xd2c3e94b318552) (w 0x6841c94b338682 0x19945724b358652 0xb32572c7b90cc6 0x2bc259bc2a905f2)) (q (w 0x201259cc6630cca 0x2caa59dc8090bce 0x179c4124b2b8bde 0x2457a4b3d9052) (w 0x23dc46085ed0026 0x2aa64648aa895eb 0x2aa259fc5e70be2 0x21e25a0c5ef0bee)))) (q (q (q (w 0x2bd25a1caef0bda 0x179c3424af5967e 0x1ee40048ae4968b 0x219a3dcc6650cc6) (w 0x6941c94867916a 0x2400887b295cb 0xe4a5a3c8cd0026 0x15ac2c34197832e)) (q (w 0x283632b8a0c9693 0x25b25a5c4750c9d 0x1e5e45f888f0f2e 0x150a5a6c2af0f1d) (w 0x280a5a7c4450892 0x1aec47d4a0386ea 0x5235dc8f711d6 0x2d4616982af055a))) (q (q (w 0x1a4a189c3650625 0x84c2d04b5386ca 0x2d562db86590ade 0x1dc63b887d512d9) (w 0x1f5630586690d3d 0x1dca0bdc17b0621 0xe4a5abc0d1017e 0x24ba0bdc35902f6)) (q (w 0x2fc16943598ace 0x11dc4df4b59868e 0x3443c74b5b8202 0x25dc2a14b5d8f9e) (w 0x2d7e2b5892e92ef 0x1a425b0c1f91585 0x19242474b638a46 0x2d9e296893896cb))))) (q (q (q (q (w 0x2d961e38b650b09 0x1c145b4c71f0931 0xacc15a83b696d7 0xaa417e82f296db) (w 0x2dc601583d496df 0x2b925b9c1810209 0xa945164b758d62 0x7560ea824c945b)) (q (w 0x7523a3c2b70e8d 0x117422141d584fe 0xa1414386a096ef 0x6660cc839296f3) (w 0x161c5bdc3d1076d 0xb4c32582af055a 0x2dfe268848e96fb 0x217c5c0c5bf1395))) (q (q (w 0x2e160f98a889707 0x204442d88610682 0x2b8c1e88a36970f 0xab42f085f1109a) (w 0x1df41698b7d055e 0x26f23bec1f310a6 0x26745a249bd8976 0x217c2b38b809713)) (q (w 0x1c5c5ba4ad995b2 0x2164431875b06be 0x1aac36086b50cbe 0x1ebc4178b45097e) (w 0x2b8c18382fb0a02 0x190c325856905a2 0x7cc429885f1702 0xf3442781f315b2)))) (q (q (q (w 0x15a45714ad9878e 0x214c34185110b0e 0x12443248b829717 0x2b6451b81f31716) (w 0x2e1c425877d064a 0x1df6408885b10c2 0x2b6606f851d1139 0x2dea5c3c5670b49)) (q (w 0xb444f582af055a 0x2dee0f8842693d7 0x16225c5c71f0e85 0x190c2c04b8d886e) (w 0x27a62f3868713d2 0x21525c7c95b13e9 0x674087477d8efa 0xab417d89469723))) (q (q (w 0x2e561a08a689727 0x35c426856b1705 0x215440881f30186 0x1df63be886110b6) (w 0x2e0e1e880290b11 0x185a5cbc1850a7d 0x1c7c24b4b998512 0x16445cec7431737)) (q (w 0x19942808688973f 0x2e8e01683d29743 0x18e4317827d1541 0x18bc13e861a9543) (w 0xf245134ba58c72 0x2ea6280848c974f 0x33424780210265 0x2eb62b6864e9757)))))) (q (q (q (q (q (w 0x2ebe021828d0459 0x122a5d8c0c7059d 0x2e8c2c04bb388de 0x27160f589c49747) (w 0x2a34326819115a5 0x412546c4a3094e 0x129c250818f014e 0x1a2c3218582820b)) (q (w 0xf4c2f88437176b 0x2b4656882f0976f 0x94a5dcc46f1215 0x18c13482610ba2) (w 0xb4119425383da 0xa41194bbb8042 0x6145684bbd803a 0x15ac10b4ad18302))) (q (q (w 0x3242494bbf8ace 0x1a544ba85449783 0x44436e876c92eb 0x21325e1c1a513ea) (w 0xb725e2c2ad055e 0xf7424d872f0e0e 0x25b25e3c0e9096e 0x1ec02d4bc98c06)) (q (w 0x2f3602b84069797 0x2f3e34f81910d41 0x1c925e8c60d0ca2 0x116e22d80390e32) (w 0x1c96304856d0b41 0x2f4e1518303045d 0x2f5628b85ed0d15 0x27521acc5b106b1)))) (q (q (q (w 0x1642054bd78b62 0x1ad432889c097b3 0x9bc13585929383 0x1bf637e86da97b7) (w 0x2f7609b81810265 0x2f7e18080f90269 0x3f432d84c512b9 0x2f8e07a898e97c3)) (q (w 0x2ac404180f905e9 0xbd618482a1052e 0x2f9627c85210a89 0x2c9a5f3c3470dd5) (w 0x44004842b0576 0x11e405484f497d3 0x2fa60098be888f3 0x2682195c32b0621))) (q (q (w 0x194c5a549a183d2 0xa140ef4b4b8cd6 0x19c45a34beb8502 0xf842d34bed8cce) (w 0x2e7a2d3c6570b76 0x2e7e1ee84af0a46 0x2b82176c9b105d9 0xdfc1a847dd8fba)) (q (w 0x7941dc85a49363 0x298a570c56703ea 0x25c1194a63856a 0xacc1dc4097845e) (w 0x2fc601083d897df 0x4d25f9c59707c9 0xbca5fac131003a 0x1a8a5fbc2b30426))))) (q (q (q (q (w 0x41a5fcc52b0cd6 0x15c11b4bfb830e 0x2ff602c823680af 0x1e0a5ffc5cb0c35) (w 0xfc11a4c01855e 0xa041264c038076 0x122c06183b6980b 0x13dc4ba4c07891a)) (q (w 0x2cc619f8b309813 0x272a605c43907b1 0xcdc18e49cb83e6 0xb3a606c6670556) (w 0xab44d14c0f866a 0x78c0f887409347 0x304e0f989b89823 0x8da60ac43508d9))) (q (q (w 0x30660288c1783ea 0x1a4a60dc0ff1391 0x2fea1b0c3610c0a 0x84417940af815e) (w 0x1441e5840697f7 0x11cc053849080a3 0x307e3248490983b 0x293a610ca3901a6)) (q (w 0x7b411b4a4f8566 0x251a611c29d0096 0x174c32749478566 0x8bc00f8234984b) (w 0x2e2e5c5849a984f 0x30a6106838505dd 0x30ae01e803f05e5 0x123c246843707a9)))) (q (q (q (w 0x144c2818008985b 0x28e41e88c210ad2 0x78c0f883ba9843 0x30bc32682d0985f) (w 0x841164c3188e6 0x30d601583d29867 0xbba61bc1910955 0x260a61cc2f3031a)) (q (w 0x11642a44c3b81be 0x11dc08084aa88b3 0x30fe3938496987b 0x251a620c3d50921) (w 0x159c10b4947801e 0xac11b858504f2 0x310e003801d177a 0xbba622c64d0941))) (q (q (w 0x311e158820d06f6 0x312604b805b0465 0x2b4e5588ad30105 0x25aa1f1c04107c5) (w 0x1784343496b9856 0x2e1e2da8b869897 0x1d82626c1f50ec1 0x28a2627c0d30182)) (q (w 0x1602514c3c70b82 0x17044ac4c518b82 0x1d960f6876492b3 0x314e1b482b105dd) (w 0x31561088659170d 0xf2c0288c150b11 0x18f42c140518b82 0x315e393849a982b))))))) (q (q (q (q (q (q (w 0x10a44488c050641 0x53c15c800f000a 0xc840e7824c9123 0x443a041cf86d6) (w 0x2e421b5c8d10026 0x123a5c8c0e90966 0x2f740854c05878e 0x7c4168410b9756)) (q (w 0x85a62cc0cb1757 0x2b7213cc23704f2 0xd044f44c5b8c7a 0x2344004836a98bb) (w 0xf9602083e486d7 0x1cb21f3c04107cd 0xaac5e2472d8082 0x2fb63378bec978b))) (q (q (w 0x3ca5f9c03f17e5 0x214c57140f3817a 0x1ff63fe8ae695c7 0x2602573cb2b1675) (w 0x178459f46c58d8a 0x2cae2f28b409303 0x2f5a59dc0d516ad 0x196c61e4b3f8bce)) (q (w 0x298e32d8a629683 0x2c1a57bcb2b15ed 0x159c5894b078d62 0x2d5e1578b589627) (w 0x2972532c56714c9 0x19546144a5d8cb6 0x2f5e2e08c1896b3 0x22423b2c29d0ec9)))) (q (q (q (w 0xe1c56848918ce2 0x304e2e08c1295a3 0x2b824a3c00d128d 0x25645234ae18b6a) (w 0x26ae61589aa92b3 0x2a5a51ac2b71469 0x1f6c3b84a478602 0x2a5e0078b928ee3)) (q (w 0x142129c00704a5 0xc0453e405183ea 0xf5e5db83d694fb 0x17e62fc841f0bfd) (w 0x2b422ffc00b1121 0x3452348918caa 0x2a5e0068a96948f 0x2b0253ec00b14f9))) (q (q (w 0x14043424ac18612 0x16025c9c99d15a3 0x52c0ba4bb78c92 0x2c661008b189833) (w 0x30a62f485dd168d 0xe2a607c0c7181d 0x30e417781df0502 0xc7c37780f0987b)) (q (w 0x2ae623b8ab881e3 0x20e262fc5df0d0d 0x17443904c618bbe 0x318e0f882d48e43) (w 0x2222632c5dd0b05 0xc0c1d948898cde 0x31a60f8878e98cf 0x1a325a6c2ad1699))))) (q (q (q (q (w 0xa8c1d54c6b8bbe 0x31be124888898db 0x31c631b84350c61 0x2d72639c3d11109) (w 0x2d7616a82cd055a 0x52c338889713fd 0x199434549ff8672 0x20e263ac34d0be6)) (q (w 0xb6263bc5010a22 0x2440364c7986ca 0xb4a036c17102ea 0x10f4344498d931a) (w 0x144c2454c7b8d0e 0x2c0441f4c7d8786 0x31fe2fa80129603 0x4a5f3c1e717cd))) (q (q (w 0x176a640c5f70bca 0xe345f5828904be 0x222433781890ff2 0x4c1b683830ae2) (w 0xce415b806700be 0x90c006800713fe 0x1fe62f18c7e84bf 0x2a6a5f5c66712c5)) (q (w 0x5144f9c00d13e6 0x19c12f8a3498ff 0x3400389ff0672 0x28d621e817284bf) (w 0x2222641c0df0de9 0x90c12f801318fe 0xce4006800713fe 0x97c63f83189113)))) (q (q (q (w 0x28d218cc3390486 0x7844f98267028a 0x97c18c8a9b135a 0x222419c800d0486) (w 0x7940f085fa828b 0x99e18189a284bf 0xc662df82a3154d 0x10842118af51199)) (q (w 0x222617d82cc8673 0x27ce2df81f317a5 0x2cc24ffc0cf13d5 0x8c1344a3581aa) (w 0xffc1ea4a9b83da 0x1244246857d005a 0x2a9e0fc8a868afb 0x2cd2598c337059d))) (q (q (w 0x7ac5434bd386ae 0x31fe31e81de950f 0xb3a52dc65b14b5 0xbca642c2a905fa) (w 0x24e445a4c8781ea 0x113c22884ad1172 0xaa417e82d0889f 0x2324361831888a3)) (q (w 0x2e0218cc8c1119a 0x232432188b983e6 0x322640e88c1119a 0x7cc5be84890b11) (w 0x1e2c644868b0b7e 0x233445a83391192 0x23023c5c81d1182 0x197a5bec81d03e6)))))) (q (q (q (q (q (w 0xf1c22788a10b5a 0x1d4c2df8589182a 0x22f41ad8b350e26 0x1aac35a86c111a2) (w 0x214c18c886d116a 0x23341a587dd066e 0x10642108423103a 0x1e2c5be8a65118a)) (q (w 0xc6619c88c11192 0x114c18c85bf0c5d 0x230419c88c9089a 0xce65c787108633) (w 0xeea20cc0cb05a9 0x199c345442188e6 0x11360638c848847 0x5d20e7c1cf0639))) (q (q (w 0x125a227c0d100c6 0x16c116445387ba 0x207626289fe8f17 0x128a429c1f10831) (w 0xb41ea486d962a 0x196c1588a569143 0x22f61ab8390916b 0x1a2a226c34b0899)) (q (w 0x148c5b548c18676 0x23261548b94918b 0x1f72466c2b105e5 0x1f7628a85010a22) (w 0x1fac2898503168d 0x10bc2a4451391ba 0xf1c249442f8a8a 0x27fe02089b291a3)))) (q (q (q (w 0x295e40585eb1205 0x130c4854b1595ce 0x2dae276864e968f 0x2df604c809f0469) (w 0x32262b38b0f15fd 0x159c57089591891 0x12344e38b709917 0xac2464b718916)) (q (w 0xcf45f54c8d8916 0x322e2da8c8a97d7 0x44004842b164d 0x2452647c319157a) (w 0xc6404149158632 0xdb618c836c8107 0x246a4ecc31913b1 0xc64153491b8632))) (q (q (w 0x26ae18c89aa854f 0x27924efc31913bd 0xc641c149e58632 0x2abe18c8aae8707) (w 0x2ac24d6c3191359 0xc640094ab18632 0x291e18c8a468027 0x289253ec31914f9)) (q (w 0xc645744a258632 0x4618c801095d3 0x28b2004c3190011 0xc644f44a2d8632) (w 0x2a3618c8a8c93d3 0x2b4a610c3191841 0xc645f44ad38632 0xbd618c82f497d3))))) (q (q (q (q (w 0x32023fcc3190ff1 0xc6462e4c818632 0x269618c89a498bb 0x2d1a0a2c3190289) (w 0x159c496431988de 0x11f42c3492d83de 0x14445774c918c92 0x325630685a09927)) (q (w 0x325e46a850f0fbd 0xbb264cc99d12c5 0x129a64dc03d007e 0x18ba64ec03d0082) (w 0x2d1264fc5ed08ba 0x177c5a14ca18d6a 0xd3458d4b4390f2 0x19b4158864e9947))) (q (q (w 0x329e1e48492994b 0x131e26385091771 0x16224f8c2b113e1 0x193a5dcc3cd0bea) (w 0x17c44e14ca98ad6 0x1d3a656c5111957 0x32be00880130012 0x32c60088013076d)) (q (w 0xf441e68cb38856 0x2400987d6996b 0x4c3ae4cb78022 0x32aa65cc0090022) (w 0xad45f74cab8a1a 0x1444280836a97df 0x11bc2618c7c86d7 0x32ee106808298fb)))) (q (q (q (w 0x32f6334860b0d51 0x2e1a289c7dd0a25 0xbda65fc21117de 0x32da660c37f0562) (w 0x1ad43444cb78a22 0x28e465f864e9987 0x1242662c5b50ace 0x226a663c48d07e6)) (q (w 0x309c5f74cc98cd2 0x332e32582110b4a 0x1682666c5e10b0d 0x1a7a2d4c5a90e5a) (w 0x8b2396c6610d6e 0x2fd409989ad0052 0x16d44ac4ccf809a 0x2ef44d6812c92b3))) (q (q (w 0x84417682f31996 0x4da668c04d0602 0x15602a8cd3836a 0x12be46984af1145) (w 0x71266ac89b1969 0x1740174cd780f6 0x8244eb405d83ea 0x30ac55789de93af)) (q (w 0x336e3358cb499b3 0x18bc66ec09f0c61 0x2f0628a8bc099bf 0x1a1a670ca2d1225) (w 0x4c3a44ce38676 0x20a672c0090022 0x443b74ce7836a 0x33ae26289fa99d3))))))))) (q (q (q (q (q (q (q (q (w 0xe4a4e7c1ef139d 0x27c2354ced86aa 0x1ee62fb87b8813f 0x20a049c09302dd) (w 0x161a0d7c1bb035e 0xbd20fdc3d103f6 0x3e44e44cef8422 0x289e1e88a269393)) (q (w 0x33c6180821105d9 0x4a679c0990c65 0x33a267ac6690cd6 0x1444674c0090026) (w 0x8444ac8cbe99ef 0x27843a749598c96 0x263c09980cd17de 0x13145f083e500b2))) (q (q (w 0x2c9a4f0c30101fa 0x27e265fc0c301ae 0xb420349f981aa 0x198c5d64cf9803e) (w 0x15bc0f18c3c99f7 0x33f617d82110552 0x4040598a1b1681 0x6d44d54a1b88ee)) (q (w 0x2cd43b18b0699ff 0x2e406287728ec7 0x33fe08e8cfe9a03 0x2992681c6670d0d) (w 0x2cfc2f383d3005a 0x145c03281769a0b 0x19633286630012 0x341e40883270fdd)))) (q (q (q (w 0x12aa5fbc65917ed 0x3246804d098a76 0x342e2f786cc9a03 0x10ec1ea4d0d8d16) (w 0x19940328127196a 0x145406481770cc6 0x23a4583886080cb 0x34366868688824f)) (q (w 0x1f42687c4371a09 0x662688c7e1160e 0xcec58d419986c6 0x11660cf84589a27) (w 0x13441f18b871049 0x16e44144d15903e 0x2fdc3b0800319a2 0x84432c80fd14c6))) (q (q (w 0x84432c8d150602 0x3456670882899a3 0x23e40f481fd0f65 0x2c9a68cc2d11a2f) (w 0x321468dc0bb0196 0xaa461583370cce 0x7dc3eb4d1d85fa 0x348614485a89a3f)) (q (w 0x348e2b78bab0779 0x8445b7811908a1 0x78c5bd4d258cb2 0x16a414486191a4a) (w 0x46408f8ce11a46 0xbbc61c80fd01ea 0xbf4615821116de 0x2dee32c8cd10552))))) (q (q (q (q (w 0x2bc2668c50502e1 0x179c3664d238bda 0x125a692c68b0d12 0xed61da88870a46) (w 0x150a443c66719c5 0x73468e4ce388ae 0xb3c166811916de 0x347617e82a9066e)) (q (w 0x1f7c4e6832d0ffd 0x2ec06580cf0ee6 0x34424e6c325059e 0x2dba688c7d915aa) (w 0x33c08c8773039a 0xb3c16680bb0196 0x1daa693c2fd0552 0x30dc0414b9b9736))) (q (q (w 0x4b402680530776 0x33fc50d8209050a 0xc0461582f105e6 0xbb250dc0fd0cb6) (w 0x339a61bcc9b1976 0x32ee09681a98352 0x339e02981b50259 0x20c31486251805)) (q (w 0x258c4dd868b0d9a 0x14544e98667067a 0x18a61dd88168c4b 0x20841ee8b9b160d) (w 0x189240bc8191022 0x189618080c919ce 0x10bc5f2845912d9 0x1c9c0d083630e6e)))) (q (q (q (w 0x180c30287cd0d2a 0x2e7c3128b9b092e 0x1314410881707ba 0x209c40c881f0b5a) (w 0x12b43bb88151036 0x2082312c6b116f6 0x1894291881f098a 0x1894268881e8c4b)) (q (w 0x26ee40b88268c4b 0x26ee4dd85231041 0x28b411b89d71899 0x47c41288290b7e) (w 0x189401e80f501f2 0xf745cd46258602 0x1896312882a9737 0x2f9602680c51975))) (q (q (w 0x286a312c6251025 0x2f2250dc2a9018e 0x11642c98bdb02f2 0x1cec37483950716) (w 0x13e41928d1d0e2e 0x1db43b5876909f6 0x1a544ba8d2711ba 0x228c3ef85ad0342)) (q (w 0x2364459878d1106 0x164e1aa86b1095a 0xeec3b4c0cb05a1 0x14742558b41185e) (w 0x8041428a1b0b26 0x30ac17982f107ca 0x196c26284cb136e 0x164e154830116f6)))))) (q (q (q (q (q (w 0x1df23c6c35b10b5 0x238c19b8b9b160e 0xb3c25688f91312 0xc0406782d103e6) (w 0x18942c984d50552 0x220c29188e29107 0x33c16881f311ea 0xaa41808b7b09aa)) (q (w 0x1dca2c9c6250b26 0x275c16880bb0196 0xc0446b85c103e6 0x1344441c0590552) (w 0x1d722c9c6250b26 0x1dca4c4c1e303e2 0x1d2250dc1e303e2 0x78c5bdc1f103e6))) (q (q (w 0x464154830105a2 0x164e312859301ea 0x21bc43a80cf1251 0x78c0f887829793) (w 0xaa42c98bc897b7 0x2f5a2c9c3010c4a 0xf2c02e8051145a 0x1762c9882280a3)) (q (w 0x23aa312c4c511a9 0x33c1688bc983e6 0xaa4180862509aa 0x78c0f887d68c4b) (w 0x189426888d49807 0x1f3202ec59300ba 0x335c1c545938652 0x131446f46258306)))) (q (q (q (w 0xa4c14e8082989b 0x23ea65dc1e1045a 0x135406782d103e6 0x335c26888de99af) (w 0x3134180882d0552 0x2fbc52e405d80ba 0x11542a54c4d8c9a 0x1a2c68587ee99af)) (q (w 0x33fe192832d0d12 0x12c45838ad50cbd 0x2544d54ad58d62 0x196c07e81330262) (w 0x13e0278bee9a17 0x100a68ec3370599 0x2552693c3c70b7a 0x23346158b2703b2))) (q (q (w 0xac432d80fd08de 0xca44084d298cce 0x4cc02783e49a57 0x196c07e8a8d1a16) (w 0x10bc28f896c809f 0x204458388209a5b 0x34c611c81de9a5f 0x2a32649c5011925)) (q (w 0xcec3f74a8d81fa 0x7d407a8b269a67 0x6d44f18237026a 0x28540418a2d00a6) (w 0xac462386671856 0x26020dac5bf0602 0x349450ac6870a0a 0x217a623c667067a))))) (q (q (q (q (w 0x239c3668c4715aa 0xf9454685ab0b7e 0x6d2623c05d0602 0x12bc4dd41b5867a) (w 0x30ac0f28b26895f 0x27b432684731702 0x1454610848d1592 0x2a340da84af0192)) (q (w 0x1a220dac30107ca 0x12bc333833d142a 0x178465a44af8d9a 0x123456484710d0a) (w 0x12bc06485151782 0x2a3462381b50d9a 0x209402e830107ca 0x31405c89fe836b))) (q (q (w 0x4ca257c04f151a 0xe2a4ddc0f50172 0x1f403f8c9b119a 0x142466c03d007e) (w 0x12bc06283e717ba 0x26ec2e089d71366 0x6d4412830100b2 0x14618088cd00ba)) (q (w 0x1a5422c83631a59 0x30fc30186050e6e 0xf745cd81a1173e 0x20643e6890f0b5a) (w 0x1ddc40a881b104e 0x31641085230d62 0xc0402e83e5151a 0x15ec056864e836b)))) (q (q (q (w 0x2f5c11b840d01ba 0x22d44d589ad013a 0x3f409a82b10cce 0x3762e0830100b2) (w 0x834252895317ad 0xbc4176864d189a 0xc0402c80fd026a 0x2f5c4c78d28881b)) (q (w 0x103431289ad01ba 0x16407e8135119a 0x17402788250602 0x2744d5404f8602) (w 0x26cc5b680f5026a 0x275c20584090796 0x209402c83010b82 0x1440da804f07ce))) (q (q (w 0x13e18088cd00ba 0x207c028c0c91505 0x37602e804f0c7e 0x3120dac03b0265) (w 0x170420440c58cb6 0x1644128409878e 0xf9c02e881f018a 0x13e06e804f0cb6)) (q (w 0xee2062c0590811 0x298c67889b7199e 0x196418080fd151a 0x14c66940dd8422) (w 0x30e417782890106 0x1444f6864d0b52 0xc0440f80c90a2a 0x233406e82110cb2))))))) (q (q (q (q (q (q (w 0x17402783010cb2 0x84461c8d148813 0x3482206c3010cb2 0x14c3b080830ade) (w 0xbbc07a840d009a 0x196418082f31872 0xd6c604440d8422 0xac43b08811191a)) (q (w 0x103432682b50566 0x148c25887cd0342 0x374358881f1042 0x1741808659119a) (w 0x13e4098409009e 0x3764c780cd0771 0x13e411804f1055 0x2f7a204c5bf11ad))) (q (q (w 0x28b415280f91356 0x3d4099440d8602 0x278c5bd44af8176 0xaa4204840d046e) (w 0x77a206c301095e 0x293c2b58c3d062a 0x32c00a83158412 0xc040f982d1059a)) (q (w 0x12bc20688f70552 0x17418088cd009e 0xb440658adc881b 0x235c2d4c1f30b7e) (w 0x236c31e82a90602 0x13a206c04f081a 0x123a206c40d1106 0xf40f18c2f076e)))) (q (q (q (w 0x33c09982d118b2 0x174257840d0c4b 0x103602782a90602 0x2dbc1de822515b9) (w 0xb441668117062a 0xec154830103e6 0x1d5a441c059009a 0x220c46b46e58dca)) (q (w 0x4c23abc40d009e 0x1d5c05d80f51356 0x13c154830100ba 0x236a3abc40d00a6) (w 0x16415483010b52 0x13c3ab88d70c7a 0x108461645a9881a 0x33c16881e303e6))) (q (q (w 0x108602c804d0076 0xc0402e840d0b52 0x1892027c04f0552 0xaa41808421095e) (w 0x16a602788de881b 0x1742d4840d1059 0xb4247404f809e 0xd6c417405d985a)) (q (w 0xd2453345a986be 0x220e15589548eaf 0x2cc245ac14b19a1 0x9c1ea48cd8556) (w 0x263e65a849092a7 0x349458786450cca 0xd401b82de9377 0x199c68d8b30806f))))) (q (q (q (q (w 0x140465b42df8556 0x27b63208c4493af 0x27fe0f481fd0e9d 0x19043268aa505b5) (w 0x79e0f389dc942b 0x1fba4eec5df15e1 0x219a541c34b069a 0xaac6074a8d8bbe)) (q (w 0x249e15c8926954b 0x24fe63c893f0d29 0x16225bdc18902a5 0x140465a43cb8796) (w 0x303e03d838c97af 0x26ea04fc09f0c61 0x1d8a622c34b0a2a 0xadc4aa47638d62))) (q (q (w 0xab41db4c478ade 0xc6c5bd8320996f 0x2b6656c86948643 0x269c16a89351a3d) (w 0x2bac5ae4b7b8692 0xe4a5aec7cf0696 0x31a2668c1a1065a 0xd2c5758c6983c6)) (q (w 0x1e3a5aec7cf16ba 0x268c5988c590176 0x2cc618383370556 0x3dc09980591139) (w 0x334e18380bb08ee 0x8b44f685c317e5 0xc1c0268c59046e 0x3456027883a97e7)))) (q (q (q (w 0x22d268dc1ef1829 0x7cc16648b5867a 0xc1c5d84d1f860e 0x2bac4c482d49763) (w 0x2626183834b018e 0x268c4c988530f05 0x1dcc50d84189a43 0x34a618389a31326)) (q (w 0x69c1cb808d0a95 0x272e2b389ca834f 0x163446c86e711ad 0x1a4c32f82010c02) (w 0x248c4ad875318f2 0x215459a87110e26 0x34a41a583370fbe 0x1b9e1af88d3103e))) (q (q (w 0xcdc3ef876310a9 0x1b9c40f8d290696 0x21bc68a835f0d5a 0x80429388d68dcf) (w 0x2cd4388892318f2 0xd2c19b87df10aa 0x12ec451881f1a52 0x1ab4437835f0dce)) (q (w 0x26c0e246e79a2a 0x237268ac13717ba 0x16e44e546e78dce 0x210c42288411a6b) (w 0x148c4178b071736 0x203c41e88351662 0xca41558856905f 0x239242bc7e1139a)))))) (q (q (q (q (q (w 0x16b447188e71396 0x1c4c3a9865f0b56 0x1f840d088570726 0x208445283071312) (w 0x22d45784857895a 0x1a2c5ea8d070bbe 0xc1c09580651a1a 0x1454064832509a2)) (q (w 0x22145ea83d480cb 0xb3c45ac1f10c8e 0x1344032882505aa 0xc9406485151376) (w 0x2ec457840658dce 0x19143328663112a 0x3244b1868d0c8e 0x19436649898a2a))) (q (q (w 0x19619286e71312 0xc1c4e682ab1a21 0x1b9c26280650f9a 0x1ac419c839280cb) (w 0x26ec412433986be 0x30ec3b049cb8a2a 0x308451786410272 0x2cf45c384990622)) (q (w 0x804387871f104a 0x1db43b588270b56 0x34bc40b8ad5127e 0x1ac44e5833d1022) (w 0x205e291835f07c6 0x12b4417835f10ae 0x1ac426284d1009e 0x1b324e5c6e70192)))) (q (q (q (w 0x262416a82cf116a 0x3241838c450696 0x13444e588b58a2a 0x233468849cb8dce) (w 0x272c3e680cf060e 0x19637384c500ca 0x34ac3338c0919fd 0x684291835f0d62)) (q (w 0xb540f88bc49397 0x272c0678307139a 0xd7c42b83250652 0x134402784ad105e) (w 0x56437386b1098a 0x68419c49cb80ca 0x215c03289cb139b 0x1314268882f06be))) (q (q (w 0x1b9c358804f095a 0x1a2c5ea89dc80cb 0x262432284710d9a 0x289242bc0510a2a) (w 0x109c03580f3181e 0x99413181e103da 0x91c44386cd053e 0x14042888af10bca)) (q (w 0xcb433387ef19fe 0x1de442b87cd1a56 0x14456d4857864a 0xb3c0f5864d0556) (w 0x215c067830705aa 0xf1c40b4051864a 0x2f0441084b1104a 0x19402880c913f6))))) (q (q (q (q (w 0x205e027880f0dce 0x147459c8a150c9d 0x2cfc2b383cd0cae 0x209441488270d2a) (w 0x1ac425d865f0b5a 0x2c2242bc46f06be 0x2d1c4c28c510a02 0x20645d38825078e)) (q (w 0x248c4ad875310ae 0x2084388871308de 0x1f340d083390726 0x203c3bc835f102e) (w 0x1b9c03280510d62 0x2fcc4224817809e 0x20741ea804d1a2a 0x25d428e8cd318d2))) (q (q (w 0x1dec35888350976 0x2d740d081590b52 0x13dc2478b31060e 0x33c237848d0a22) (w 0x3dc5a68624903b 0x207402c897b174e 0x126240ec30708de 0x1644bd871f01be)) (q (w 0x2c04291882f0ed6 0x16a440e883d1212 0x207618386b11662 0x13421080f7196d) (w 0x33c09b81310076 0x61429d482f860e 0x215e0058cd2907b 0x189618384210c49)))) (q (q (q (w 0x8b41f28597046d 0x46c0f88ba71a2a 0x27b42528c9d076e 0x215c3128641055a) (w 0x1234280882f107a 0x33c23789fb091e 0x168c472411b860e 0xb642d686010402)) (q (w 0x27342d588a50d26 0x248c1f1890f0cbe 0x1c4c3a9871112b6 0x1ac41af81a10726) (w 0x14440e88b51a22 0x2334032811b009e 0x205c37380cf060e 0x37c0c98964907b))) (q (q (w 0x1644bd8137116b 0x20741af86b1107a 0xc1c032804f00a2 0x14640b86e7019e) (w 0x32741db40659056 0x24d44d181f10c82 0x11bc24782d5059e 0x1d942cb8c22902f)) (q (w 0x3ec5d381c507ca 0x27b425283510772 0x189432082ab055a 0x5ac28d84e310ae) (w 0x12344178437102e 0x33c262846f091e 0x7c43d94437860e 0xc9416a89351346)))))))) (q (q (q (q (q (q (q (w 0xa340f9822e8b2f 0x16ac10088bd11f2 0x1db456a893f0e2e 0x1fac552812710c2) (w 0x23a429183390342 0x211c1af83070d62 0x10dc06783070b2e 0x1b9c027805100ca)) (q (w 0x1962da858480a3 0x204a093c4711751 0x574671433980a2 0x8ec11e8d2d12da) (w 0xc3c22c813b027e 0x1dac387873b0656 0x21a429189f50eda 0x131426886ad10e2))) (q (q (w 0x1dfc432886b095a 0x25b422b886882bb 0x4dc09f823b00b2 0x67c195830f0a86) (w 0x1c3c39d8193032a 0x12c43b6876b12ea 0x219443586ad13ea 0x2bbc2e385230efe)) (q (w 0x123443884f70a22 0xd940ae811b024e 0x23341a4884b0fea 0x30c402788311666) (w 0x348419280cf0f02 0x1b9c19c8051060e 0x1f5a028c05110f6 0xaac4d1899318b2)))) (q (q (q (w 0x14446a415d866e 0x67e2b48ccc832b 0xb4219cc9930fad 0x57221bc2af0176) (w 0x300c16a415d860e 0x31c1a5899308af 0xf0400d4597860e 0x4b4000896d0086)) (q (w 0x4fc0ad82910326 0x3ac2e4825904ae 0xe441c9820301be 0xcac0bd83610d26) (w 0x1c5c63c8a17061e 0x1d6c491870912b6 0x22ec2d6865f0ea2 0x1abc1af87931116))) (q (q (w 0x23bc69a88ea8003 0x2384453800111da 0x216425684c509a2 0x2dec56d88030fc6) (w 0x165c0ae8307019e 0x1f5c026810a8003 0x33c61882af055a 0x259200dc3070f2a)) (q (w 0x22d409940eb81be 0x46c00d8421026e 0x2b6c1af86af0002 0x65418380cf16f6) (w 0x208c0ae859710e6 0x60278051107e 0x23c200dc64b05a1 0x2612000c0510002))))) (q (q (q (q (w 0x10643a0404f819a 0xc1c4d189931822 0x192c5c0890480a3 0x33c18381f305a2) (w 0x441688df11f6 0x19c4337898e8217 0x42c483411b8c8a 0x148434a40018002)) (q (w 0x44c5d783968217 0x5762fb868a82b7 0x98a0cac5690b05 0x2cfa12bc5e5048e) (w 0x8c212ccb451a1e 0x17c434542318086 0x7cc2df8bb48657 0x17b434643618bce))) (q (q (w 0x179c2df86328783 0xaa417d89c48833 0x17bc0f5898c8843 0xaa417d82ce8a43) (w 0x171e157873c8b2f 0x17de61c8a2d0459 0x1b9e0f881e30029 0x24aa195c5170655)) (q (w 0x2b3421f8ac70506 0x1dfe66b86348ecb 0x1e4e23b81010949 0x24ba401c5eb0c71) (w 0x3c240bca670c96 0x7e41664035806a 0xaac68e40f18666 0x20be17d8846903b)))) (q (q (q (w 0x1a4a41ec1e91415 0x248c4ad8c791632 0x5960b28c6e90af 0x7ac0f181f10e79) (w 0x222e32c8a6e90cb 0x2e02453c0a90645 0x5245ac5e71236 0x207245dc1e903fa)) (q (w 0x14c09b48e183e6 0x9e613c8bba9213 0x22d60f986c11169 0x8ba487cbbd1891) (w 0x15c041491b8412 0x2ca02bc5c3145a 0x8ba07fc0ff0286 0x170c5168057041a))) (q (q (w 0x24be4e383d88287 0x1a32103c1cb040d 0x17342b9434d869a 0x25962f78886927f) (w 0x20a4c4c65b1489 0x40c041498d8526 0xcdc699498f807a 0x27362b389ce9397)) (q (w 0x254a4eec2a91699 0xab45f349538876 0x27ee2f38c2893db 0x27c2133c34104cd) (w 0x195466049f18caa 0x291635b8caa9417 0x1e4a4ebc50913ad 0x6ec56047938cb6)))))) (q (q (q (q (q (w 0x2a962828c7494df 0x32921a3c347089d 0x16c4496444f8caa 0x25663208958925b) (w 0x3162560c6611985 0xccc0f34ac7860e 0x12be17e84ae83cf 0x192566c4d1174d)) (q (w 0xbf44c940658ace 0x95e19d825695ab 0x278207fc2b501fd 0x190466549e18cb6) (w 0x2c2632c8cee9603 0x32ea58cc30119b1 0xc5f24b31801a 0x2d1e68c882a9667))) (q (q (w 0x1d8a0ccc6b10331 0x7d4621476386b6 0x2d7632c8cc4969b 0x33f25bdc003199d) (w 0x30ac2fb4ba78cb2 0x2ea61598c3c8bef 0x2f0a18ac2b30629 0xaac0784baf8966)) (q (w 0x2ec63618c5c81e3 0x2e6a58cc6551631 0x79418a4b9b896a 0x1ac63588bae862b) (w 0x2c9a4e6c5b51399 0x1d525d7c0090026 0x7541764bb59246 0x283a5ddc42105f6)))) (q (q (q (w 0x2a42134a0f85f6 0xb3c4d18c9b0052 0x303417d8bbb059a 0x199c19b82ab0636) (w 0x17640ee85729777 0x4040148b2683bb 0xb3416789a31936 0x176617d8a0f0cb6)) (q (w 0x2ef617d865917f5 0x2f0e32c821105ed 0xb425f2c5ad1151 0x1dba5f3c0cb03fa) (w 0x30b25f9c0d70186 0x525fdc059009a 0x254c0b74c09819a 0x30862f68c60981f))) (q (q (w 0x19bc3388cb50915 0x15dc3274c238c8a 0xb41db4c298916 0xf440668492985b) (w 0x30f63608b449877 0x278a621c0cd194d 0x344a622c5c3145a 0x199c4604c518cce)) (q (w 0x26e40278b649183 0x3192027c3c70b82 0xab459d4c598ad2 0x5262ec2d5059a) (w 0x1d3a630c0d70186 0x301a632c0d70186 0x2b6450b4c69991a 0x5da50bc95b1246))))) (q (q (q (q (w 0x1c441c94ad981a6 0x51459d8aa698df 0x31d6338864e954f 0x327606b80c30fad) (w 0x1242652c5e90b01 0xcd43754ca792a6 0x17a42c44cab8556 0x12ac4a884f4996f)) (q (w 0x255415c83b89977 0x2be61a48af89983 0x3302661c51d1429 0x23143aa4c47988e) (w 0x253e4a78736918b 0x3306324856f18d1 0x323424583c31965 0x3a425988c49967))) (q (q (w 0x190c2b58cbe918b 0x7cc2c28b650c7a 0x1a2a662c3c70b82 0x252a665c667066e) (w 0x147441944b38966 0x80c070494b8272 0x333616c82db040a 0x333e15482fd14b5)) (q (w 0x21fc5dd80f902a5 0x303456a89a30196 0x326c2268337119a 0xc3b74ad585fa) (w 0xf1465b4cd38016 0x238618388e0996f 0x202a5d1cba30b05 0x78c1694a05940a)))) (q (q (q (w 0x50e17d814299af 0xb4a66cc5e70d0d 0xb4a068c0d103fa 0x4045074ce383d6) (w 0x2aee5168aba941f 0x2eba677c5ab0b05 0x18743424cfd8022 0x33f62158cfc99ff)) (q (w 0xa0e2eb82830c2d 0x211a2ebc4eb0c9d 0x15cc3274d0d86ae 0x295652a868a9a1f) (w 0x344642c8357107d 0x2752689c6b70a71 0x30aa4e3c9c70be2 0x22224eac2a905f6))) (q (q (w 0x2194166488983d6 0x222615488889a2b 0x260457a85df11ed 0x11d42998cba9a33) (w 0x348614483889a3b 0x175a511c4651445 0x195452786a3127e 0x251c49f864e8baf)) (q (w 0x34b632a853309d6 0x14fa4afc95f0725 0x7b40174d2f89da 0x14cc252404b8096) (w 0xfcc25541ed88ea 0x177c40443f39336 0x5c257bcb2b15ee 0x1e42699c1750122))))))) (q (q (q (q (q (q (w 0xefc0254d378956 0x1fe63fc85868097 0x34e63f7832d0f99 0xc742ec80af1775) (w 0x16fc11945d98562 0x2d9e2608b669a77 0x3312650c6611941 0x10f42fe4d3d899a)) (q (w 0x35060f2822e9a7f 0x26e2652ccb51949 0x350e66285c10c96 0x25e04b898d045d) (w 0x2b0a118c2310221 0x26362e181ef078e 0x94e03d829d04a5 0x229a1e2c3c519f9))) (q (q (w 0x178c0ca48a78572 0x2b0e2818c18832b 0x221c34485011655 0xd5c3aa433b8676) (w 0x2cae69989d8910f 0xf920cbc35d032d 0x194c2608b671a86 0x16b42ca4b6783e6)) (q (w 0x6bc000459587ba 0x7441774c19837a 0x16fc11b42ef839a 0x8740504d3383e6) (w 0xbcc6158aaf0432 0x5dc52582c505e2 0x5be32a82a902de 0x14e427684291a1d)))) (q (q (q (w 0x175636785d489db 0x42367c66b09e9 0x13b42ea86cf197a 0xf0c11a82e70422) (w 0x136c04d809507fe 0x260c07f8101038e 0x78c24684910c52 0x6a448a8c3103e2)) (q (w 0xb441a5816102d6 0xbec2cb8b5913aa 0x35451a86550552 0xffe3348bac82d7) (w 0x245603e80ff076d 0x1a7a525ccf515f9 0x12f43e14afd8ba6 0x33d628a88f8975b))) (q (q (w 0x2eae15482fb1755 0x56467a8cc90a25 0x30c267ac6550552 0xaa467a80d51856) (w 0x21ea67ac2fb0caa 0x7a41dd4a05940a 0x332466d864e9a1f 0x5ac0b74cc98922)) (q (w 0x254c1ea841d0862 0xb4167833519ea 0x35415482fb05a2 0x11ec02a810682df) (w 0xe1c55782f308de 0x3c17781cd1496 0xbec61580d505a2 0x1561e186550552))))) (q (q (q (q (w 0xbcc11a80af0125 0x4465e85d48127 0x59c4c186cf05ce 0x84410c84ed0142) (w 0x100426683fb0126 0x15f404184c309a2 0x5ac61880ff091a 0xf0c02a8c2d16b2)) (q (w 0x30ac67a8a3502de 0xb44167834b0caa 0x15606a82a905f6 0x15ec61684731991) (w 0xb4467a805503d2 0xaa417d8c2b01aa 0x7f468740558caa 0x15461884908127))) (q (q (w 0x195467a82fb1856 0x1e7a02ac0d50552 0xf40da40a19a76 0x860108278815f) (w 0x41e14c8b790459 0x200a0b3c2a9141d 0x824598416b8b7e 0x6d6284848a82df)) (q (w 0x1a2210cc0c317b5 0xa0418e42798cce 0x190c2b48251049a 0x1a243328c8085df) (w 0x16fc43c42f38d1a 0x15ee5c8887088f7 0x32622bec6511929 0x9c434945d5963e)))) (q (q (q (w 0xc6a138c367061e 0x14541a643678492 0xaa417d8928869b 0x283e60f85869007) (w 0x28d63e28c3d0f7d 0xe62396c52b0e59 0x1762525c1a1065a 0x2cc619b866706fe)) (q (w 0x33da5acccab0f4d 0xcc46814b798a02 0x1cb45cc8bf897b7 0xc3c1008d308e5b) (w 0x2e66387870705b2 0x11bc32782ad18d1 0x119431b4c1f8cae 0x3a44a784b29857))) (q (q (w 0xab44e8419d833a 0x27460748c56929f 0xf8a4f4c5bd13d1 0xd9450b449d893a) (w 0x225400483d4942f 0x191433286630922 0xedc1dd848a987b 0x10ac00980090022)) (q (w 0x28e40f283b898af 0x320602785c1018a 0x32561e483c31961 0x45608a80a716e5) (w 0x2dce3348c250d41 0x273a612c47f1861 0x6ec1b649cf8b7e 0x161a1b6c3b3075a)))))) (q (q (q (q (q (w 0x6e1e881fd0036 0x3de23b80f7094d 0xeb62dc8b011115 0x9e013843b07b1) (w 0xf2a21dc4ef14e5 0x37409943cb8b82 0x196c07e8be1136e 0x37602c84c50602)) (q (w 0x3dc1db82ad12e5 0x1314067848f07ea 0x29624b9c46f159a 0x51c5954a598ace) (w 0x19441ff4a738572 0x27461ee89d087ff 0x2c0615681e30dd5 0xd4a595c6c30d0d))) (q (q (w 0x1fe41dd43538bd6 0x223fcc64908e6 0x22658c5dd0bd2 0x32f658783d1146e) (w 0x2eb647680011759 0x2b6266dc7510cbd 0x35446c406380c6 0x22437e820695b3)) (q (w 0xb64187817b04d6 0x1c1c38788bd0726 0x1d3a044c3570e2e 0x23f20bdcac703c6) (w 0x26c2103c8ff0d6a 0x10dc3a78a4f02de 0xbf432a8d1f158e 0xaa458c805300f2)))) (q (q (q (w 0x14741aa895e82df 0x32bc3ea8b7304d7 0x2e4c27b8511184a 0x2674480879d0d0a) (w 0x15cc00781508dfb 0x22f632783871066 0x32bc23885d71a5a 0x1bf42f685df0bce)) (q (w 0x12f432a86b30552 0x108456d82fb034a 0x1f0c59888d900aa 0x175e47e8901133a) (w 0x193c2768afd0ae5 0x30c440181e300f2 0x19543ce8b1913c2 0xbf415480cf05a2))) (q (q (w 0x17dc47e44ed8a82 0x19540bd874f0412 0x2c640298ac705fa 0x101c26a417b8552) (w 0x13bc255440787ce 0x132c05983e502aa 0x87c04e840708ee 0x200c5b7812d125e)) (q (w 0x10dc07a84af05be 0x14c0bd800f0176 0x13b458c8ac700f2 0x26742eb82fd089a) (w 0x240432a820711fe 0x21dc2a082a90f3a 0x81e40188f482f7 0x239432d831511e9))))) (q (q (q (q (w 0x268c40e885d0ec6 0x35c061874f03c6 0xbec53a87e7040e 0x5ec34788d90552) (w 0x1fe20bdc8ff10ee 0x56a10fc4710902 0xbb438b86dd06aa 0x1bd452080df0eb6)) (q (w 0x22ac62484bf0b56 0x34f447a415b8f86 0xbec0f1820902b6 0x1d3c3f387c30336) (w 0x2d406b8ad9019e 0x23b4154879d040e 0x21dc48086af02f6 0x22541ea415b91b2))) (q (q (w 0x30c10342df8922 0x31920adc15b11b2 0x7cc5b3816f128e 0x23b43ce82fb1006) (w 0x56c02a865502f6 0x17843968cae82df 0x19845228ca10d0a 0x23b40b785090d6e)) (q (w 0x5be0ad865502f6 0x14ac5fc84711179 0x81e33086b70caa 0x32ba18ac5ed11f9) (w 0x177c47e4207840e 0x1a1419b8315040e 0x142435b86610d12 0x1540bd88ed0552)))) (q (q (q (w 0x236447f816f02b6 0x5be06b874e82b7 0xb3c06b89a30e9d 0xaa447f8341126a) (w 0x56e46c815b05f2 0xecc1d783731349 0x2b5433385d882f7 0xc5606b82d4840f)) (q (w 0x24d44ff816f05a9 0x23d446c816f9342 0x1136491891c880f 0xc0c203834111fd) (w 0x1a3c4dd88f4880f 0x14541a58ad90a82 0x23f2257c40711fe 0x145425789011582))) (q (q (w 0x23643f388ff0696 0x27fc15f8982895f 0xabc4cb42bf8592 0x16141e8874e8593) (w 0x1d3a276c64b055a 0x13b416980d70ebe 0x5be164816f057e 0x67c51b842d195d)) (q (w 0x5c1e880d70e46 0x201c11e875f0e9e 0x5bc4ff834909da 0x4e409e813f0592) (w 0xc4447a82390396 0x37c10085ab061e 0x1d4c16d82d90cbe 0x1c4c46c89230e12)))))))))) (q (q (q (q (q (w 0x12bc1948b350e22 0xd5c46188930f36 0x56c421885d11fe 0x4fe20388770d66) (w 0x37c4f783f112b9 0x25cc49182db11fa 0x123c59a8c950e22 0x33ac23781270fce)) (q (w 0x22ac46c80cf0ca6 0x12ec3e1866111ca 0x12b425e8bad0962 0x1e742a086b3027e) (w 0x210c42e88ff06ae 0x4fe203887702b6 0x24dc246864d0c49 0x22d447e415b819e))) (q (q (w 0x160a0b7c8ff11ea 0x5bc47642bf83e6 0x7cc2c4413f827e 0x101e2de8a1282df) (w 0x270a257c5691171 0x9403644ed8d6a 0x52e20e8ac30296 0xcdc16981f311e9)) (q (w 0x175e09f82ab11fe 0x30c19082490e9d 0x145465785d701ae 0xcdc15585010a22) (w 0x175e09f88ff0cce 0x332c47e85e711e9 0x236447f813f0bae 0x1314246413f904e)))) (q (q (q (w 0x8246a045d788de 0x17de0268c168bb3 0x170c31b8bff1445 0x2bda37ec46500f6) (w 0xc241b647238a02 0x1cb62658aac86db 0x1d3e02c8309046d 0x26a2062c4d10189)) (q (w 0x26d208ec1af023a 0x122409b479b83ca 0xa2430d47c38906 0xc00587728fcf) (w 0xf45dd47f9801a 0x1fc55187a30ef2 0x201e3bd807d00ee 0x209e64d82fb0ef1))) (q (q (w 0xcdc34486c10f3d 0x1fe63fc85090ef2 0x13dc3ba832d12bd 0x1e943578d2501e2) (w 0xc3c187d70342 0x1e6419b800d0016 0x1f5c25885230ef2 0x2c00187910ff2)) (q (w 0x1de2078c7a5001a 0x1f403b898714ea 0x18ec078874d00fe 0x1e8c006800b0006) (w 0x201c1aa836905c2 0x2a8c50582b10cb6 0xfc03e807700fe 0x1de2078c77b007a))))) (q (q (q (q (w 0x1dec07882e193aa 0xda6288842a81e3 0x1e7a170c2e10ef5 0x23243cc47758d6a) (w 0x1fe63bc87a30ef6 0x19543fc838b104d 0x1dec078830d05c2 0x34da078c07f00fa)) (q (w 0x334c31e86490eaa 0x7cc3cf83071702 0x1de4020800d007a 0x147449187a30f32) (w 0xd7c4ad80f10d2a 0x7cc050404181e2 0x1de401f803b0082 0x1e7a020c7510f32))) (q (q (w 0x1e643bc803f13e6 0x10aa01fc0410f02 0x1a2463d85e10a02 0x1d041a086b912c2) (w 0x19cc00680030016 0x17843ba86868083 0x1e6428885010856 0x1fc03e89870f46)) (q (w 0x2b043cf40a180ee 0xfc33987410142 0x2c00187990f46 0x22d43ca40a1801a) (w 0x1d341ab8b350f3e 0x28419b834b109a 0x1c5c01f80410f06 0x34001800b0eb6)))) (q (q (w 0x1e8c3cc877901e2 0x1dc03f807d130e 0x1e4425a8786807f 0x1de406785d711a2) (w 0x1fc03e89870f32 0x1e1a020c4ad00ee 0x276c50384bf098e 0x1e8c3cc80030016)) (q (w 0x1dc03f807d130e 0x1e72050c00d19a6 0x1e1c2d6879f1a6a 0x3c63d187990ef2) (w 0x16ac0b7c5e702dd 0x1de407883c70f3e 0x1f44c387a30f32 0x78c07700fe))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010686105),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(13,71335072925416768129892485),(16,574473698731890216170304061573),(19,125358554259597),(24,89070240825351),(25,1188963496839159812),(26,212949262803023434589264822288),(27,170428463505415),(28,179227241021511),(31,25301147776),(32,120956547817561),(36,12913288357382577635358),(37,6383240061972345036869),(39,69218973125754595333841030),(40,1144017671593074814),(42,1148535015250239645),(43,72845197051657038970732678),(45,900803498022609028),(46,68916741670855888258506900),(49,66498779238551853317988485),(50,127008962543780),(54,544755279439118144216222564484),(58,14942214005766452543494),(65,95668115996806),(67,99135754527523827993837585),(68,8782600301861716735935041715494918),(73,8449559144797226287238),(75,70124486718681623255302278),(79,5192893617573557357054497390166216),(80,10201653337),(87,972878684850651271),(98,1031441426146705561),(104,8449455562006669271173),(110,968391031363395737),(112,1582191373794443236556237485244420),(114,1445703313302937625),(117,45641672349703185656897568),(119,10256632915856673923090),(120,1106025),(121,959369535638675603),(123,9076770979995400216723),(127,7748456757111532191891),(130,609131789255712101706524459157),(131,5192928283521803781937960412545160),(132,963870386419859607),(133,14093889002891899527230),(138,100066363891861),(141,9261296970277437530260),(142,8006756223334147629190),(145,8560081975006121369749),(147,1139531116745236628),(159,1884262),(161,72845197047157287634059398),(162,102815948365981),(165,4462672394922811202347218836365460),(173,990910679572979865),(174,9335178522163913654445),(178,71032546210019588858683541),(179,968378385771700371),(181,9445818459157528182957),(183,9335137996365947764917),(189,77378373745326616365760646),(202,1058473471150235812),(203,96718788228420168440864793),(204,11806488217657465602079),(206,21270224038767098501326745543647666201),(207,1139539913710534820),(211,7140200500799735943003349728083985),(212,783714856385847430),(215,869290396399902854),(218,9335065929974743187652),(231,5071181815188910778404036479852698),(234,128654404575399),(238,126459139874987),(243,8707705475438841536675),(246,9408947483511224983702),(253,8707894651364685750405),(255,574473093789347045242760659076),(259,9334908288592877379765),(267,1035927981531652258),(268,7859177766045600620608),(271,567040921077903856918271672452),(280,5679649146399557255867658360004630),(297,6936813536363775402117),(299,9335110950025614958756),(300,633901773896662857417586540744),(303,8855504637148823593123),(307,139101174407331),(309,4523450273398534830203230338121760),(312,115464000905005951101657135),(316,1153060607593251003),(321,131957436235947),(339,1085473624947933318),(351,1062977070778040501),(356,959366236768223379),(367,586852495510515058780119662724),(374,855785096552431766),(375,567045151469744803127403757722),(377,9445872497403912102051),(378,74356059173768195860537478),(393,11585127267881558818842),(394,7859159753297432445061),(396,1031445275377049801),(399,14794640053176776130566),(400,619035913036677177452637946002),(405,9335178527111715979421),(412,554653963902589310454398484576),(413,9445872513898264354989),(419,8117382639083049926789),(422,9445872506201682845853),(425,623994626325251559126262513820),(428,1085494519158710445),(432,9335137994716076277941),(435,75566534551416262752616611),(436,9335106465120504160391),(437,9372085528807870210174),(438,77378373745328265163382918),(449,1148522920890466438),(470,8892371079507880632496),(474,12618536786563089236035),(475,887298196832829572),(476,109412279795844),(477,950348591616016516),(478,1022406185653944452),(480,9445872508950931939516),(482,619044377214704107814802464946),(485,1062975419631042693),(489,954875284611965060),(490,1026932878649892996),(491,626467785398260383083926945924),(492,1026937276964839556),(495,1648378493627318318),(497,14362935495),(498,15436677319),(499,15436792007),(505,631423777164772998001934770326),(511,1148547113099608242),(515,8892393618949313044681),(516,16175145172),(518,972894629782790297),(523,33551602663466231138893870),(524,9335137999664482746544),(525,923326993851793540),(528,139100503318701),(529,1139540462862303419),(530,986377388634980484),(531,1058434982672908420),(533,128657491853447),(535,106390194929471083827011616),(539,828761848245592211),(541,122608030015634),(550,1022612829578953164869855592503),(551,1148542163887808695),(552,824258248618221716),(553,12618036868861905264713),(555,67706782702952795746746464),(556,871548476862227118710610698257),(557,3763500624392839815184),(564,1080987069898653896),(565,1008921229187940496),(566,1080987069898653840),(572,9224371956933029175443),(573,128108474138688),(590,122610110759111),(593,999917878962077846),(596,1085495068914647213),(599,1139543212648341685),(601,871548477969045276132028710937),(626,9076793500193768792262),(630,1148557009375559900),(649,128657693253660),(655,871548476862213607912668135453),(656,76473450412164107566686356),(659,1031434827734499481),(668,1008928926708973726),(669,1144037465621479582),(670,1144037465621446814),(671,1144036915530088606),(697,1053968771944571042),(701,5679604585391300159576001891999764),(702,9408924972660920434854),(713,810733699196231739),(714,1612345297286537254),(715,103366375415956),(721,1071984270166769830),(723,1071983719337238694),(724,837769594772398143),(739,6678527593585029709868),(746,9335011871382293168192),(747,990910129816936596),(748,8560320675683251912867),(763,8560320675682781962373),(764,1135039063399366828),(767,986391685037916307),(771,1044941228704391304),(778,1148545463832297647),(779,1080995317913796782),(780,1144046262788374702),(781,1144045712696983726),(786,7969952806080905158802),(788,66498779121444518171295876),(825,139105067114622),(826,17248616520),(850,1153061708313116862),(851,7674638256168789745804),(856,314466089639638481469643603976),(861,141302546022496),(866,1157564200911634496),(871,9408839397670125191322),(872,3088705),(873,14647012050793696116740),(874,1053968771944571045),(875,15089787958356128956422),(876,97021019962570644346355767),(877,14610172612439680614406),(878,3547417),(879,3833692366127417965872570631118880),(880,3285257),(881,14462598659850004201478),(882,3088713),(883,131953543389330),(884,3481959),(885,7859159751647963676829),(886,3252503),(889,3449113),(890,38689463546769826249883668),(891,96718788228419618685034521),(892,3219739),(893,3547421),(894,77380624486819679157223569),(895,11474271148208413655060),(897,3449143),(899,3547447),(900,3383611),(901,3416379),(903,3547451),(906,2892097),(907,3547457),(908,3187015),(909,89070240825423),(910,3514697),(911,3514711),(912,8744815141316982169778),(913,1139541012685430828),(914,9076883580983483097254),(915,3383639),(916,3449175),(918,64987179224166896868991112),(921,900808995714924616),(925,3514721),(926,774708206148550700),(927,3449191),(928,1144003375592931454),(931,9224227824150619988131),(932,125355198398596),(934,729668911339962396),(935,8560194579841018003609),(937,3449209),(938,1396163717401862169),(939,9335083925129450070164),(942,963859390498111574),(943,8449410519962276364451),(944,98966919331972),(945,4685909891719199416349),(946,42540184510210216843025164645447368877),(948,6789217068525211033733),(951,729666712316706840),(952,386269332112014665571836854288),(953,116559105376388),(958,1523770),(959,479160112809196519136233969963150017757216),(961,864780198695960640),(962,126456052408487),(964,950371684984594581),(965,495231632795855984555747049604),(966,1026922978145214527),(967,819744202422255670),(969,999917878961954963),(971,68912682833143240375648272),(973,8449437548707537248392),(985,138549337931908),(988,9335183035107242082328),(993,66801010733993954571919496),(1002,9445881518900375281886),(1003,1008895386771816544),(1004,25234210844),(1006,1139539363417989148),(1011,1144045712696983743),(1022,1053962173263740972),(1025,125906363785364),(1035,72846340952459289916973204),(1038,1139513522411446436),(1047,138550881722422),(1049,1139532766214004890),(1052,1053962173263822902),(1054,1062977070777671843),(1062,837758600931737658),(1065,846777897163366533),(1067,68626385329632782282587374790992420919),(1074,99516876472364),(1075,128657491919052),(1078,5679624399689837678450062991237140),(1087,8080516166485946712196),(1088,66801232054392092378579076),(1089,9335160511064274591925),(1090,990909029164671124),(1091,11437373174605591011353),(1092,103366375415981),(1093,1040435979876753586),(1094,7674638256168252833925),(1096,9445881484811621900447),(1098,1067470223769706644),(1099,986391134744920196),(1101,9224480051571094864050),(1102,67103352950441143751065734),(1104,1026932878649893029),(1107,9224227823599723126931),(1116,1139543212245663925),(1117,1080989816798355602),(1120,1139540462862295213),(1122,4685909891718998056985),(1124,1139536612759625909),(1126,1139513522411446420),(1128,8449599696438547783828),(1136,1139536612356956313),(1156,7969822190145161560209),(1157,8449599696438547857609),(1158,117657945514073),(1159,70125077064031577861980309),(1160,52594619603403980974112900),(1161,8892371076209278582920),(1162,519994362848713737483528077444),(1163,9445872513899807908021),(1164,864796144299327633),(1165,8560118013149794566307),(1167,16980598910),(1168,77380144848955213675405457),(1169,3383607),(1170,316938946591989954306904424473),(1171,9224480046622621261971),(1172,1031425481885761684),(1173,584378427639960483573290868876),(1174,132506655170733),(1176,117661167190105),(1177,9445818439365110784153),(1178,959370087072440467),(1179,990910679572750483),(1180,9076798002144061595846),(1181,8191345281055680061594),(1182,38690312196094553116606512),(1183,1067479570826682530),(1184,9335178530960543547549),(1185,9076798002144061595798),(1186,8449599696438547857613),(1187,9076761955752708694168),(1188,96718788228420167971086361),(1189,1139531116542943259),(1190,15638003784),(1191,846776247359135892),(1192,100065961246871),(1193,125357748953229),(1194,9335160511064274591922),(1195,128108473843740),(1196,1040457420353495219),(1197,3383679),(1199,2596388618048186536244432255549472),(1200,1148557009039663292),(1201,9445872513898264363165),(1202,1153060609002528941),(1203,8560320693827207323812),(1204,1112490275178315924),(1205,609131183648982553635815882898),(1206,2150158270771006118235229424582662),(1207,14093889002891697938487),(1208,9113650942499590938777),(1210,316951037030921854098539528224),(1211,316951037510550711913650258000),(1212,1085493416627118216),(1213,64382716314358482300223624),(1214,15638012084),(1215,9445818464107210014913),(1216,139104127590618),(1217,7859114700806403817619),(1218,567045152502920110435027959940),(1219,116559910781072),(1220,7932928714643804045465),(1221,125356473622572),(1222,1085493418573504685),(1223,968374536876777616),(1224,8449514106052710547592),(1225,846777897163366547),(1226,9334921797192333541524),(1228,64382716314346937428131976),(1229,9408839395470833500310),(1230,140754468954238),(1231,990912329042010260),(1233,103366442524835),(1234,106114751643782),(1235,1139510223138218132),(1236,106115154436246),(1237,74355727132375418508853392),(1238,105015240040582),(1239,855785096552407190),(1241,574469467638996418572978274436),(1243,1107986675685154966),(1244,8560320698775009566884),(1246,31435650307129169148248093),(1247,8523368657784919367830),(1248,1148557009375518910),(1249,1153061709319864540),(1250,1139511872942653613),(1251,77380587633865029909782733),(1252,9408668240540568117401),(1253,139100906020908),(1254,139103724937389),(1255,1139543212245663917),(1256,124825391300854247319855129),(1257,842274297670394006),(1259,1139539363417989216),(1260,619026846056096037842839535750),(1261,8264871011734195830873),(1262,99517815881782),(1263,74355948493304302486552710),(1265,1044936280432205960),(1266,1148524020670529670),(1267,9445872513898264404125),(1268,9445872508951535886524),(1269,567041827846105093127747567750),(1270,959366238043398301),(1271,9408979020804519690448),(1272,1148520721666203798),(1273,1085493417231163558),(1274,14093889002891899494462),(1275,16845856894),(1276,9335025397028340801693),(1277,132507057823962),(1278,56826413405896539013374007),(1280,1139541013222129728),(1281,9408708773487305965718),(1282,1135012671697289277),(1284,1031427680909017236),(1286,8523395679382683590806),(1287,71335072956957909446852756),(1288,76473265985273360310304932),(1289,8707908163813708046537),(1290,93699942347398217105653815),(1291,68625776815248363577015080542701838391),(1292,141304224448608),(1293,116560380600466),(1294,631423777755086811763161129138),(1295,8560248627436069265541),(1296,1153027620230865041),(1297,9445818463005349118097),(1298,65893984296366659362726035),(1299,8449581680390569140357),(1300,1062978720045375689),(1301,1085496718383685828),(1302,132503030710406),(1303,129757876101283),(1304,990912329042010308),(1305,77380587593335932066791632),(1306,76473782494107421224206360),(1307,1139531116543770772),(1308,1044961022799683717),(1309,1085478023464272017),(1310,1040457422299799716),(1311,9445872513898734166197),(1312,1693423835615404057),(1313,1148557009039663285),(1315,842273747243393177),(1316,8560320698774203957381),(1317,96718788372538104826142749),(1318,141304223744096),(1319,1107989974287311011),(1320,55617081703874596701413527),(1321,9445818463007429755073),(1322,626473225859619067143021371540),(1323,138554371776556),(1324,129757876101284),(1325,7932955736791659724953),(1326,7969961829224420925593),(1327,96718788228421268288020505),(1328,96718788228421268220911641),(1329,968375087236694163),(1330,1085497268072390820),(1331,8449455562006669402260),(1332,1031430430157873330),(1333,1130529413504925877),(1334,141304224292990),(1335,869278850789572753),(1336,1053944579265757355),(1337,5071147151356616502644768622403718),(1339,76472417272896590869577881),(1340,6491000002928265054895186639249440),(1341,470472832268470357780556054665),(1342,7859155249146639884435),(1343,990910129817329812),(1344,1144053409479745662),(1345,139100905775148),(1346,9335020892328396300436),(1347,102816485318804),(1348,869298094323564692),(1349,109961968525449),(1350,9335137999113988767948),(1351,9445872513900143673549),(1352,9445872512250876231885),(1353,8560194574893215695001),(1354,8560194574893215694993),(1355,9076761955202818662552),(1356,66497856896837421186056339),(1357,8707709976289488314501),(1358,1062977070778040453),(1359,131403183644834),(1360,633902075796053850299727372496),(1362,1139536614504374429),(1363,1031427131153162397),(1364,131957100593356),(1365,1697905443869343766),(1367,1148522920622030982),(1368,869299743725060230),(1369,9076653869361651925167),(1370,1085497267937902756),(1371,8560320698771720708229),(1372,9076798002144061104275),(1373,596749970494485033661232152710),(1374,8154447273364238590130),(1375,9445818463007228428464),(1376,1148557009375428796),(1378,6789122479188201341061),(1379,99517748945029),(1380,1130524467246309524),(1381,8191327264457341984921),(1382,959382182840967301),(1383,9445881518899032973502),(1384,9445872513899808121045),(1385,532372554352735999789439778950),(1387,1112518865702125732),(1389,837764099160416317),(1390,70126147164364328548991108),(1391,1932092624492609558),(1392,9076838541684244783250),(1393,1053962173263855674),(1394,96718788372538105765789721),(1395,16980484140),(1396,9445872497403912102021),(1397,846777897163399315),(1398,1135006623913361540),(1399,1053962173263904832),(1400,128657491853492),(1401,9445872508950931800244),(1402,139104127631578),(1403,139104127500332),(1404,9445872508950931742893),(1405,9224362949183414984863),(1407,628947897750370604595241828550),(1408,959370086870966429),(1409,954852741670437013),(1410,1080995318115123374),(1411,14093884482798926438459),(1412,8523265057399088816262),(1413,9445872513898734067869),(1414,96718788507646094385324057),(1415,1139539913710731452),(1416,9224362949183414198299),(1417,1062976521022054601),(1418,15906676780),(1419,14093889002891697987643),(1420,1148518522240049296),(1421,9335178527112722612397),(1422,1157564204535758912),(1423,141304223744064),(1424,141304223498319),(1425,141304224292960),(1426,12987084341976047935520),(1427,75566940325728392431321220),(1428,231455788433496),(1429,9335178533710866161852),(1430,1139514621720625180),(1431,141304359002208),(1433,6789185531782209126533),(1434,96718788372538105765781533),(1435,869298094457921700),(1436,139105066909876),(1437,99516675235989),(1438,16980484276),(1439,1139543212379906244),(1440,999917328065290387),(1441,1139541012483932224),(1442,9445872513900143747292),(1443,1135008273113710738),(1444,1062975419295498403),(1445,1148542164492017842),(1446,8560320675683184582789),(1447,12987084341976316444751),(1448,8855283931627339808900),(1449,14093889002892771680311),(1450,8892402627246401446051),(1451,815246651317002387),(1452,64382199792004273633722392),(1453,8523368657784315240595),(1454,9224412494277075681463),(1455,8892375604547783336099),(1456,8892375604548790034605),(1457,14093889002892771991639),(1458,70126147119328882098208916),(1460,1932095923094741014),(1461,9076816020391130185906),(1462,887309743919513732),(1463,9076622342513851834518),(1464,5192923331760982463072209833967816),(1465,77380661402828574096343218),(1466,96718751479049958346686489),(1467,72846488485888830138253452),(1468,9335106465120168116248),(1469,65289041744179733653012613),(1470,1044950024864448657),(1471,7859258841836089974932),(1472,1139543212245663908),(1473,8707908163812835106949),(1474,1031430430157873300),(1475,1108012517295702182),(1476,9445872508951536042110),(1477,1616840650576674838),(1478,8707908163813372436644),(1479,15237587135461891694654),(1480,84628386433217747979804692),(1481,9445872506202085826686),(1482,1139536612759609522),(1483,1144036915530088609),(1484,8782842961082180524481417367216183),(1485,1724935288440676425),(1486,1616843949178806342),(1487,38387453524891685003911241),(1488,1153060607526346940),(1489,71335183677961896250147016),(1490,633902075796053851399440351440),(1491,76775312806084401725612195),(1492,42207978898540510334971110010352074915),(1493,100617461858437),(1495,619044377214654560520776073350),(1496,9335137996365947740341),(1497,990910679707459780),(1498,1860034479021023257),(1499,1062977070777917636),(1500,8560320691627646886052),(1501,9334908288042853114006),(1502,1040432131384688790),(1503,1031449121452834983),(1504,9335025395927688126617),(1505,1040435979809603734),(1506,99517815881786),(1507,3800421132487614578713),(1508,123157450367072),(1509,900816142943199364),(1510,8560226109437932765329),(1511,9445881521099734106271),(1512,9445881521099398504607),(1513,96718788372538105564422173),(1514,9335178533708785746077),(1515,9335106469518751998149),(1516,8560262142083443769497),(1517,1153060608667033787),(1518,7969822189595405746312),(1519,7969817686545936883848),(1520,968391031162069145),(1521,64382716314359581811826824),(1522,125357748199527),(1523,8449437547608159756421),(1524,619044377214654560521313239220),(1525,1153060607123480733),(1526,16845996219),(1527,109413689352324),(1528,1026937276964839561),(1529,7859128216003466666008),(1530,7969822190145161576581),(1531,1040432681274597526),(1533,68916741670855885104251017),(1534,8560194574893215678617),(1536,7084364974254185283648),(1537,1008905833407463520),(1538,8449581680390569533588),(1539,544758907139085341769740632196),(1540,8855396511171925418130),(1541,1067478470241067140),(1542,1139515171880214682),(1543,564567156213797136540489695380),(1544,1144013822228578430),(1545,1031448573777617077),(1546,1112518865903722660),(1548,9371729704300569567366),(1549,9408668240540568117395),(1550,990909029164441747),(1551,5071174397523493800188528098189446),(1552,9335137999113988522038),(1553,9261296970277639069883),(1555,1044936280432230533),(1556,5071211537840624605330651165114546),(1557,77380144857964063338397841),(1558,887299847174111366),(1559,950359038251647110),(1560,7859263336088861835398),(1561,7268845924141164167301),(1562,954875284611965077),(1563,7010591510956984156304),(1564,9076626847213796245663),(1565,8449599696438547390597),(1566,626473528718366869693612490900),(1567,1860038329056813126),(1568,564567156693471053444235296900),(1569,8117540287063193231493),(1570,72845197051650991253946502),(1571,626472017339722409824876978308),(1572,70125077064031577861980292),(1573,9445872513899741094076),(1574,7969961814379738636420),(1575,959365687549337749),(1576,1139536614571597997),(1577,9076667381809868628134),(1578,127008962560183),(1579,8634067138275356352716),(1580,1085496718383685796),(1581,74659729681894429093560452),(1582,846777897163456669),(1583,9445872513900143796412),(1584,1080981020705308821),(1585,846777897163325573),(1587,9445602263833614090400),(1588,66498890031626628634001542),(1589,9445872508951938695356),(1590,8892199942722308997280),(1591,15200693613227263098912),(1592,9445818464106941358256),(1593,8449599694786998206597),(1594,9076816018191502762162),(1595,9335106465120168362038),(1596,1396185707433091110),(1597,1153060609606656188),(1598,968391031631978653),(1599,9113493306615820222627),(1600,567044850271465209526513451142),(1601,45641672525357862896214036),(1602,846777347407552660),(1603,74355727132375418844422291),(1604,42208120924939846275226813443329278140),(1605,609136323243999446935868211346),(1606,990910679573217413),(1607,41543364920463858403387307941611061410),(1608,8707894648615906992292),(1609,9335106465120168443968),(1610,8634058128326315778182),(1611,1139532215987470364),(1612,9445872493555621273726),(1614,8265100711259184210016),(1615,77380587593335931865243849),(1616,1148557009375502556),(1617,9335178527112722489501),(1618,596757829656321447083443396813),(1619,68916889244808477934780557),(1620,9224480048271284650147),(1621,959369537115160733),(1622,9445881522747860492493),(1624,1085497817693896837),(1625,70730277996751719241498825),(1626,1053968221517553861),(1627,8892375604549394178212),(1628,1053962173935091798),(1629,41543364890752995782598201984075350168),(1630,626466878999102127934845124741),(1631,619044376439724661944037318790),(1632,69823841895464978548695174),(1633,93699720981945936117219383),(1634,69218973125754596474896518),(1635,8117526774615044055188),(1636,5172623584649846457369666520498324),(1637,1139540462862295221),(1638,6287802016356599351716690830426116),(1639,968378385771700377),(1640,96718788372538105765666845),(1642,619044377030187124733630783666),(1643,846776247694680212),(1644,9445872513900143747260),(1645,226507986108504),(1646,77380144857966264442298513),(1647,9445818464107210014865),(1648,72846303856306408943321222),(1649,846776247694762132),(1650,128658163056844),(1651,6789108968389319229585),(1652,1053962173263577112),(1653,1139528917520195737),(1654,11806776465076047544352),(1655,1062975421308764265),(1656,1040435979809398934),(1657,72846562344937560743223433),(1660,8560226109437932511365),(1661,9335160516013486391474),(1662,9224480051020600803506),(1663,77380587633869978249011420),(1664,89070979195029),(1666,76473450461726245536760008),(1667,837768498280669245),(1668,5152341173534742342002605238239382),(1669,65289927187904619238072468),(1670,1135007166018084923),(1672,8264979114614571147327),(1673,77682892889250832248914078),(1674,6936804533563976466476),(1675,138550613155986),(1676,16980484314),(1677,1112518865903722669),(1678,5172633493307874108342654270357656),(1679,1031427680909017241),(1680,8818408463377465000094),(1681,9335137999115062558900),(1683,72846230213461798211363014),(1684,116560850493593),(1685,837768491099987997),(1687,1144052309028421790),(1689,8892362069009889624200),(1690,1139543212379906229),(1692,810742501396193341),(1695,9298240007368016109740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145428483050389 0x33c02080af025e 0x3c432f84ad0142 0x1de43d18987007e) (w 0x1f403b803b007a 0x1ae451f403b80fe 0xfe18188cc807b 0x10aa020c6531a39)) (q (w 0xa8c55f40778bda 0x1e7c650879880fb 0x199403b868c80ff 0x1e043bc8a3f0682) (w 0x1fc3d286af0f3e 0xda203bc03b0d56 0xc03b87730a02 0x1de203bc00d0016))) (q (q (w 0x1e7c3a085df1486 0x2c35986ad0f02 0x1dc01d800d0006 0x1e54284877280ff) (w 0xc005800d00fe 0x2e2ef86848007 0x198c01d86ab0f3e 0xe3d1800300ee)) (q (w 0x4fa006c58b0cb9 0x244c09f403b8b62 0x1fe2c583e480ef 0x186a050c58b0b89) (w 0x162c1f340af8b16 0x4be2b3813e81e3 0x15ca0e2c56d027d 0x162c36a42e18b16)))) (q (q (q (w 0xf962cd813e86d3 0x4fa1f3c60d027d 0x169409f442b8b3e 0x159e2d0813e898f) (w 0x85a2b6c5a3027d 0x162c30b42178b16 0x166e2c587848ae7 0x4fa2cfc5b7027d)) (q (w 0x196409f45a18b66 0x16962dd813e8b47 0x4fa2d8c5b5027d 0x195c09f45b38b72) (w 0x16de328813e8b6b 0x4fa108c211027d 0x166409f456f8ade 0x16e6304813e8b33))) (q (q (w 0x4fa2ddc613027d 0xf8409f45c58c1e 0x84e109813e87c3 0x4fa105c20b027d) (w 0x83c09f459d8b3a 0x85610a813e841f 0x4fa304c9bf027d 0x28bc09f460d947a)) (q (w 0x184e30a813e8c1f 0x4fa30acb55027d 0x2d6c09f46179626 0x19465e8813e8c37) (w 0x4fa32bcb3f027d 0x299409f46599382 0x1b56392813e8cbb 0x2e92392caff027d))))) (q (q (q (q (w 0xd6409f47758b16 0x1de6570813e86b3 0x4fa3bdcb87027d 0x283409f45a78b4e) (w 0x1e16645813e8f03 0x4fa3c3cc89027d 0x33c409f479196ba 0x1e66670813e8f2b)) (q (w 0x4fa3cec92d027d 0x2c2409f479f92b2 0x1e965d3813e8f47 0x4fa3fcccfb027d) (w 0x341409f480797ee 0x210e69a813e904f 0x4fa12cc259027d 0x273409f406580ca))) (q (q (w 0x21de62a813e90bb 0x4fa445c88b027d 0x162c49f4893977a 0x22d65e1813e9157) (w 0x4fa45eccc1027d 0x311c09f485790ae 0x23664e3813e9187 0x82472c58b1609)) (q (w 0x15f409f40218b16 0xeb61d6813e8afb 0x4fa1ffc3ff027d 0x296409f48ed983e) (w 0xa0e2c58282827f 0x1bf20eec58b03b9 0x162c3f346fd8b16 0x18441bb86a48b17)))) (q (q (q (w 0x276c0da87728fcf 0xc1db83bb095a 0x1d244c08580836b 0xedc21283bd0f66) (w 0x319a47ac0030b56 0x84426348fd8682 0x2f3247fc5b30b46 0x3422480c5c308ca)) (q (w 0x196c52e80fd0992 0x221c07486fe9227 0x1954329878f0eba 0x247647a865e8dff) (w 0x1aac53087130ea6 0x277416083570d12 0x1d340cd86ff175e 0x18a425680b51676))) (q (q (w 0xf43c18773180e 0x106c21284270ec2 0xc42686610776 0x133c4eb8c56925b) (w 0x3543b0492f8a82 0xcdc13c493f8ee6 0x1ecc35b89d712b3 0x109c571893f01b2)) (q (w 0x15043a0841b084a 0x247235bc0030ee6 0x1acc48e493f8d5e 0x1d0449689d712bb) (w 0xc3b98427127e 0x1d3406a862892e7 0x1abc5838b0d13ae 0x277459386610e82)))))) (q (q (q (q (q (w 0x248c4ad8717110e 0x21344b987510eb6 0xef421387611106 0x213600187730776) (w 0xd7c06f8bbb0f1d 0xe4c0878ae306aa 0x2cec3a6819b161a 0x109c27b8629016a)) (q (w 0x1b7438b841b084a 0xc3b987610d5e 0x4e41aa8c0c930f 0x2c340af839315c6) (w 0x2d459d874d0336 0x1c5c20d8425084e 0x220a4cbc0030df6 0x1d74571878f0cb6))) (q (q (w 0x2dd42598b0d06be 0x18a44eb87dd034a 0x10942138987132e 0x1c5c1dd83bd0836) (w 0x1abc3ac873b0eb6 0xc3d987730ec2 0x2d4242886c930f 0x1d745e2873d19c6)) (q (w 0x12cc586832d0a3a 0x275c3ee81a50a8a 0x1b7438b84270772 0x1dcc3ac873b0eb6) (w 0x332a242c003064a 0x2c341968ae315ee 0x109c3148b3b0e9a 0x1d6c38b841b084a)))) (q (q (q (w 0x1212436c0030ee6 0x1d844c3886d09ee 0x2e42242c6af0f66 0x1e3c671875d016a) (w 0x1cf4441844f0ca6 0xca41968ae3178a 0x109421389d70fba 0x1dcc1dd83bd0836)) (q (w 0x1d72436c003064a 0x1e3c3eb874d1722 0x2d435b8b3b0ca6 0x18a41868883089e) (w 0x4341dd83bd125a 0x113e00187730e82 0x1240a086ff1099 0x57c08780a509c2))) (q (q (w 0x1b8c37c87dd0df6 0x152c046831f0e62 0x5f4018839904da 0x1c5c3a0886d0726) (w 0x13dc3ac873b0a8a 0x113c4eb86b3034a 0x1d6c36e84850ec2 0xc38d84270ee6)) (q (w 0x23638b8bd28063 0x25cc32a875b0f1e 0x1f7408681b5109a 0x109c3b989d70d66) (w 0x1132052c003061a 0x2f4c4af87110a3a 0x194c59389dd06ae 0xeec1dc80a50eba))))) (q (q (q (q (w 0x1d84330810d036a 0x69435987dd09ee 0xc213877313ae 0xe040a98c0c814b) (w 0xb4c67189110102 0x2b8c5e283370642 0x109c3148515014a 0x1d84330841b084a)) (q (w 0x1f5a0a0c0030ee6 0x54e0da86b712ba 0xc3419480a51259 0x2cec018874d02a6) (w 0x4340da8741016a 0x338c39e40318ec2 0xc94194832d178a 0xc431481410fba))) (q (q (w 0x1d043b984270ec2 0x121449f40318006 0x4343d981b50062 0x109c49787728063) (w 0x1a3c000841b084a 0xc1c780310ede 0x144c6808628814b 0x50600184270e9a)) (q (w 0x1e3c4ee8655164d 0xc1c46641538006 0x1d6c38b8bd315c6 0x1d840678153123a) (w 0x1acc05287410cc2 0x1dbc49787d70282 0x109420d84270062 0x130c25041418006)))) (q (q (q (w 0x1aac3578c9882a7 0x5f6105856c82bf 0xf421e8abd1551 0x20a415587211206) (w 0xf643c836f0cda 0x20a0dac0031349 0xc4c240838006 0xc7e00189d884db)) (q (w 0x277a153c003054d 0xc4f243818006 0xe0e0018382889b 0x26b2227c003155d) (w 0xc55844858006 0x152e001889c89c3 0x220220dc0030835 0xc1dd466d8006))) (q (q (w 0x109e00184268777 0x109235bc0031365 0xc1de44258006 0xede00183b6877b) (w 0x21fa371c003112d 0xc59346f98006 0x1bfe00189ea8df7 0x2db2390c0031459)) (q (w 0xc56947318006 0x21360018c068e9b 0xbd2436c003185d 0xc65f42f58006) (w 0x1e66001879890ff 0x1e8a0d7c003035d 0xc31447a38006 0x22060018c308c53))))))) (q (q (q (q (q (q (w 0x15a441c00318d1 0xc62240578006 0x13e001804e912f 0x50a44ec0031179) (w 0xc55d41438006 0x24460018cc4917b 0x320204bc003012d 0xc616491d8006)) (q (w 0x24be0018a16925b 0x32520d4c0030351 0xc476493f8006 0x24e001809291db) (w 0x30624aec00314e5 0xc10f49738006 0xdb6001836c843f 0x5ea08ec0030239))) (q (q (w 0x140455440038006 0x35c414417b8a22 0x261465e88f6930b 0x34622e8c5d102f6) (w 0x240c2e88987883a 0xc6c15588288ba3 0x233441449978cce 0x9e44cb83a3130a)) (q (w 0x7dc2fc43a382f6 0xaac63082d31176 0xe8c4148007000a 0x240a1d1c5d110f2) (w 0x9e22e8c4291a32 0x17e64778b230a12 0x521d1c5d10745 0x193a2e8c2b70572)))) (q (q (q (w 0x29da45dc46f0b6a 0x17445ca4985860a 0x21e41d188f71052 0x51419043a390be) (w 0x20a20a2c00f0486 0xe8c48142438606 0x265e06785d68747 0xbb24d0c0f90105)) (q (w 0xe940da89a581f2 0x13841d849ad8612 0xeb402984e09363 0x9ec22783889367) (w 0x18c466f81910706 0x27a4dac6a10d3e 0x275c4f7860b1452 0x179c2df8ca1195a))) (q (q (w 0x250204fca4d11e6 0x1fc5f048f3867a 0x1b0c54740dd81ba 0x23c04c86a69377) (w 0xdc427089e3035e 0xc241048a4f05ea 0xbd6268891c811f 0x1a9e1d586810761)) (q (w 0xa8c2ef85b90c61 0x176a48ec5b30d86 0x26fe33181c50b72 0x32ca4e0c3c70cad) (w 0x300c18a49c793ae 0xce24e6c9350fae 0x235219cc8230196 0xd041818267139a))))) (q (q (q (q (w 0x208a4e6c8f11046 0x184c1c449d59792 0x184e2d986590ca2 0x192c32cc8b911d5) (w 0x32744ea82d113b3 0x23bc46a88f11046 0x27e04f88ea93ab 0x23ac4edc56b1171)) (q (w 0x23c441189d513bb 0x277447749d591de 0x23aa4eec8f11046 0x23c428a834b06c2) (w 0xd8641188d511de 0x208c47789d911e1 0x32745e482d293b3 0x276441188d513ba))) (q (q (w 0x1826261860893b3 0x23c446a809f11dd 0x25bc5888cb4813f 0x256c2c489d70622) (w 0x179c2df8c590e12 0x1abc58688eb0e22 0x235423788ef013e 0xc941b087e30f7e)) (q (w 0x27344398d11058a 0x23c44ec833710b2 0x208c4ea82fb107e 0x27c3218658813f) (w 0x27e41188ef11e2 0x220a1b0c5b30ad9 0x16244eb83c709b6 0x16fc62c89db0c92)))) (q (q (q (w 0x23ac0f988b90bce 0x23c441188ef013e 0xce422b409f91aa 0x208c18389a31326) (w 0x1c843118bce8673 0x184c10b822d0466 0x44778b2f020e 0xaa415687d7009a)) (q (w 0x273432586410c8e 0x23c421b8339066e 0x6411809f060e 0x416880cf11a9) (w 0x2f2404f8823060e 0xf9c34f40019046 0xbf41548be6813f 0xce62f3865c820f))) (q (q (w 0x2ec222bc3e101ed 0x6441d746138076 0x188e1a58c98875f 0x259a32cc48705a1) (w 0x193a049c4730126 0x259c248465d825e 0x15f23dfc3c716ca 0x2a4a2bec03b025e)) (q (w 0x15ac1de47d78612 0x208e5a58cb48fc7 0x1adc23780bd091d 0x3140f281f501e2) (w 0x13e1e38059009e 0xa8c51d84e10759 0x224a062c21105fe 0x29ec09643ad8552)))))) (q (q (q (q (q (w 0x26a453781af09c2 0x242241fc2a905fa 0xc0c16841bb8376 0x314a42cc2ad03c6) (w 0xbec16848738b46 0x16b437a48938552 0x23ae15a8c8691ab 0x2ff2477c0cf05a1)) (q (w 0xf8408248f18b86 0x26cc03b41058b6a 0x83452889a89213 0xa4c0414967835e) (w 0x16dc3514293853a 0xf1c268826c853b 0x26ce1b28b9884db 0x164242bc36510ad))) (q (q (w 0x114a2c8c4470896 0xa8c3eb49cd896a 0x6943598b248faf 0x134402749d5897a) (w 0x275e5ce8590809f 0x131a1f6c6e507d9 0x271a372c5b507c2 0x276632286630cca)) (q (w 0xcc436182a306d9 0x44004871a86db 0x17c430b49dd8026 0x198434888ce8c2f) (w 0x284a4efc4490896 0x16e451949e18bc2 0x10f621e8b8c93cb 0x2266c4cd0001)))) (q (q (q (w 0x1b0400046bf8d7e 0x142628480008d83 0x2267c4cf0001 0x153400046c78d8e) (w 0x143e28780008a9b 0x20dcc1b90001 0x142c00041b7836e 0x143628680008a17)) (q (w 0x2283c5070001 0x14b4000445f88be 0x14ae29580008a5b 0x2298c5310001) (w 0x153c000452f8a5e 0x118e23180008a9f 0x22abc5570001 0x1564000446788ce))) (q (q (w 0x15462a880008ab3 0x22aac5550001 0x132400044d389a6 0x156e2ad80008993) (w 0x2260c4c10001 0x154c00041bf837e 0x13f627e80008aa7 0x227fc4ff0001)) (q (w 0x6cc00045298a52 0x6c60d880008367 0x20d6c1ad0001 0x6f400041c18382) (w 0x15962b28000837b 0x22aec55d0001 0x158c00045618ac2 0x62af80008ac7))))) (q (q (q (q (w 0x14e229ec5410a79 0x150429d45398a82 0x11a62a084688a77 0x11aa236c54108d9) (w 0x1504366446b8a82 0x136e2a084da8abf 0x146a28cc5410a31 0x15040e3451b8a82)) (q (w 0x135e2a084d6838f 0x135226ec54109b9 0x150436544d58a82 0x15062a086c88d97) (w 0x310a364c509192d 0x16fc25446cd89a2 0x25ce03d89728953 0x27623f3c6bd0fcd))) (q (q (w 0xbfc00149d9899a 0x115e26584568007 0x1f5a0ddc3090375 0x1e445e47d78b86) (w 0x271e26689c6917b 0x259a484c3091211 0x107465249678612 0x52e281814a93d7)) (q (w 0x231a25bc4b713a1 0x142434449d18d86 0x231a4ffc9d913df 0xd0433186870bbe) (w 0x2772503c9d11036 0x282e3448c7b09fe 0x143434685ed118d 0x281c505866513ba)))) (q (q (q (w 0x27464e8881b0682 0x19944ee850d0781 0x15bc10586e48783 0x49c29d8508940f) (w 0x1c92506c0cf0bae 0x19041578b4d084e 0x2e142d882671192 0xd04097830314d2)) (q (w 0x210c46346138c26 0x1c403787971036 0x1054209840f00e6 0x1c942d685908e4b) (w 0x12d422484528b23 0x1642229c725116e 0x114e229872b0dd2 0x346439084630c71))) (q (q (w 0x56a2c8c5ab118e 0x12e445987b70a12 0x30fa0adc81b095a 0x275a50bc449088e) (w 0x114c44f859102b6 0x1c9445b8449088e 0x56e2958531165e 0x13fc2a783af0a7d)) (q (w 0x34bc0c283ae88a7 0xd0418184530d12 0x277a1d7c15b1036 0x27fc344889f1736) (w 0x114e28487250892 0x1eda298c8d1117d 0x133429880cf161a 0x1db45cd8717113e)))))))) (q (q (q (q (q (q (q (w 0x2144284835b0d2e 0xd2c19b88b30ee2 0x1c403784490896 0x1054209840f00e6) (w 0x112e35787251036 0x1abc22584531165 0x233c45b83af10d6 0x285c66d415b82b6)) (q (w 0x56e590815a875f 0x231c4e185e70f2d 0x16b41d786af119e 0x1bc25684cd113e) (w 0x104c207807300e2 0x2c842848725082a 0x2dc431f869e8a63 0x153e23185e70c3e))) (q (q (w 0x233c4ce88c71386 0x1646284855d0d5e 0x153e284854f0ab9 0x233c4ce89c3118e) (w 0x14c42c884530896 0x112e45985091642 0x1e5a229c5091165 0x21aa298c5ab1762)) (q (w 0x22dc0ad844b13a2 0x1c4037853082b7 0x1054209840f00e6 0x111c4eb88c71036) (w 0x56c25887250892 0x12c41d7444b916e 0x112c43586b3116e 0xf1c0b7415b82b6)))) (q (q (q (w 0x16b444f88c70f2e 0x1bc459815b0b56 0x104c207807300e2 0x56e392881b082a) (w 0x21442a3871517a5 0x20dc46681a109ee 0x37418387710bae 0x22cc3db8ceb019e)) (q (w 0x1bc2248445097a 0x104c207807300e2 0x56c392881b082a 0x15a44f0889e82df) (w 0x27742d585ad0f2e 0x1d4c28885010cbe 0x13dc5a787391166 0x103c039807100de))) (q (q (w 0x5bc39284150826 0x1e5c18c889e875f 0x1bc32f85ad1166 0x104c207807300e2) (w 0x5bc392815b082a 0x9438d406f875e 0x2bac0bb89a305aa 0x1f6c183834b018e)) (q (w 0x27540c981a10f6e 0x1bc3ac873b164a 0x1acc0b7881b075e 0x2a2406b88b280df) (w 0x1bc435834103e2 0x24d445940719036 0x99c1a080710e36 0x206c037886b0606))))) (q (q (q (q (w 0xd0462f8a0a80df 0x1c60378b231036 0xf02039c50d0d19 0x206c1a080710cc6) (w 0x1c6463806f1646 0x1bc0ad84c11165 0x123406781c282df 0x604459846f13f2)) (q (w 0x274231807f0946 0x1c9440d85610aba 0x231c0b7807102b6 0xfb204ec06f1642) (w 0x111c2228a41097e 0x271c4ec800a875f 0x227c2d683ae8017 0x28341df87b70016))) (q (q (w 0x1c9440d846f1766 0x14bc59088c702de 0x14b446786af0a52 0x21ac037815b013a) (w 0x1bc22988b300e2 0x1be1f081528017 0x1c62d0812f1425 0x157204ec4670899)) (q (w 0x31620a9c45f0a0e 0x2c465415b83e6 0xffc09788228017 0x7cc21b416f88de) (w 0xf060f9898a875f 0x193a1f6c5bf16bd 0x2daa1ffc4f109e6 0x30420d440f89d6)))) (q (q (q (w 0x16fc0f287e91552 0x2bd42c385810052 0x19143ee84910c86 0x3063318665196a) (w 0x191424880bd0029 0x104e3318665196a 0x10562df81f31051 0x30606c81590181)) (q (w 0x104c052878314d6 0x4400980090922 0x161c2f8867b0cf2 0x191432185bf082a) (w 0x198c3328cb50ce6 0x3660ac80d8882b 0x4424884130181 0x179c33c825f03e6))) (q (q (w 0x16042c28a390be2 0x32d43228643082a 0x292060c6630cca 0x2bbc00880130012) (w 0x24288849084bf 0x199433186450052 0x3045c088da8827 0x16fc41444158c86)) (q (w 0x111e1a08b36888b 0x1052039cb2300e5 0x306060881f03e6 0x21dc1088a6307c5) (w 0x112622f8564882b 0x1b6a070c00b01c1 0x2c03a444b8016 0x113600586d680eb)))))) (q (q (q (q (q (w 0xd2229c00b12d9 0x2c66640358016 0x2e00580888947 0x18d2044c1f3103d) (w 0x112a275c07b015e 0x59459d44f18da6 0xcd41558a09066a 0x23b20b2c81f10ce)) (q (w 0x179413144f3913a 0xd045444245848a 0x16d4237806e8a5f 0x2c3c195801080df) (w 0x16dc04f45318182 0xaa42d1864e813f 0xcfe19f8aea8a8f 0x164623884fd1215))) (q (q (w 0x14622f2c4ef0a75 0xcdc66585ff02ca 0x13fc4334165903e 0x13fc286825e8ce7) (w 0x17742f488668cf3 0x1a5e3ea88668bbb 0x1b4e1a080c119b1 0x1b5e46e83411a51)) (q (w 0x2d1236dc5ed1519 0x237446b87158182 0x6cc0e080828e37 0x70654583b28367) (w 0xece2da83e109c9 0x286a392c52d0941 0x297a3b8cc5d15d6 0x14343424797865a)))) (q (q (q (w 0x1f7c58688548f6f 0x13723eac34b066e 0x11d427284ab01fa 0x1f6e32d84ff09c6) (w 0xcdc3ef86f710a9 0xaa44e446f78696 0x13fc28688669037 0x1a5e28686969047)) (q (w 0x20de46b884311b9 0x235c428c6d311b9 0x22762f388dc90d7 0x1f5446e489f91ae) (w 0x1eec520875b0e2e 0xf4c0158ac705a6 0x160c3ba864b0862 0x7cc2df858918b2))) (q (q (w 0x235c44f86af0d1e 0x21bc41b88a30b5a 0x30419b868687a7 0x227c46b88dd0863) (w 0x1d8c27288d28fab 0x19e443383f107f6 0x162460a843d1542 0x1f7c0448b8118b2)) (q (w 0x237438d89e90696 0xf4c2de87d510aa 0x1a3c46b886f113e 0x19ca1e9c8d710a2) (w 0x1bdc62c843d0d66 0x248c38881f30b7e 0x1a1c2188855110e 0x23742f380c10e2a))))) (q (q (q (q (w 0xfee435886f11ae 0x1dca218c5e70861 0xc1c21b85890042 0x179c0f985bf13b6) (w 0xfec3dd88dd0043 0xfee16b883711ae 0x194c27f852d0d2d 0x7b41f984dc886f)) (q (w 0x138c5678389031a 0x26d432485190c22 0x2e040108589087a 0x10c421b81f30b7e) (w 0x30465086870696 0x21ac41b88d70bce 0xfec469865305ae 0x8646e83d311be))) (q (q (w 0xafa0c6c2fb1241 0x190c33585dd0812 0x7b61e988df11ae 0x10f42278acf10cd) (w 0x26d430581f3031a 0x7b4010883b0caa 0x237c46e8ca110d6 0x235c2df88d707a6)) (q (w 0x2c2a010c8d7113a 0x6e4041418d8a0a 0x8601088da83db 0x142434242bf903e) (w 0xfce19a8a9887a7 0x20a1d7c307075d 0x3d405c8ce701fe 0x2ec07a883e8173)))) (q (q (q (w 0x8cc14c821687f7 0x1c02685f7020e 0x241a083c1f3060e 0x6c1e888850d06) (w 0x33c16882ad0e82 0x7cc1d7805111be 0x30e43cc401b860e 0x20a028c2a90422)) (q (w 0x25cc4d5440992e6 0x23ea218c72d01fa 0x16ac119401b8036 0xdac5408686886f) (w 0x237c48389f7066e 0x17842b48cee89bb 0x1d4c47d865f03e6 0x12f43598b350e26))) (q (q (w 0x188c1b585090fda 0xd5c483801b0f92 0x212446f84dd10c6 0x2d1447d436b90fa) (w 0xdac483899d120a 0x304418a874086d7 0x241a18ac9351346 0xdac18183150682)) (q (w 0xd0418a436b91be 0x16b452043158606 0xc9419b8a7889bb 0x1c4c3a98a408a0b) (w 0xb4c45885050b5a 0x192c2c4887f078e 0x16fc19c85e70c7a 0x6942af8b8113b6))))))) (q (q (q (q (q (q (w 0x23ec0f980c1149a 0x21f41b586ab1092 0x6c3e488df062a 0xd5c492436b920e) (w 0x1384559874c8a0b 0xc5446f45dd8cb6 0xf5218ac90710fa 0x30c4418491099a)) (q (w 0x2412311c005001e 0x35c061803113b6 0x237c48388fb1006 0x6c3e4836b062a) (w 0xc562e089b88037 0x159a00dc01b1059 0x844439436b825e 0x35c20d467385fe))) (q (q (w 0x6fc1d846978186 0x22c2a146f78d8e 0x1ab45c7408b92ea 0x1c643a285ae8e37) (w 0x2ccc1db40398072 0x268c49a80cf146e 0x1f0446b8ce5060e 0x1a2a2d7c8f9104a)) (q (w 0x347c41547198bce 0x190431d87190f8e 0x16e42d7812f098e 0x25c2263c56d0b8a) (w 0x236c3e28787060e 0x131c47b89031052 0x240c1a58828898f 0x1df400588128b5f)))) (q (q (q (w 0xc941a2833d0696 0x1d060f989688e5b 0x20ac3bd80c9060e 0x1cb43e388dd11f2) (w 0x10b427d87d9098e 0x163c1ed82010b56 0x13dc258865f092e 0xc1c067874089f7)) (q (w 0x237447c882b0ef6 0x8ec22947418f8e 0x2c18787f5047a 0xd241a083370efa) (w 0x1c52005c3250e1e 0x20a4409823b8d86 0x209442e87ef19a2 0x1ab439687d90016))) (q (q (w 0x20a2005c707006e 0x1d1641280c10e32 0x1c6434486130abd 0x12c424b83db0182) (w 0x1d360f886288c27 0x33c49a82d51346 0x184c3e088d7060e 0x13dc27d800b0e8a)) (q (w 0xed401b87110d1e 0xb6c07680df092a 0x125c1ed858f0e82 0x197c291876b0e3e) (w 0x1db438382d90402 0x1c6c3a884b113ea 0xe2005c6ad118a 0x1cdc005854307d6))))) (q (q (q (q (w 0x1dac38f84970b1e 0x1c1c16c865f0a46 0x1c6c3a889f50eda 0x116a005c6ad0962) (w 0x163c39b854307d6 0x148c3b5871f092e 0x1db438382d90cbe 0x1c6c3a884b113ea)) (q (w 0xed600584110d5a 0x24d4580874d05a9 0x1f0446b8307018e 0x1cb43a2861307d7) (w 0xed427b84f90fb2 0x1d0401b868f0016 0x1c7c24b83db0b1e 0x80432f85230ed6))) (q (q (w 0x27d43b6870705b2 0x231438d87510962 0xcac263400b8d5a 0xed63a083eb0182) (w 0x1d1201cc4590071 0xe43ec872d076a 0x1d04005808b09ee 0x80406f83db0b1e)) (q (w 0xdc16c82db092e 0x1db43b587070e3e 0x1d4432f85ab13ea 0x1a3c462871b0e6e) (w 0x2e29184b10d5a 0xde02c84d1026d 0x212a01cc36d1051 0x1b4a045c3370682)))) (q (q (q (w 0x21fc46b436d8d86 0x207446689a303e6 0x1ec21dac2ab0cce 0x22c1da8303060e) (w 0x1eac01c8812876b 0xb4a01cc77d076a 0xd7c01c43b590da 0x1254006800b06ca)) (q (w 0x2d8a006c68f05ae 0x1d9c16e865f0b1a 0x1c9c39487070ea2 0x12c435684990e5e) (w 0x3600680e90a46 0x2caa01cc12f0b05 0x346216ec829167a 0xcc413c8bdb157a))) (q (q (w 0x13dc0ce87e887d7 0x261434588f30f8a 0xfac36188db0746 0x148c19882dd0556) (w 0x210c409419d8cce 0x6760ce887910ea 0x242a1f5c0d71979 0x5f4212441189a2)) (q (w 0x5f609785b11472 0x1ab4006819d0ef9 0xd941af83550962 0x676415800d8016) (w 0x1eea14bc297035d 0xcbc534445b96b2 0x23e443d832f8556 0xd941af819d0efa)))))) (q (q (q (q (q (w 0x31b2005c00d0016 0x142449b419d8612 0x118c2b24497899e 0x14fc2b14499899a) (w 0x158423184d8898f 0xd7c5da44d98ac6 0x13ee05e8c0889f3 0x18042c685b506d5)) (q (w 0xeea1b5c2010b56 0x24122a1c4730792 0x1aac357899d053a 0xa74690869e853b) (w 0x1aac4ce838f0b6e 0x163635789051206 0x192c2b483c51159 0x160c2c48c150b5a))) (q (q (w 0x16ac06089810072 0xa44147844a8073 0x5a60b481c2878b 0x2952225c255069d) (w 0xeea28bccfd0a2e 0x6c4041458f88e6 0xf445074613837a 0x17043df471b83ea)) (q (w 0x11bc32987248e3f 0xcc42fc47278982 0x23dc46488288bf3 0x14c4d847299206) (w 0x1cb6180822d12ce 0x1cde3d189090e51 0xad4159804d0ec1 0xa8c41447418552)))) (q (q (q (w 0xac39847458552 0x1dee2c288248e9b 0x1e1e46e80cd0f65 0x1e1a3d1c2a91049) (w 0x1d343d185870cfe 0xb8c1d883ab025a 0x1d14116896705ca 0x192c15a82b30e82)) (q (w 0x133c46d42e58602 0x2d1a3a0ca030a82 0x19fc3a080f50232 0x1d162df82e50602) (w 0x14e238dc71b0c51 0x15cc354474d89c6 0x1a9c32185690a82 0x1c6c3e185870e9a))) (q (q (w 0x83417588db099e 0x47c08c822d0f36 0x47439b80f501f2 0xc041d08a5b0752) (w 0x4663a285bf05ca 0x2c8c096848709a9 0xbb43a08ad7044a 0x16fc3a2811905e2)) (q (w 0xc041d08a5b023a 0x3cc1a9411985ca 0x19fc1db89150e82 0x18fc62d8c150b0a) (w 0x20c1c0883f0c7a 0x834029811f024a 0x8bc2ec82370bee 0xea417283010232))))) (q (q (q (q (w 0x20fc41240f38742 0x49606788248233 0x2c8c3a041198232 0xea408c84d50dee) (w 0xb9418083a114b6 0x1b0c47c411981e6 0x46408f82370142 0xc041d4873701e6)) (q (w 0x4661a0882481e7 0x1ae447c42258a82 0x1d3c47885c1044a 0xc041d480f309a6) (w 0x1504223882481e7 0xeac3a783750b82 0x896079811d0602 0x2c642a08447103d))) (q (q (w 0x134417282250542 0x89415188f0844b 0x16fc47c42258602 0x1b0c2708053046e) (w 0x47418082a3033a 0x10cc508419d81e6 0x8c4468469086a 0x1f6c489422f8056)) (q (w 0x15dc50880bd09aa 0x1bec056864f0aea 0x28409680c1045e 0x8dc10482e705d2) (w 0xdd40298541045a 0xc041d584e106e6 0x1fc079811d05ca 0x6760ce8737044a)))) (q (q (q (w 0x18f44b884870ef5 0x88c110812d09aa 0xe9407c85dd0702 0x6740da82a1135a) (w 0x4741728301044a 0x3e43a0419d81e6 0x1b1c1728301036a 0x20aa112c19d1646)) (q (w 0x14c11b80a114d2 0x2c8c11283ab09c2 0x3cc0ce86c709a6 0x47417287370602) (w 0x3ce36188288143 0x1b0c456411d968e 0x45c168811c833b 0x14c27082ed01ea))) (q (q (w 0xb9418089ad045a 0x6ec4d08130823b 0x239a112c1af0602 0x8dc011888d0c5a) (w 0x45c0da80830eba 0xc0407a80f901fa 0x83411281af0412 0x2082117c0a1023a)) (q (w 0x8bc09a80530bba 0x8340d782e50602 0x1d72150c0a1023a 0x2fd41fd80530bba) (w 0xc0411782a1026a 0x6bc10480a105ca 0x1eca117c11d041a 0x2fd410483fb088e))))))))) (q (q (q (q (q (q (q (q (w 0x8340d783010142 0x3cc41542a1823a 0x240455442a18542 0x109c212841b0e66) (w 0xba624a80f1076e 0xba406580cd103d 0x3d411782090e6e 0x3e404180a1044a)) (q (w 0x28608e820d0542 0xf7425a8b8b0b29 0xa8406f80a105d3 0x1cdc08e8201045e) (w 0x2c641ba8a208143 0x259a08ec0a105ca 0xb44412422f852e 0x20a14bc2e50602))) (q (q (w 0xa8607c82e71442 0x269214bc125052d 0xc0439681b5073a 0xb96050822f0006) (w 0xa8c11084fb0259 0x8dc2df84fa85d7 0xec4270805314de 0x8bc050830105d6)) (q (w 0xa82175c2e50412 0xa86172820d0142 0xa5e15082eb052d 0x30dc11084d517bd) (w 0x2841808a210762 0xbae15082e5045e 0x138402984d50269 0x8bc180829705d6)))) (q (q (q (w 0x1ca214bc4950542 0xbae270839d0dfa 0xbac1d882a30e51 0xc08e8301052e) (w 0xe39b80a1045e 0xc0402982211361 0x476172822f0142 0xc110c4cf057d)) (q (w 0x28411782a1026a 0x2092001c11d0602 0x235a050c8290b7e 0xa8c11b85bf024a) (w 0x8bc150811d025a 0x37446d411d8602 0xc4738737023a 0x13841764003823a))) (q (q (w 0xc180821d00a6 0x26a40d7812c823b 0x3d405e81258602 0x6fc2678136843b) (w 0x8be0fa8824826f 0x261468b429783e2 0x87400180a10552 0xb961fd881e8543)) (q (w 0xa841728a1b103d 0x10cc23642a18006 0x1b3409b81bb080a 0xb401488db09a2) (w 0x6d44f1413781e2 0x134450f8bdf0d6e 0x87430381af0602 0x6ee39b80dd01e2))))) (q (q (q (q (w 0x37c09280cf0ec1 0x3743ae873305d2 0x8d4100821d0e6e 0x52175c1bb0602) (w 0x87610e82eb0546 0x278c0da83731349 0x7360018301039a 0x80447182e91031)) (q (w 0x37c07c81b5046a 0x7c40fa8029024a 0xc0406e81bb043a 0x6ee0e680030e6e) (w 0x155c26a8901026d 0x8d444682e71442 0x3f40da808301e2 0x94092822501f2))) (q (q (w 0x1cdc180802d0052 0x6ec30381af0006 0xb943b940258542 0xa840e681bb004a) (w 0x123c36b881e804b 0x3d400f892d0776 0x9408e8117023e 0x17446b41258006)) (q (w 0x8a4047863f023e 0x45c001812503ca 0xe0128059023a 0xbb41be8c59049d) (w 0x9dc390829f01f2 0x8240f2875f0bb2 0x2062012c3010566 0x134399808f875e)))) (q (q (q (w 0x23c4544117804a 0x206208ec5ad011f 0x9408e8733020e 0x16ac2d688ad1152) (w 0x8240f18232823b 0x4960658baa823f 0x4de180811f0e66 0x1ccc0f188ef11ad)) (q (w 0xaa409b804d022e 0x22b44a683011032 0x20a047c08f022f 0xbc209bc14d13a6) (w 0x20c059837d0c7e 0x4de15a89d3026e 0x238c40180cf11a5 0x2f8c1ec41af9042))) (q (q (w 0x260a0ddc00507aa 0x340467341cd817a 0x25e4414421d8f9a 0x8960ac8d3911ae) (w 0x13bc2f289f102a9 0x2e40598b410312 0x342c26480fd08ee 0x37440f40b38602)) (q (w 0x6bc07e8795199e 0x14c0de81348173 0x64403f8aca8453 0x262410682110106) (w 0x2fd402c8053189a 0x6bc07e8301026a 0x2dec62642338172 0x6bc07e830105c6)))))) (q (q (q (q (q (w 0x1a6c15f424f8172 0x207a13bc65b0862 0x84406e8d0b0196 0x6bc180824f1312) (w 0xee413b8ab88197 0x48405c89b700fe 0x8cc32d80fd1a16 0x93c4c4821101ba)) (q (w 0x37606581af0602 0x37452e80f70775 0x196c07e89b70196 0x207a065c301035e) (w 0x6bc06584c5024a 0x131418089b70ee6 0x6bc07e865b0196 0x2cc05d881e81bb))) (q (q (w 0xad41808a63041a 0x32c26280dd0172 0x131440f40b3835e 0x2cc03f821116de) (w 0x3f432d80cb0996 0x8bc11640b3835e 0x207c066812d090a 0x89205cc301009a)) (q (w 0x20c029897314fa 0x27c4523837d0ec2 0xc042c987cd1022 0x45c02c89988177) (w 0xe2c58381831736 0x148c00183011022 0x27d2065c0b3105a 0x4d426888191736)))) (q (q (q (w 0xdf4041805312e6 0x20b435985230196 0x26dc4038655103e 0xd540598301001e) (w 0xe2c4b98a7c81bb 0x2f44c181890106 0x23ac32a881f01ef 0xc0406e8761056a)) (q (w 0x2f8a06ec0b90006 0x168c5cd808f00b2 0x23e059830111d6 0x45c02c88971051) (w 0x23c3b088071736 0x207c4168b070a46 0x2041bd83851022 0x2cc18080b901ba))) (q (q (w 0xdf4204812c811f 0x1d84065804d019a 0x844104820d0602 0x207c07b80b9811e) (w 0x23c171820d0006 0x1ad45c481ba8197 0x1a3c414882b146e 0x165206ec41d017a)) (q (w 0x13a406e40f78e7e 0xb8c05e898302aa 0x56402989f1070e 0x824065844f043a) (w 0xc4206ec301011e 0xfba07ec0f70e1a 0xcc3f7871d0096 0x165437083c50e86))))) (q (q (q (q (w 0x4f407786ef0dda 0x1c4c1ca80fd0276 0x1acc08e82e901ee 0x12b4268881907ba) (w 0x33409681330122 0xb5c06e8761002e 0xd543bb80b3021a 0x27c440882110402)) (q (w 0x8740d08053010a 0x23c10480cb089e 0x892019c81f0602 0x56469c80bb009a) (w 0x16426a404b8602 0x3404042c131025a 0xc0402587cd0352 0x82410680b3092a))) (q (q (w 0x3fa025c033011e 0x313c041876108e6 0xc043e6821d1666 0x2ec00280b88197) (w 0x5646958d3913e2 0x824019804b0196 0xce180808f041a 0x1814301817908a5)) (q (w 0x2e7c61b842f08b2 0xc0441689730a46 0x147c3ca8777102a 0x23942c3404b8166) (w 0x20ac1e881f50d6a 0x61444886a9104a 0xba047c6550602 0x24441283d103ea)))) (q (q (q (w 0x192c323808f186e 0x1ce4025865505e2 0x20642d686b301ee 0x4b409984ad09a2) (w 0x834100804d019a 0xcc3ca830105da 0x4b2017c1a10166 0x2062025c05312e6)) (q (w 0x204401b8b071736 0x12c61b813702fe 0xbc432a882d0a46 0x1d8415a80bd1306) (w 0x1e5418089af005e 0x212017c0b30066 0xde18080b3092a 0xda017c02f103d))) (q (q (w 0x1f3406581a91a02 0x26bc176820d005e 0x15a017c3010066 0x1d82019c901005a) (w 0xc0439080250bee 0x12e2228829006f 0xbc07a80f9104a 0x136267881e805f)) (q (w 0x14e01783010452 0x6dc0d884fd02a9 0x260c098848d026e 0x207c26780bd08e6) (w 0x2840128761056a 0x14c01783011052 0x3d407c804a804b 0x1345fa4025804a))))))) (q (q (q (q (q (q (w 0x28401b80f90362 0x1401783011052 0x2012002c825004a 0x1faa012c8f90692) (w 0x13fc2b1402f965a 0xbf449440378a56 0x6d454a404b8552 0x13617f837309c2)) (q (w 0x13ca029c02d1865 0x61c27a40578982 0x2dcc68986a8810b 0x55416482e70202) (w 0x193c1b484290ba6 0xaa432a8661119a 0x22f2047c47300aa 0x6cc1d8409188ca))) (q (q (w 0x2c8c47e40b98d8e 0x133c28585608177 0x140451840cb836e 0x24d406b873c81bb) (w 0x174239886c81df 0x3e644187ee81ef 0x1fbc07ec4d10819 0x268c077859681ff)) (q (w 0x15ac18a40ef85f6 0x3bc16580250203 0x1ea406180d70062 0x4762d28a06822f) (w 0x45e08b83c11125 0x1f2c36486c11615 0x1abc5868b071012 0x1b04231855c8243)))) (q (q (q (w 0x14742918509099a 0x1f2c59686ea824b 0x15bc2cf86e4825b 0x1c8c34341318426) (w 0x1a7a099c6b51582 0x193c16985d30d02 0x198c154865510fe 0x19840998808826b)) (q (w 0x4de2a184928267 0x4ee28484cd1106 0x45a09ecb0d0fe5 0x1fd43f787ff01fe) (w 0x45e32e880481ff 0x298a0bcc2a90caa 0xbec4018c1b011e 0x6a6154889310ca))) (q (q (w 0x1bd406f82fb136d 0x1acc0d480b510fe 0x12fc2d686550552 0x6a602a87cb0336) (w 0x1ea40d484c10e49 0x1fec0bc807f17c2 0xb1c16f41798caa 0x1c2b581d912d6)) (q (w 0x1242007c2a9001e 0x3c43f88ab0af2 0x142459789ef07a6 0x3e15486550c9e) (w 0x1ff402e851d0269 0x13dc2888cd50a8a 0x21fc441848f024e 0x1cec54b86550552))))) (q (q (q (q (w 0x1acc26d865f0eb2 0x1f2c086819b001e 0x200425a865500aa 0x1763fd85ad02f2) (w 0xb44432808f11d5 0xbf4067804b1036 0x1954154805d0f52 0x12e1548655022e)) (q (w 0x2cb202ec2a9022d 0x1abc3458ccb027a 0x1fcc4e58596811f 0x23c28a87cb161a) (w 0x1c5c3f787ff1156 0x1abc2d6865f0eb6 0x1fd407f87fb097e 0x2c3419b87f2811f))) (q (q (w 0x23c0e9812d05a6 0x1c5c3f787ff0552 0x1abc2d6865f0eb6 0x1fd407f87fb097e) (w 0x1fcc17d881c811f 0x21fc3e581d3161a 0x45e35782a901aa 0x23a096c5110ff9)) (q (w 0x1d6c38b81171006 0x12fc02e85ad0cbe 0x12c40686af0ff6 0x1ffc32787f501fe) (w 0x9202ec7ef0552 0x960678c851006 0x1fbc3ff805d0f52 0x1fcc4e580ee80bb)))) (q (q (q (w 0x1d6c4ad87170242 0x943d48a410ea2 0x168c32d85ad1002 0x12c40686af00ba) (w 0x1fbc3ff80ff0ff6 0x251c43f40258fea 0xbec43682d1019e 0x11bc239863f0552)) (q (w 0x1fbc3ff80250097 0x940608804804b 0x176322804a804b 0x2022012c0251015) (w 0x9bc1c8408f9942 0x13045d940ff84ea 0x1f9c0d98562822f 0xacc65441218d7a))) (q (q (w 0x8442d2804c826b 0x4f61a0880a809b 0x943f787ff01de 0x3be060865c804b) (w 0x2ad20bcc0c10d11 0x12dc3d441a98782 0x1fc426084cf1002 0x33c3f741af804a)) (q (w 0x12fc3d481b38bae 0x202a0dac4b51002 0x6d625d81b50a12 0x3284360800b1019) (w 0x6ee01287f10e2a 0x6cc400880b100a 0x15f440441b39012 0x5bc058873d03ae)))))) (q (q (q (q (q (w 0x194c27a8d1d00fe 0x6cc1f484db0a66 0x19ac23883d1004a 0x1fd435f86a282df) (w 0x1fc43aa888706aa 0xab43f741d3804a 0x8362b58cc903b3 0x84e38283dd15bd)) (q (w 0x1fcc66481d3025e 0x83439e86f90162 0x11c429584f5036a 0x130440080e90cd6) (w 0x1fc40d987a9133e 0x1c5440440b1804a 0x2904355880b03a7 0x6bc3a8420d8b5a))) (q (q (w 0x5bc05885b7041a 0xf440d987a9133e 0xf74555820c8163 0x16dc329880101d2) (w 0x3e20b7c0250fe2 0x1cf207cc4710ad6 0x3e432780ab03b2 0x19ac058848702de)) (q (w 0xf440d987a9036a 0x6ec40440b188e2 0x210c3f740f99016 0x5be52085ad1012) (w 0xfbc0e5804501c1 0x4e41ed8313010e 0x9cc28e84f50956 0x1a4c34a80df06d6)))) (q (q (q (w 0x256c38e82db18f2 0x1d443ac89230e12 0x3e440087f702de 0x21e01287f106ca) (w 0x21c0d7c6ab03a5 0x6ee15685c6810f 0x1b8c3f980871015 0x21c3f941cb8c8e)) (q (w 0x193c2bc868b1396 0x6d40e5880b0182 0xf441df81b30f52 0x21e058880d08e2) (w 0x127c29486ad125d 0x4e410688330ea2 0x11c41f4870f0622 0xd9407c88010b6a))) (q (q (w 0x6cc3d480250fe2 0x72e38c8808836b 0x1d6c31d81b5064a 0x6cc3d481af02de) (w 0x1fcc4e581ca835f 0x18ec058880d035e 0x254449d4087810e 0x11c426085290a96)) (q (w 0x32d4043880a8163 0x202c06081ca810f 0x6bc4e5880a835f 0x15ac15b864e835f) (w 0x23e047880a836b 0x2c341568b950fe9 0x35c06187cb0e7a 0x5bc3ad871701aa))))) (q (q (q (q (w 0x12443f786ad1016 0x3e4400846f022e 0x6bc3f9808f101a 0x21e0d987a9010e) (w 0x124444a88a105a5 0x3e60438804811f 0x116022804701c1 0xc0c544833f1259)) (q (w 0x2f4a070c0d51602 0x304653416f8d66 0x20120d7c64513b2 0x6ce40486c10e2a) (w 0x6ce0d985090ffd 0x21c3fd81f30e3d 0x2a0c06a8805161e 0x1ffc043c5150fde))) (q (q (w 0x1fc40d9816f0f96 0x1cf20d9c80b004a 0x2b9c0d489db07a2 0x4e416488051012) (w 0x1c2418887ef0ffe 0x248c40582db01be 0x1fc41ab81b30e22 0x21c40541a9804a)) (q (w 0x1ffc18681a915b6 0x199c4e58686810f 0x144425787fc8353 0x1fbc33387190a02) (w 0x1fcc3ff88091396 0x114a043c805010e 0xd7416d41b38c06 0x74e26685908397)))) (q (q (q (w 0x76623784c10919 0x2bda043c0871015 0x62c29c420d8852 0xf2406b848e8317) (w 0x6ee32681bb043b 0x4ca112cb2313fd 0x2c406880b0682 0x1fc426684c31002)) (q (w 0x1fbc04387f5004a 0x21c09e87f4804b 0x24d468a41338fde 0x1fd409983030376) (w 0x963f78025010e 0x1a1c34686630259 0x1fd440486c315ee 0x140407c412d810e))) (q (q (w 0x1fd41a0812d0852 0x943fd880b010e 0x2c444b740258fde 0x1ffa043c3650622) (w 0xadc1b34025804a 0x11bc26d40f98cde 0x11cc43686ea825b 0x4ce06a8491110a)) (q (w 0x21d209ec6c110f1 0x250444a862907d6 0x1454323864d055e 0x21d20ddc0d51602) (w 0x204c0dd86eb03e6 0x199c060885a8377 0x1a3461e89e68453 0xeea116c51502f2)))))))) (q (q (q (q (q (q (q (w 0x28dc24885310026 0x8be28a8cbd161e 0x8b2119c9510955 0x14543618af301aa) (w 0x3860708132849f 0xfa412785151052 0x12440968492849f 0x1bac1568628825b)) (q (w 0x1b465a857f0292 0xcac06a83eb045e 0x3044a08515161e 0x6ee12781ba80db) (w 0x8be1a583451025 0x303c5e041bb8376 0x6dc26784970876 0x32e06485150196))) (q (q (w 0x93e407800b1041 0x1dc2137c6631895 0x21bc1a2881f0606 0x20ea0ddc1bb04e7) (w 0x235a13ac8d30016 0x20a213bc6c313d2 0x17b444a82a181aa 0x14544f3868d0c8a)) (q (w 0x55c18683a2858f 0x25040d5844102ea 0x18fc32284730a2e 0x107428a8491110a) (w 0x1b0c15086c3083e 0x1a320abc3c3058e 0x6ae20e85151686 0x12442af864517a9)))) (q (q (q (w 0x204c28a80d500aa 0xa8609e81aa80ab 0x20c400581331639 0x21c40d582a100aa) (w 0x145463e83c302ae 0x2c2ea405584e6 0x145406a8a7f10e2 0x4cc2cb88308267)) (q (w 0x1454070827301aa 0x79408040e184e6 0x199449f84908267 0x3ca0abc6450cc6) (w 0x386070881301c2 0x9cc07082250279 0x17ec06a8af281c3 0x5e4346866302ae))) (q (q (w 0x145402a80e112c6 0x35440c405584e6 0x154434819d045a 0x15611782730376) (w 0x1d44384895b010d 0x4bc66a85ad1482 0x21e23788b90c7a 0x21c15682af0c51)) (q (w 0x21a424887b107a2 0x21c453f846f0bae 0x1b0440188310016 0x21e3558879163e) (w 0x21f436286530af5 0x29043ad86dd1366 0x276c2af40e18d56 0x3844188655027a))))) (q (q (q (q (w 0xf1c24088691852 0x15ac5a485ab090e 0xb043d88783107a 0x33c06180d70432) (w 0xc940458087016a 0x204c33f86770d02 0x21e02a87d310ea 0x324c2b4847b0b05)) (q (w 0x11aa045c0c10d0a 0x7cc40940e199ba 0x22e50086810116 0x1a1404383491025) (w 0x22e50080c10116 0x328a079c1ad03d9 0x24ba09ec0c10a1e 0xa9c4da419d8982))) (q (q (w 0x19442db83e70c62 0x6b619b82068357 0x26720ddc4c11271 0xf4c331866504be) (w 0x676237819c83db 0x159a103c3430049 0x86654f824b04fe 0x348a112c5111375)) (q (w 0x113c351422d8bbe 0x10541088784845f 0x966060825884e7 0x39c34a8b690ed5) (w 0x20a2073c4b90a4a 0x141c57885c11456 0x20941e381d31216 0x12fc40c84bd095a)))) (q (q (q (w 0x207c25c882108de 0x24e41f8855c8543 0x2ecc329852d165e 0xd9418742c78a12) (w 0xb8e3cf888a85bf 0x264172c9e3042d 0xb9e2358b7d00f6 0x92174c63718e2)) (q (w 0x15bc1de42eb83de 0x2400883b885db 0x2a9401242fd8026 0x16d41f1856c8603) (w 0x962186c6d50b72 0x96632b871517ae 0x1972189c0ab0575 0x346a19fc5b70cc2))) (q (q (w 0x33ac3e643438b7e 0x20ac0d281a10f56 0x1ad40d54353903e 0x6ae3308829167a) (w 0x203a1aec51109d9 0x1c544124367800a 0x20ac284882906d3 0xdce32f86ab0d66)) (q (w 0x6ae41585ab0355 0x2e4c514835d15e1 0x206441286b5103e 0x6ac2d68829167a) (w 0x1a20d5c82b0d1e 0x12440b680f11202 0x14445bb87190632 0xf1c2f380710182)))))) (q (q (q (q (q (w 0x64412688a681e3 0x11e429e834f0102 0x28dc38c8319189e 0x1d840788af10a02) (w 0x16242b581ef03ea 0xf1c2038a2b176e 0x3c62f380c10b56 0x2044683885718dd)) (q (w 0x16d41a988bb0572 0x203c006835f1042 0x7943b0858f0f22 0x4bc19c89cf153a) (w 0xe3c07888190b5a 0x207c41686af0b56 0x3641285e70182 0x179c00686c107a5))) (q (q (w 0x20a441280c1103e 0x207a006c1ab1056 0x1c12006c00d06e6 0x3a410940f195be) (w 0x1424345416d8eaa 0x13342848c408357 0x84e2f5802483df 0x224c419807f0465)) (q (w 0x16245f98cb5078e 0x16fc4ed863d0ad2 0x7cc09f87c51172 0x1eec4fa87bd08de) (w 0x8ce35786950a3a 0x8cc1e986c10f89 0x157a119c0c10f76 0xd3e06081790e32)))) (q (q (q (w 0x8cc3d6808d0ed9 0x1ebc5f9835b1126 0x1eec19b81f313b6 0x2363d585e70d5e) (w 0x8ce27b86810efd 0x5e60bc826f16f1 0x163c1f187790201 0x921a9c46f08e6)) (q (w 0x2be401243739636 0x1b0438a87c086f7 0x1f021bec7c70f8a 0x12ec5d987b5078e) (w 0x12b43dd837d121a 0x1ed451487c086fb 0x2de42ef85090976 0x1eec3e287c706fa))) (q (q (w 0xe063608b4486fb 0x1eec2848a350f81 0xe1406087c0870b 0x2a1c3d543858f8e) (w 0x1eec3d58bf3004a 0x23042f7855e870f 0xe1c0a2850105e6 0xe3c33387ab0556)) (q (w 0x1f1c1c287bb0d1e 0x2c2a179c025064a 0x14842af834d0f72 0x1eac3d3851501aa) (w 0x9417987af0652 0xe143dd868f071e 0x97a179c3250f8e 0x157c1a6c5df0bda))))) (q (q (q (q (w 0x2fac06a814b11e6 0x1ebc3d3845b0cce 0x954193832d0f56 0x1a3c1c7832505e6) (w 0x52e3e383850f76 0x157c3e385e70f81 0xbce347838f070a 0x30c5f982490641)) (q (w 0x7cc3e042498556 0x14045bc824905a6 0x199c3dd8ccb11e6 0x9263e383370556) (w 0x92417981790f81 0x5e63e383370f76 0x1f141a7815b16f1 0xe3c32f85ab0f82))) (q (q (w 0xdf435787bb0d1e 0x1f12124c7c7070a 0x1eaa046c7c1011a 0x2343d3417982f2) (w 0x1eac3e383850696 0x22e42b48b78811b 0x1a3c1c787c5069e 0x1eac3e383850f76)) (q (w 0x1b4412442f3811a 0xd6c1c286af166a 0x2340bc87af0f56 0x2a1465381768643) (w 0xe4c3de819308de 0x1c5c28a80d513ea 0x1d443ad87a712b6 0x23417982490642)))) (q (q (q (w 0x5e43d7835b0f56 0x1abc1c287c70296 0x1684524408d8f76 0x7e4012414b83fa) (w 0xe64146823282f3 0x1d6c3ac87170e76 0x1341714193864a 0x7e61a48024809b)) (q (w 0x1aa2119c08d0f61 0xc6c1418a1d0316 0x1aac010418b863a 0x1a2a124c65f103e) (w 0x14fa171c0c11a32 0x12642ae81270362 0x134c3608509019e 0x2b3413641b188c6))) (q (q (w 0x33c0ec426d8c92 0x19845a183d285e7 0x2d5c314432190f6 0x18e03180d513da) (w 0x1eaa1bec21d0e91 0x287c35b43878542 0xf8402c85a5023a 0x9208ec5b508ae)) (q (w 0x1704027426184c2 0x24dc64683b6809f 0x921c5c46f1766 0x13141c542418482) (w 0x3184373852e8717 0x99e1338341126a 0xb421c8c9350dcd 0xb521cac1f30556))))))) (q (q (q (w 0x16bc4c9839d8dce 0x268c4c980148747 0xe461c88c5c874b 0x20a21d1c3a31051) (w 0x20a2063c3a3018e 0x23a063c0c7060e 0x332c03681f10b1e 0x3541558a871956)) (q (w 0x217403643a39602 0x1d4452088f70b5a 0xe8c42f88871246 0x240c0af813b115a) (w 0x35428581d911ce 0x1f1446d85af1602 0x71a09dc829018e 0x18c1a3825302fe))) (w 0x236c06a81eb16a2 0x31c829018e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8191345279406278180960),(1,12953510041),(2,100617394790465),(4,128657491853445),(5,69825498636343),(6,206720266338369),(7,2843689420110694271630564221203735257310617696),(8,128657491853459),(9,128657491853475),(10,131952268165252),(13,2080894),(16,17181606069),(18,1409068),(19,125358554259597),(23,851279845844680732),(24,729663412841750553),(25,596747854763728338805941477509),(26,25993897577256564964868112),(27,77380661434344975260450912),(28,9335133491116314493033),(29,132506789388390),(30,9408920471807186133056),(31,1139516821147656340),(32,631424986016823653483358371992),(34,180759195041038193900940091401),(36,12913288357382577635358),(37,1126017018992451765),(38,8449514115399297720422),(39,1031441426146336871),(40,74357830065706171146240102),(41,887310293474263173),(42,139099764924480),(43,75565981261697785642401888),(45,900803498022609028),(46,117112149827765),(49,594277716861457839856794443873),(50,125907236061286),(54,76473007658781141145845917),(55,999917329072070758),(56,1062975420436652134),(57,9335115463521987952736),(58,1823983139865886726),(59,8892159406476566265958),(62,9445818463007228428481),(63,13423403111),(65,11678236816),(66,75566055071195379098968215),(67,77682818922113507939156032),(68,15369666725),(69,9335083942722575769664),(70,83571407069208),(71,39383004309275765649627078342993133716),(72,1085478021853487244),(73,8560320693827207323829),(75,8560118007651565338782),(78,9408924960013986291808),(79,9445881521099398430822),(80,1908916),(82,9334782164709875376193),(87,1144045712696524903),(88,4462672395528196507913261535133792),(89,12282175574),(92,72844901930778955745706080),(93,9334921795542730408032),(96,16980599013),(98,1085478024068391014),(101,5192923325111336962781049106145376),(104,8449455562006669271173),(108,6641512495602214141981),(110,1139531116745236676),(112,5192893617573557357046250717380705),(114,1445703313302937625),(115,4722938487855238078489),(117,45641672349703185656897568),(119,9335160512713541959782),(120,1400667868462891030),(121,95668317429856),(123,68916741670850389425299604),(124,1058450378654703779),(126,959377233830912153),(127,11806492728953674367023),(128,1031441426146427043),(130,534855084482626399623435165798),(131,72846340952455439746900071),(132,963870386419859607),(133,14093889002891899527230),(138,100066363891861),(139,990910129817288800),(140,139103523315901),(141,9261296970277437530260),(142,7969961830873889448038),(143,8560118013150130102408),(144,77077913330996215406927968),(145,8560081975006121369749),(146,76473450380646053376155735),(147,1139531116745236628),(150,66498779292607692693209185),(151,15369789542),(152,8892299027961089384550),(153,125908377215139),(154,9224480048271284691107),(155,66498890031627179731992724),(157,1080950228674682935),(158,1139536611417235552),(159,129757741351014),(160,76472417133264108411093057),(161,8892235967670567338142),(162,75565907353110007013286051),(165,8449626709787826757734),(169,77380144785897674012991584),(171,9335183025764078002324),(173,1085496718383685813),(174,9335178522163913654445),(178,5132034006641240828010319928516705),(179,968378385771700371),(180,58035412935928474223419536),(181,9445818459157528182957),(182,31133086873886978046615577),(183,11806353092076055748637),(188,125906229436460),(189,1139542662825353429),(190,71939535862261624540905574),(197,347129557624292549755380209284229437907041),(198,9445872513898666959005),(201,4204034875726167622785266265963996191081898016),(202,1058473471150235812),(203,96718788228420168440864793),(204,11806488217657465602079),(206,8377167544907711767247486513012791),(207,1139539913710534820),(211,7140200500799735943003349728083985),(212,1153060608666984492),(213,9335178530960543547488),(214,1139515171880231093),(215,76473819347059323438211168),(216,5152358509833079487723889944109152),(217,21103746035594396545697023082532831238),(218,9224480048271284723875),(219,88521223381088),(220,88521223315552),(221,9076798001594171441248),(222,88520954880096),(223,106113677860960),(224,633885753526385422555801624713),(226,15772442726),(227,7084274890716094791777),(229,1396151622303997974),(230,7859114700806605160595),(231,5071181815188910778404036479852698),(233,1031444725486919776),(234,128654404575399),(236,990910129816895584),(238,125359560679527),(243,8707705475438841536675),(246,77380587570804187953889376),(247,5132014195973871723601123439837280),(252,139100905971756),(253,8707894651364685750405),(255,574473093789347045242760659076),(259,139101174472748),(261,11208515686),(262,139104127639596),(263,11745419366),(264,12282290278),(265,132507057823788),(266,100617059360870),(267,819750800901554279),(268,609136625364710829159387250790),(270,7969952822025367494789),(271,69218862436267560658968708),(272,140752052232288),(274,9335178533709322756289),(276,16980598842),(278,1139543212782469300),(279,77380661420849020725026960),(280,5679649146399557255867658360004630),(281,105563317854232),(285,1139543212245614785),(288,102816082649132),(289,16107708601),(290,76473228907113437369499811),(292,206722413953112),(295,963870387896049761),(299,9335110950025614958756),(300,77380587593333732640620646),(303,9335106463470297022591),(304,6936768498718703976492),(307,9335133482318543913141),(309,4523450273398534830203230338121760),(310,1031449123533430937),(311,1153060608600219836),(312,115464000905005951101657135),(313,74357387415906546045091942),(314,963886880704684129),(315,9335137985368952414396),(316,1153060607593251003),(321,131957435752551),(329,11879686302),(331,1351813),(334,76473413527684255423709249),(336,12080324633),(339,132504104607902),(351,2097364),(355,77078356025829638228484192),(356,959366236768223379),(366,1139548157631758516),(367,11585127268431583174698),(368,1053967672365301863),(369,1139536614571851964),(370,574459795531526292528644030567),(371,4706036548646205154048640669245537),(372,42540184515161371762399048443273994337),(373,15369281580),(374,124804368728166),(375,567045151469744803127403757722),(377,8117535783462223683680),(378,8449626716386238865554),(382,128657491853511),(384,1139536614504243244),(390,8892389116997207900262),(393,6863008549520194945173),(394,1031448573777617060),(396,1031445275377049801),(399,75564800543957035869487248),(400,77380661276715688693334080),(405,9335178527111715979421),(407,125907034923189),(412,1139543212245155942),(413,9445872513898264354989),(415,9408979014205771759718),(417,1112521614951227565),(422,9335137999113988604031),(423,76776124629475523460300897),(425,609135718190843377104813326438),(428,1085493416425791590),(430,9408979020804586643661),(432,1085498365368909926),(435,98966314688566),(436,1153060609002799284),(437,1031442519617773607),(438,1139543212245393589),(441,9335178527112722612268),(445,9445872508950931742764),(446,564565947767651437164518195346),(448,9335178533710396620896),(449,140200551866512),(450,10201333784),(451,12080840793),(453,990910129817010329),(456,8855396525467657216157),(458,1031427131354554516),(462,8855283933277748101266),(466,8855283933277748142212),(470,100617461874790),(471,125906229338259),(473,8154447287659701805158),(474,7785372775353125339282),(475,108312768168068),(480,12148056108),(485,1062975419631042693),(489,9445872513899808071776),(490,1026932878649892996),(491,626467785398260383083926945924),(495,1648378493627318318),(496,118210990497894),(497,14362935495),(498,135805726679142),(499,140203907735654),(502,1085493416425791651),(505,66497819976327676002730131),(511,1108009767845380251),(518,972894629782790297),(519,1108009768114151602),(520,8449599694789079015577),(521,9335183021914646159493),(523,33551602663466231138893870),(524,9335137999664482746544),(525,112710814679172),(528,139100503318701),(529,1139540462862303419),(530,120407396073604),(533,9076870068534930620518),(535,106390194929471083827011616),(539,828753601908244585),(542,1044961022464073892),(548,77380144776890474221011040),(549,7084401006900703100973),(550,1841997538375368710),(552,824258248618221716),(559,132505178579040),(561,132505178546272),(563,132505178087520),(565,941364485729419361),(572,9224371956933029175443),(578,12819243169),(587,1139527813981954144),(590,122610110759111),(593,767553956632040318283511103492),(596,132506520682669),(599,1139543212648341685),(601,871548477969045276132028710937),(608,119311441764448),(611,5192925798573748424815567262957664),(614,119311307448416),(615,119311307055200),(619,977398781111894113),(620,5192893612737263701714228334493792),(621,977398780306587745),(622,1693423835548295193),(626,9076793500193768792262),(629,5192925804921273150651017595068519),(630,1148557009375559900),(632,163421989087109479419942584324),(636,15237582609869884022809),(638,121510733455456),(639,139103053766752),(642,316938946591980946557893869593),(643,121510330736736),(644,139103053717600),(645,121510330343520),(646,139103053652064),(647,139103053258848),(649,128657693253660),(652,8154442781860312612961),(653,9298154428527721807969),(659,1031434827734499481),(660,122610245099616),(661,140202699612256),(662,140202699579488),(669,1144036915529629793),(672,1157564759124344929),(675,9224389965831564861542),(677,8191327264458147430550),(678,122610379333728),(679,42540468506039465743406384600403583072),(680,121510599204960),(681,121510598811744),(682,141302076940384),(684,119311038685280),(685,141301808111712),(686,9445732885817342951520),(687,1157564758318645345),(689,9445732885816805687392),(690,9445723876418527690848),(694,1071984267951915110),(695,15235047526),(697,1080995317913337959),(709,1144045712696664167),(710,594278321102979681292986925121),(711,117112149655684),(714,1612345297286537254),(715,103366375415956),(716,131406874861670),(717,100067035111527),(718,131404995551334),(719,132506789159014),(721,16577388646),(722,15638012006),(723,1071974922304405606),(724,837769594772398143),(727,16107675805),(728,15638241382),(729,16175145062),(730,16577650790),(731,17114783846),(732,132507192090726),(733,140203773485158),(738,132507191599206),(744,131953946157188),(747,990910129816936596),(764,9335133482318543937632),(767,986391685037916307),(772,7933059333877948137574),(774,1031441426146426982),(775,129757741342822),(777,95668317397088),(778,8892402610752518905958),(779,1139536613565079654),(780,1144046262788374702),(781,7969961824275611672678),(785,564567156693471053442960220256),(786,7969952806080905158802),(811,1139543212245418086),(812,65592084914379326806704292),(822,8154447272264659714180),(825,106115422937190),(826,17248616520),(828,9335106465118758625376),(843,959379432719794325),(850,1153061708313116862),(856,314466089639638481469643603976),(861,141302546022496),(863,141304358510688),(864,141304224686176),(867,141303418986592),(868,139103052759068),(869,1157564759123951713),(871,9408839397670125191322),(873,9445872508951535820981),(876,97021019962570644346355767),(877,1139543212782469332),(878,3547417),(879,3833692366127417965872570631118880),(881,120409074065540),(883,131953543389330),(884,3481959),(889,3449113),(890,38689463546769826249883668),(892,986391133604241540),(895,69218973125745250625945748),(897,3449143),(899,3547447),(900,3383611),(901,3416379),(906,1153060609002873052),(907,3547457),(908,9335178533710396620988),(911,8449599694788474732692),(912,16174686366),(915,1148536116775272544),(920,108314177724548),(925,3514721),(931,9224227824150619988131),(932,125355198398596),(935,8560194579841018003609),(937,3449209),(938,1396163717401862169),(939,9335083925129450070164),(942,963859390498111574),(944,98966919331972),(945,4685909891719199416349),(946,42540184510210216843025164645447368877),(948,6789217068525211033733),(951,729666712316706840),(953,116559105376388),(954,633902075796053851399440171111),(958,1523770),(960,8191322758109136601190),(961,864780198695960640),(964,950371684984594581),(965,495231632795855984555747049604),(966,1026922978145214527),(967,819744202422255670),(968,9224403478281526370406),(969,999917878961954963),(971,96718788228421267281387545),(972,8892159406475358306406),(974,132506520494182),(978,76773873933023405214556262),(985,138549337931908),(987,9445872513899808006240),(991,70126147137343280607690900),(1003,1085478024068251801),(1004,25234210844),(1006,1139539363417989148),(1009,125909316288644),(1020,9335160516012076843110),(1025,125906363785364),(1035,72846340952459289916973204),(1038,1139513522411446436),(1041,1139539363417981024),(1043,76473450452709699896279142),(1047,138550881722422),(1049,1139532766214004890),(1052,1053962173263822902),(1057,1139543212245295206),(1062,66498890031626628634001540),(1065,846777897163366533),(1067,8377244302933504334685852137906231),(1068,106115020120212),(1075,128657491919052),(1083,125907370434662),(1087,75566940483364826897465493),(1088,959382731456159892),(1089,8117540287063797440674),(1090,990909029164671124),(1091,11437373174605591011353),(1092,103366375415981),(1093,855785096552530022),(1097,100617461989524),(1098,1067470223769706644),(1101,9224480051571094864050),(1114,855784546460942438),(1116,1139543212245663925),(1117,9224389968582357172326),(1120,1139540462862295213),(1121,626472017155182905445623824486),(1126,1139513522411446420),(1128,8449599696438547783828),(1130,316943783143868164414967562260),(1132,77380587633865029775368294),(1136,1139536612356956313),(1146,89070240825449),(1151,1085491768299282534),(1152,1085478024404041873),(1159,70125077064031577861980309),(1160,8449581680389965390002),(1163,9445872513899807908021),(1164,864796144299327633),(1165,8560118013149794566307),(1166,1139543212648046694),(1167,16980598910),(1169,3383607),(1171,9224480046622621261971),(1172,1031425481885761684),(1173,584378427639960483573290868876),(1174,108312969625746),(1175,8377170021392622506956550096511031),(1176,117661167190105),(1177,9445818439365110784153),(1178,959370087072440467),(1182,38690312196094553116606512),(1183,1053962173867958469),(1185,9076798002144061595798),(1186,8449599696438547857613),(1187,9076761955752708694168),(1188,96718788228420167971086361),(1189,1139531116542943259),(1191,846776247359135892),(1192,100065961246871),(1193,125357748953229),(1194,9335160511064274591922),(1195,128108473843740),(1196,1153060607593242805),(1197,3383679),(1198,619036517499586975420503982227),(1199,2596388618048186536244432255549472),(1200,1148557009039663292),(1202,1153060609002528941),(1211,316951037510550711913650258000),(1212,1085493416627118216),(1213,64382716314358482300223624),(1214,15638012084),(1215,9445818464107210014913),(1216,139104127590618),(1217,7859114700806403817619),(1219,16980484301),(1222,1085493418573504685),(1223,968374536876777616),(1224,8449514106052710547592),(1226,9334921797192333541524),(1227,990910129817165977),(1229,9408839395470833500310),(1230,140754468954238),(1231,990912329042010260),(1233,103366442524835),(1235,1139510223138218132),(1239,855785096552407190),(1244,8560320698775009566884),(1246,31435650307129169148248093),(1247,9335137998565373460582),(1248,9335137994715606622310),(1249,1153061709319864540),(1250,1139511872942653613),(1253,139100906020908),(1254,1540287703718486089),(1255,1139543212245663917),(1260,1139548708729856096),(1261,1139543212245295267),(1266,77380587593334282597826662),(1268,9445872508951535886524),(1269,72846414752968926645887181),(1271,9445872513898264363104),(1273,1085493417231163558),(1274,14093889002891899494462),(1275,16845856894),(1277,132507057823962),(1278,56826413405896539013374007),(1282,1135012671697289277),(1289,8707908163813708046537),(1290,93699942347398217105653815),(1292,141304224448608),(1294,631423777755086811763161129138),(1297,9445818463005349118097),(1298,65893984296366659362726035),(1299,8449581680390569140357),(1301,1085496718383685828),(1307,1139531116543770772),(1308,1044961022799683717),(1311,9445872513898734166197),(1312,1693423835615404057),(1317,96718788372538104826142749),(1318,141304223744096),(1319,1107989974287311011),(1321,9445818463007429755073),(1323,138554371776556),(1328,96718788228421268220911641),(1331,8449455562006669402260),(1332,1031430430157873330),(1334,141304224292990),(1336,1053944579265757355),(1343,990910129817329812),(1345,139100905775148),(1347,102816485318804),(1349,109961968525449),(1352,9445872512250876231885),(1355,9076761955202818662552),(1357,8707709976289488314501),(1359,131403183644834),(1363,1031427131153162397),(1371,8560320698771720708229),(1376,1148557009375428796),(1378,6789122479188201341061),(1380,1130524467246309524),(1384,9445872513899808121045),(1390,70126147164364328548991108),(1394,96718788372538105765789721),(1395,16980484140),(1396,9445872497403912102021),(1398,1135006623913361540),(1399,1053962173263904832),(1400,128657491853492),(1401,9445872508950931800244),(1402,139104127631578),(1405,9224362949183414984863),(1409,954852741670437013),(1413,9445872513898734067869),(1414,96718788507646094385324057),(1415,1139539913710731452),(1418,15906676780),(1419,14093889002891697987643),(1423,141304223744064),(1425,141304224292960),(1428,231455788433496),(1431,141304359002208),(1434,96718788372538105765781533),(1436,139105066909876),(1437,99516675235989),(1438,16980484276),(1441,1139541012483932224),(1442,9445872513900143747292),(1449,14093889002892771680311),(1456,8892375604548790034605),(1466,96718751479049958346686489),(1468,9335106465120168116248),(1471,7859258841836089974932),(1473,8707908163812835106949),(1474,1031430430157873300),(1480,84628386433217747979804692),(1481,9445872506202085826686),(1482,1139536612759609522),(1483,1144036915530088609),(1487,38387453524891685003911241),(1488,1153060607526346940),(1489,71335183677961896250147016),(1492,42207978898540510334971110010352074915),(1493,100617461858437),(1498,1860034479021023257),(1500,8560320691627646886052),(1503,1031449121452834983),(1506,99517815881786),(1507,3800421132487614578713),(1509,900816142943199364),(1513,96718788372538105564422173),(1514,9335178533708785746077),(1516,8560262142083443769497),(1518,7969822189595405746312),(1522,125357748199527),(1524,619044377214654560521313239220),(1526,16845996219),(1527,109413689352324),(1528,1026937276964839561),(1529,7859128216003466666008),(1533,68916741670855885104251017),(1536,7084364974254185283648),(1538,8449581680390569533588),(1541,1067478470241067140),(1545,1031448573777617077),(1546,1112518865903722660),(1550,990909029164441747),(1552,9335137999113988522038),(1553,9261296970277639069883),(1555,1044936280432230533),(1557,77380144857964063338397841),(1562,954875284611965077),(1564,9076626847213796245663),(1565,8449599696438547390597),(1572,70125077064031577861980292),(1576,1139536614571597997),(1579,8634067138275356352716),(1580,1085496718383685796),(1583,9445872513900143796412),(1584,1080981020705308821),(1585,846777897163325573),(1589,9445872508951938695356),(1592,9445818464106941358256),(1593,8449599694786998206597),(1594,9076816018191502762162),(1595,9335106465120168362038),(1596,1396185707433091110),(1597,1153060609606656188),(1599,9113493306615820222627),(1601,45641672525357862896214036),(1606,990910679573217413),(1607,41543364920463858403387307941611061410),(1608,8707894648615906992292),(1609,9335106465120168443968),(1615,77380587593335931865243849),(1620,9224480048271284650147),(1621,959369537115160733),(1624,1085497817693896837),(1626,1053968221517553861),(1627,8892375604549394178212),(1628,1053962173935091798),(1629,41543364890752995782598201984075350168),(1633,93699720981945936117219383),(1635,8117526774615044055188),(1637,1139540462862295221),(1640,96718788372538105765666845),(1642,619044377030187124733630783666),(1643,846776247694680212),(1649,846776247694762132),(1650,128658163056844),(1652,1053962173263577112),(1654,11806776465076047544352),(1657,72846562344937560743223433),(1660,8560226109437932511365),(1662,9224480051020600803506),(1663,77380587633869978249011420),(1667,837768498280669245),(1670,1135007166018084923),(1675,138550613155986),(1676,16980484314),(1683,72846230213461798211363014),(1689,8892362069009889624200),(1695,9298240007368016109740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a4031806d11ed 0x236c28a813b0b5e 0x25741f9406390f2 0x18c3338cab0dce) (w 0x236c41480d50a2a 0xbec42289030b5e 0x236a031c2431052 0x20a42d780630722)) (q (w 0x20a440188f680c7 0x40426e88ac80db 0x318416587a511ee 0x2984389875300da) (w 0x217c34786af06b6 0x21e403187e91052 0x200c09a8c6080db 0x45c4a340c78096))) (q (q (w 0x17ec44a843918c2 0x12c32785cd018e 0x293433086551386 0x1b41548509120a) (w 0x18c1a8810d1052 0x239c18c819c8097 0x23dc53085050e22 0x1fa40cd83290d5e)) (q (w 0x266a036c35700c6 0x6242c641018982 0x239c282816d053a 0x22b44a884bf0202) (w 0x14ac0e9883308e2 0x21141ab810d1302 0x23dc28489c310be 0x1b60368905149a)))) (q (q (q (w 0xd44284804b108a 0x1fa40cd885f0652 0x240a025c87900c6 0x33c440848d0a12) (w 0x240a080c829099e 0x4043e2804b0692 0x2b1400a404b9052 0x236a00ac2ad0582)) (q (w 0x1424036404b8096 0x21140cd88db1206 0x12c18382fb0f8a 0x18c3f4885f0652) (w 0xe92025c8791052 0x406183806d90a6 0x198459789ef11b5 0x24d4630839c8277))) (q (q (w 0x4ec481415f9346 0x67450a891082db 0x141447388f70982 0xbec34a88450a3a) (w 0x1c440af892312b6 0x1f140cd8a6111b6 0x2414357835b0202 0x217c194804b02da)) (q (w 0x21e441480630fd2 0x285431287c48097 0xb2432f84ad097a 0x37c09c851d06d6) (w 0xb6418886950d26 0x1c244ad875305b6 0x239c38887131246 0x1fa4194800b17a6))))) (q (q (q (q (w 0xd6c359882900c6 0x196c3b188e682db 0x3184104856b1752 0x5b442282fb1126) (w 0x217c03187e9120a 0x21e441481f30096 0x31c330890282db 0x20ca063c8290caa)) (q (w 0xe418885330272 0x141432f890311ce 0x7cc0d08329097a 0x1c4438483571052) (w 0x1acc5e987130ea6 0x18c3f480c7108a 0x4a421b865e8073 0xb4437f84bb002a))) (q (q (w 0xebc29380cf115a 0xe43e2830700da 0xb6c16c80df0402 0x1c4438989230ea6) (w 0x31c422835717a6 0x217c03187e902da 0x20a40f9804b0d66 0x5647b88db10f2)) (q (w 0x1bfa01cc2890ae5 0x99c481404b83e6 0x236c00a88290606 0x236c19b815e802b) (w 0x2582036c0151052 0xf643c8331007a 0x31e036824310f1 0x1a1c0bd85e111ed)))) (q (q (q (w 0x20a419b866712b2 0x2c44734129802a 0x1c444c084f903a6 0x1424086839311ee) (w 0xd7c094855f0356 0x66c35782fb108a 0xe3c03680630fd2 0x20a419b868f11b6)) (q (w 0x2c600a8667018e 0x6ac058832d15cd 0x236c19b81290abe 0x1fa4063838f1052) (w 0x1a3c00a866700c6 0x241401e80148163 0x26040ee8954807b 0xa0c0c58a1d08de))) (q (q (w 0x22b2063c6670636 0xb4c18a80b511aa 0x18c3f4819b03e6 0x12f435982ab11b6) (w 0x3a431e83370276 0x2114482865311ce 0x5401e882905f6 0x31c47b806d0162)) (q (w 0xcdc09d82ab11b6 0x2c400a89051052 0xb4c0f988f6818f 0x5ec07c8c610277) (w 0xcdc15580c71996 0x31e00a88db1052 0x5441482ab0275 0x11c423f82e281f3)))))) (q (q (q (q (q (w 0x3e463088f7036a 0xcdc09480c70d32 0x2c4482882911b6 0x92058c0150cce) (w 0x2c448140c783ce 0x20a419b81008163 0x1f1407cc0151206 0x140468c40b18162)) (q (w 0x236c33389590d0e 0x40600a8829066e 0x7cc032848105a5 0x2c42af88f7067e) (w 0xcdc15588db071e 0x1960808829002a 0x22540f981f103dd 0x4a628482d3091a))) (q (q (w 0x12e40878bb50de1 0x11cc373413b81d2 0x4ec05a82d30252 0x293402b835f11ce) (w 0x40403285090356 0xbec1558337108a 0x66c036882911b6 0x1f1405880630fd2)) (q (w 0x15e00a866701f2 0x15c43c85f911b5 0x16d43fc4063802a 0x2a405688e7039e) (w 0xfc01e86e70016 0xaac18189c5103a 0x19cc42283310cce 0x54058805710f2)))) (q (q (q (w 0x56481882900c6 0x9201ec29f0049 0x784012403f83ee 0x18e199802480af) (w 0x92032c5f30049 0x9541a8406d8bde 0x2c61348024815b 0x94207cc2630049)) (q (w 0x17d4012410184aa 0x18603080248253 0x92033c0670049 0x24ac012413b84ca) (w 0x5b612a824a82bf 0x1a20bdc2550499 0x9542fd406984aa 0x73e2f180248317))) (q (q (w 0x920eec2550bf9 0xa5401241e1848e 0x7ae12d802483cf 0x920fbc25d0049) (w 0x17c012423f847e 0x7fe12a81fe80bf 0x92121c9910049 0x269c012424792f2)) (q (w 0x93612a8a708497 0x92128c255153d 0x2ba40124253944a 0x9765b0802484b7) (w 0x920eac25503a9 0x9542ff4263938a 0x99e3a3802484cb 0x92134ca9b0049))))) (q (q (q (q (w 0x1e74012428394ce 0xa565dc80248513 0x9214ec2551a0d 0x95c012429f8842) (w 0xb063ab802484af 0x92165c8170049 0x314401242e39182 0xcfe4c680248667)) (q (w 0x921a3c4a90049 0x25c0124195832a 0xcee19d8024812f 0x921a4c8890049) (w 0x253c012435199c6 0xe7612a8a048723 0xbba0b5c16b0049 0x273c01242ef84aa))) (q (q (w 0xe9612a8d3e8747 0x921acc3590049 0xa4c012421f843e 0x5160a280248527) (w 0x921d4c3ed0049 0x7ec01243ab92ca 0x916122802483f7 0x5920aec15d0049)) (q (w 0x2a1c012416584aa 0xeee55380248773 0x921dec7650049 0x95402a413d827a) (w 0x21e12a808680ab 0x9210cc2550431 0xfc2c740258686 0x4de09b848c807f)))) (q (q (q (w 0x2412ac0310edd 0xfc16943438022 0x2214248803f8722 0x5e40328586877f) (w 0x5e627f8aee80cb 0xf0e2f8850d1385 0xd0a1e2c5bf18b1 0xcc60543438026)) (q (w 0xce03c8a231202 0xf4a11ac2e50469 0xd0a172c66100da 0xd763478b9306ba) (w 0x1592076c0ed0395 0x107422f8153172e 0x16120a9cc8d07aa 0x54c24541cb8cb2))) (q (q (w 0x38c05b810e82a7 0xabc0618282816f 0x7ec325828281c7 0xc0c131428381ae) (w 0x97c01e83bc84c7 0x2674323837b04c6 0x7e434386630cca 0xbb4215426380da)) (q (w 0xef6237860886f7 0x30c06b803117e5 0x1b240ec43d9819e 0xf6c3598ae487b7) (w 0x1f441ab88870fc2 0x1d4449187df066e 0xc943ec875b0e2e 0xfb659783d287d7))))))) (q (q (q (q (q (q (w 0x30436483810fd1 0x200c3e643ef8fd6 0xbec4ab811e87e7 0x69425e81130086) (w 0x2d406783d90f4e 0x1b741f787df07e6 0x1f4c3e687d90eb6 0x1fac4ed87e887df)) (q (w 0x1f4c3e687df07b2 0x192c45c87e887e7 0x1fac1f582d307f7 0x1f3c3e987cd03e6) (w 0x2b21f5c3f307de 0xb541ca82d107f6 0xfac3d381f3060e 0xb2a1cac7cd07e6))) (q (q (w 0xe543f485bf005e 0xa4c03080b0805f 0x53c0a6808304a6 0xae418d831d0482) (w 0xfcc01787cc80c3 0x1304163807e805f 0x2a5c1ec414d8e4e 0x12f40d28192829f)) (q (w 0xbc3f242538d66 0xa4e1568ca8805f 0x1f32163cb2307a5 0x1fac01786c30da6) (w 0x8e416f402f8fd2 0xbe01787e48597 0x1f1c18dc75511d1 0x98e1d58262863b)))) (q (q (q (w 0xd4a1cac50b005d 0x4bc2d187911472 0xd4e43b85b10422 0xbd405e847316fd) (w 0x3041b942f5878e 0x326064802e86e7 0x30120dbc1b7005d 0x10aa1d5c46f0986)) (q (w 0xba1f5c6010b46 0x1ad400a40d581aa 0xfce2ef801487df 0x7e325801f156d) (w 0x1b042ef83ed057d 0xf0c0bc43fb8cc2 0xfec33086c10702 0x13fc2868aee82f3))) (q (q (w 0x15441983428703 0x17b40c181c302c2 0xfb426782e50ac6 0x1b0415f89ef0a12) (w 0x112a02ac3fb0cc2 0x5342668471001e 0x198448c82bf13de 0x27bc18b8832801f)) (q (w 0x3cc00782bf029b 0x17b40368343006e 0x1984360809f07f6 0xafa0b0c05500f6) (w 0xfec360816106ba 0x6f4411856282c3 0xfec3608161099e 0x534007416180aa))))) (q (q (q (q (w 0x3cc43782e50642 0x5841c08563037a 0x27c1fd805500f6 0x21d2007c6610d82) (w 0x188c0a8405582f2 0xc2c11a414d866e 0x187436782bf029a 0x2a444e18ac10686)) (q (w 0x184c04d8095168a 0x27c1fd855301e6 0x15430886550c7e 0x3c36086a30d4a) (w 0x219a04ac0790cc2 0x158c01b850d0a12 0x1b041fd8095006f 0x1b041fd8036812b))) (q (q (w 0x2a4427a8342806f 0xdc2a9861302fe 0x184402a80950106 0x3c35186a50c7e) (w 0x3e1fd86610d82 0xde4f78b0b0299 0xc2c0b18c2703dd 0x20c14280370896)) (q (w 0x189c35283830312 0x20cc238861f0c56 0x13644f783ed05ca 0x15445a284670ab2) (w 0xfec1a186c10cc2 0xd0c020800f08be 0x1fc2a8845f07f6 0x1b0404f800f08c6)))) (q (q (q (w 0x15445a288750cc2 0xde3608661001e 0x270a020c655045d 0xda02ac6a50c3e) (w 0x3c23380410442 0x13b2007c6610d82 0x1b6a01bc00f0a9a 0x17b45a18343099e)) (q (w 0xfec007852b006e 0x14ac2a788d6801f 0xfec33086c119ca 0x3e2f685e7001e) (w 0xde00784ff09d9 0x3c1f683fb10cd 0x13b201bc0370cc2 0x3e00780370a1a))) (q (q (w 0xfb41fd882309d9 0x13fc57a40378cc2 0x152020c03707f6 0x3c3608121013a) (w 0x14ac57a400f8082 0x3e1fd8037001e 0xda201bc6470d09 0x1063608af10a1a)) (q (w 0x2ec16781bf01b5 0x2400882a30606 0x1cc323850f0a12 0x1041a086870d1a) (w 0x2792020caf50d82 0x15636084630b3e 0x198c1638917103d 0x10636080410bbe)))))) (q (q (q (q (q (w 0x107c2ef81ed11ad 0x70a04ac6c100e7 0x15740c2872109d6 0x6c33c86c10892) (w 0x27622f85ed001e 0x93416881df0d2d 0x27e11582270446 0x54c26781c3098d)) (q (w 0x2ee020800f0d82 0x2ec4cb84c10139 0x18d4057807b0102 0x1a34131834b013e) (w 0x117c3ba8679006e 0xf4c33386450c86 0x97c2f686c1057e 0x104007801b012a))) (q (q (w 0x27641e94095904a 0x17b42e18774813b 0x6c02086c104be 0x1cc04a8463001e) (w 0x19e2039c0410d82 0x3c00d8715095e 0x207c03986c10082 0x1b0403987150a12)) (q (w 0x19e402a8ba280e7 0x4bc01d850d0a12 0x6c36087150bce 0x1560398041001e) (w 0x235a04ac6c1057d 0x16cc31c409f80aa 0x4540ec81088177 0x1cc05d40f38302)))) (q (q (q (w 0xd3404f81ed08be 0x1b04007801b0082 0x1abc2d4893c8177 0xa3400d860110ea) (w 0x4242d9862e8213 0x127447f868d064a 0x15403985650ac6 0x14240f6845f013a)) (q (w 0x27c1e986670c86 0x6c020834d0d82 0x22d2084c0bb001e 0x1cc24287210302) (w 0x27c28486c1006e 0x3c00d8041069a 0x112a08ac0bb0212 0x184c56481e7019e))) (q (q (w 0x27402a84cf0196 0xf4c33385090d1a 0x1041a686c1013e 0x42405d800f0036) (w 0x2b240c28168813b 0x8c03440cb8aba 0x8e243844303ee 0x9340f1820b03bd)) (q (w 0xf3c1db803d0896 0x5fc01184911306 0x1a3420f80370386 0xd2c41240238136) (w 0x27407980cb0046 0x2ec084809b022a 0x117c32186450cce 0x14240f683d30d1a))))) (q (q (q (q (w 0x1cc02a834d013e 0x3c00d86c10082 0xbcc0d881528047 0xe1404a8471099e) (w 0x8c27f8715001e 0x252c58b40418d82 0x1c44384895b0622 0x216c357835b161a)) (q (w 0x1c54192801b10ea 0x6340178959001e 0x8c27f86650d12 0x1b0401080410d82) (w 0x8c27f8715104a 0x28fc412400f8d82 0x13fc38a8665001e 0x15b2011c6c10046))) (q (q (w 0x4041454041841e 0x1a62e2863080ab 0xe4c38987530019 0x2512039c4bd034a) (w 0x8c45640958a0e 0x824487409b897a 0x26e04d88ae813b 0x22ba04fc503005d)) (q (w 0xac463a40bb8046 0x130c30d837c8197 0x240a080c13108de 0x26e2084cd1913f6) (w 0xba08ac56b03d2 0x193401f412182ee 0x386070862e807f 0x472098c02311f1)))) (q (q (q (w 0x14b400d411d89a2 0x3fe07f83de829b 0xbf44f586490129 0x118c2de8d271456) (w 0x54e0e984cd078e 0x58615f8a1911b9 0x276c32587690ee5 0x22445c83af060e)) (q (w 0x207c2af808d11ae 0xafc34788dd02c2 0x1a0423c4163871e 0xb3459d80db04be) (w 0xbec40183cb196e 0x192c2d6883b0cea 0x210c4ed815b05b2 0x3042f380891172))) (q (q (w 0x234c46b85ab06d6 0x1a4c4fa865f0a3a 0x248c4ad8753162e 0x2dd425e87110e26) (w 0x157c40f8163021a 0x2374357868f02c2 0x2261c782bf06b6 0xcac2af83c504bd)) (q (w 0x1a3c060813d0602 0xafc46e83c111ae 0xbc1c7881f064a 0x22604483270652) (w 0x90a06dc0230029 0x10642cd82ef07fa 0x162c33684e907ae 0x162464785190056)))))))) (q (q (q (q (q (q (q (w 0x56c60a8b3b087a 0x210c4ed85bf0e32 0x5450c85e71172 0xaac16982bf0cce) (w 0x7cc40e82fb066e 0x19b4433413d903e 0x162421e817b0056 0x16fc14c82d318b2)) (q (w 0x4f40f989db0bce 0x237419b88d7069e 0x157c04488550556 0x207c1c7868f057e) (w 0x1e41c680608057 0x10fc0358241014a 0x1a2c05880f904d2 0xf041dc806d1606))) (q (q (w 0x157c015803d053e 0x43440f82bf066e 0x2154333868f071e 0x207a015c8dd0112) (w 0xac04688d711c2 0xae044885511ba 0x276c2f381650149 0x2f5415583bb01a2)) (q (w 0xe3c34780210abe 0x2154333802b067a 0x207c46b88dd0112 0x52015c8dd01b6) (w 0xcd401740618b66 0xafc35a88dc80d7 0xae00a802b0036 0xb6203cc3ef0035)))) (q (q (q (w 0x107c4f5408986ae 0x4f6288815c81a3 0x4a609481cf0685 0x1acc47c800f11ed) (w 0x4a40fd400f871e 0xf8a094c02b021a 0x2ce0598877092a 0x22520aec26d05e9)) (q (w 0xac43741618d2e 0x26e25f809a82c7 0x2eaa0b2c5df137d 0x84c012416981ae) (w 0x5de2c7884c804b 0x104a0b5c03d02d5 0x16fc0ad4179805a 0x47e17d811e82b7))) (q (q (w 0x5120a5c12f0295 0xbfc0264145856e 0x6063388926809b 0x1420c1c6af1619) (w 0x16fc083405185f6 0x2ce0598272820f 0x8a019c2a50065 0x64c011418584a6)) (q (w 0x64e2618942831b 0x6a0d8c6550035 0x19a400d41bd8ca6 0x70e335801a837f) (w 0x6a0e7c5b70035 0x1af400d41df8d6a 0x7b61bf801a83cf 0x6a0f7c69d0035))))) (q (q (q (q (w 0x182c00d41f787ce 0x88e308801a8443 0x6a113c3750035 0x14cc00d422b86de) (w 0x8d61bb801a845f 0x6a120c3790035 0x16ec00d42438a6e 0x94e35f801a849b)) (q (w 0x6a134c6a10035 0x1a7c00d426d8d46 0x6e354801a84e7 0x2ba145c68f0c31) (w 0x1a3c29d40af8d1e 0xa7e34786ca8533 0x157a152c68f0a81 0x51c01742c78d1e))) (q (q (w 0x5260a4802e828f 0xba033c067005d 0xd1401740bf817e 0xb961a5802e85b3) (w 0xba177c33d005d 0x34c01742f38a2a 0x17e02f802e81a7 0xba0dcc1b9005d)) (q (w 0x5c401742f59506 0x5d60ba802e82e3 0x542017c173005d 0x5640aa415182b2) (w 0x5ce0ac851a82ab 0x112a056c1590159 0x16cc215415982b2 0x9cc01c826c8603)))) (q (q (q (w 0x7b44fb826c8073 0xc860c78298862f 0x1474139432b894e 0x63c0938298866b) (w 0x11bc1de806f020a 0x49e04f899e820b 0x175a14cc4fd133d 0x64c2a540c98192)) (q (w 0x11bc26081bd029a 0xd160fb8360867b 0x35419283270721 0xac3578a6116ea) (w 0x160c59e882a8697 0xcca1a7c1e50ad6 0x654578882b0a02 0x1a420cac2eb052a))) (q (q (w 0x10bc14782910366 0x26f425d81990342 0xbbc28e80150046 0x1be41328833064a) (w 0x16b426f86af084a 0xf4459e85888333 0xbdc13f817a8367 0x203c1aa80a70646)) (q (w 0x2c03984250df2 0x15ac41083251706 0x1eac51b863d0c96 0xf1c50983190e32) (w 0xac23885010822 0x20a459e897d0046 0x1ce21486670d5e 0xd3c0cc81f50365)))))) (q (q (q (q (q (w 0x256c38b873b0142 0x343a8875b0eb2 0x20a4011802b0976 0x1cc40c88150eee) (w 0x2862d180ca80e7 0x1b8c05088bb049d 0x195c413802d08e2 0xfa441480230672)) (q (w 0x1cc097841d0cce 0x286177868a80e7 0x1ce40c80731049 0x294a053c59f1855) (w 0x1b0c15f40cb8b66 0x23642dc80e082f7 0x30412c85e70076 0x1b0c08c803b8046))) (q (q (w 0x2ce411686868233 0x66657985110a02 0x1a34331851119c9 0x4640cc803b122e) (w 0x2e8468c86c302f6 0x466361817b0232 0x32e400588ff1071 0x191424582fd0986)) (q (w 0x1a2449f85ed0c86 0x2e840118c6b0d1a 0x27a43318ce48367 0x4640d985111742) (w 0xc8403741f58d86 0x151c0cc406f877a 0x1bc65c800b18ee 0x24009858f05da)))) (q (q (q (w 0x7d434385df0022 0x1b0c5d081b30a22 0x4620d9c1190046 0x1e020d9c1b304ee) (w 0x2fc420541f5931e 0x9d4011422d8806 0x4a12cc119018a 0x5ec2808511123a)) (q (w 0xbb41f5897684ef 0x49400584b10f1e 0x2417e80110d5a 0x9dc0b681651972) (w 0x6cc27b82070662 0x140403785110b3e 0x1154011811902f6 0x1a614d8068824b))) (q (q (w 0x1a0c03481250195 0x6cc08c859f0d86 0x32e36180ca80d3 0x11d429a81f51975) (w 0x49604184d70b6a 0x24041d380270121 0x16d45f440278066 0x7fa019c4d7024a)) (q (w 0x1d3c184805919f2 0x1b0c11680270066 0x81c198859f0046 0x16e4034823b0682) (w 0x6cc33d85ed0b8a 0x46406280cb0c42 0x9c1f08274804f 0x9e08c8023018a))))) (q (q (q (q (w 0x2ac06c80070575 0x11c43eb8cc70c9e 0xbf41f2859d0b32 0x8a019c0c50b72) (w 0x3140d98341049e 0x130c08240918232 0x46406280230122 0x2442688bd88123)) (q (w 0xcc408c859f0066 0x17b4034834105b2 0x9c0d980cb0cf6 0x315c26880d8804f) (w 0x1a1433281570022 0x2ae33286848067 0x117430f803310ce 0xd0403485b9004e))) (q (q (w 0x1b0c08c81b305b2 0x2160c780848067 0x16e401980ab0011 0x9c30f811908ba) (w 0x1e02013c0690d86 0x24cc04840338a6a 0xfe406e40918d86 0x24412c40ab87e2)) (q (w 0x1a408c8afb0066 0x11d412c40338cca 0xce01984710123 0x61c04288330121) (w 0x19940348033031e 0x18541b880548067 0x169c13a4055842a 0x102034c023041e)))) (q (q (q (w 0x20c02a80690156 0xcc15380a70c6e 0x4642cf86c30852 0x9c0d982070662) (w 0x2c2da875c8067 0x2fa400480110026 0x8c33d85df1842 0x71410c81648027)) (q (w 0xbf4008837a8083 0x168c30a80410012 0x4c4bf40418b3e 0x9c64f80330082) (w 0x6cc19882070682 0x4e36181190b3e 0xb40148a37103d 0x2645f481ff046e))) (q (q (w 0x18c463886370bbe 0x29c01d82270456 0x90415382350106 0x9a41cd8341040e) (w 0x73c361891f03ee 0x118431a40278026 0x16cc01340338bda 0x441768300804f)) (q (w 0xcc48e800905fa 0x90415382350106 0x7dc0e7891f04d2 0x1a22008c6c30026) (w 0x247c139801109c6 0x1b0c00981f7039e 0x4bc2a34011804e 0x9e1a18aee8027))))))) (q (q (q (q (q (q (w 0x18dc11b846700b5 0x90411a80828067 0x156676826c8083 0x1a60a681bd0375) (w 0x8c08484fd11b9 0x66c1ca40838262 0x18c42aa8632810b 0x122461a40918106)) (q (w 0x2ae0a38170814f 0x246a062c06b05a5 0x72402240cb83c6 0x2d41ec8113021e) (w 0x3664a98120808b 0xb2a06ec26707b1 0xbcc0bb41138e12 0x4661ad81830696))) (q (q (w 0x1ba092c06d058d 0x1ac4471406f8766 0x23dc3cc81010086 0x8442d18c3901b6) (w 0x37c01580fd011a 0xaa44458355075a 0x318c052404385f6 0x4064d1893507b2)) (q (w 0x412098c2ad19ad 0x2c47184c3023a 0x36c01580431082 0xd7c35786de8087) (w 0xd7c35786d8820b 0xbcc06a8a7e823b 0x31c0928ba082af 0xd4412b83d904be)))) (q (q (q (w 0xa3419683c1027a 0xe5c114885b178a 0x41408e811916ea 0xe3c04684bd034a) (w 0x21041af802b0d5e 0x25ec19280ea818f 0x68418380590202 0x11bc10e8157018e)) (q (w 0xd7c00588e30986 0x36c01586af1082 0x50a021c8f90086 0x64c47a810303c6) (w 0x1474261865b0f26 0x1a5432f88e311ee 0x1c4c4ad875313ea 0x5a43578b750e22))) (q (q (w 0xac07e808d097a 0x40419283370f1a 0xac06d804305f6 0x6b442d404391f2) (w 0xee2063c35b06aa 0x31c42040dd81ba 0x3da063c35f11f2 0x144466540eb895a)) (q (w 0xc34132825f15ea 0x4c40f8821b014a 0x197c2d58be511ee 0x3ac46686af071e) (w 0xac19b82ab05a6 0x3ae66880da814b 0x8c4fa88bb11c5 0x197c5f288f705da))))) (q (q (q (q (w 0x33c061808d0136 0x256c3a980a501ae 0x1abc07587110e26 0x29615586670056) (w 0x14040a283d90771 0x31c052806d1996 0x199c19b802b0086 0x83412f40a591f2)) (q (w 0x199c09e81a91742 0x296052801481ef 0x210407c81130e21 0xbec01e8b350652) (w 0x1b442d83c10202 0x1abc0fc80150046 0x10b412f40f98056 0x172420b883302ca))) (q (q (w 0x9c428e81390472 0x1a54188888f061e 0x1df45f288f70d26 0xcb4015838f0cbe) (w 0x20d207ec6af0216 0x2294206846f125e 0x12ec2588233109e 0xe3c07e84ad0136)) (q (w 0x1c444ad87090056 0x3e407587130ea6 0x23e405280db0d5e 0x57a052c0c70086) (w 0x96a07cc68b0cc6 0x225403683d5058e 0x5fc0e3807b01f2 0xfc4a9812102ea)))) (q (q (q (w 0xe5c193828d077e 0xbcc357838f16ea 0x43401580d505ca 0x23c345403f834a) (w 0x210442b86430c96 0x238c2da859708de 0x27d432f85ab17ca 0x1c44389895b0ea6)) (q (w 0xb5207ec02b0d5e 0xf54090802d0256 0x1244246889512a6 0xd34163402d81aa) (w 0xb432284710d12 0xb9401582f3071e 0x124409580d8805b 0x191c3228ac9059e))) (q (q (w 0xfc119802d0d16 0xbcc1c7885b01fa 0xfe01580d505ca 0x6bc06cc55b0241) (w 0xbcc0d5868d1592 0x191c322808e81fb 0x12344a980d88203 0x11cc1da40d98922)) (q (w 0x364082c64d0207 0xbcc07e810113de 0xac01f80d505ca 0x332c081808e807f) (w 0xb94179803f0556 0x48201fc02b01aa 0x1a2c4a9802d036e 0x26c56484930466)))))) (q (q (q (q (q (w 0xb9406a803f095a 0x10c06380a505e6 0xb647c802b071e 0xfe410800b06cd) (w 0x272c171812501ed 0xbcc17786888087 0xbc0548120811f 0x8fc0bc81c70836)) (q (w 0x4ec058807b0102 0x6941cb828d01f2 0xe3c02186af011a 0x19c17982f50d16) (w 0x1a2c4088b3906b6 0xbcc1c782f50086 0xc94211829c805f 0x204433380a08087))) (q (q (w 0xbc0218b7506b6 0x19e17980c9011a 0x144a040c02d1049 0x23638f83150ad2) (w 0x1a52050c3571021 0xcf426086af1986 0x1e2a052c2db01be 0x20402f822f0326)) (q (w 0x4f41b982610686 0x20ac19382450fba 0xe5c1c9828d064a 0x2940d286b317a6) (w 0xb6c3aa80df1042 0x1d6c491895b0e2e 0xa84408800d0ea2 0x75c0e881db0616)))) (q (q (q (w 0x43400382ad056e 0x58c16b86470c82 0x77c4144007871e 0x8342ed405f84f2) (w 0xcb4251824d03c2 0x140417981a70012 0xcf402f84f70a22 0xe3c0b186470c96)) (q (w 0x1cec3ad8717102a 0x208416d80df0eb2 0x343a889230eaa 0xae43b080170542) (w 0x4a200bc325000e 0x58c28082f3065a 0xb1c13c405f871e 0xf4402f81170e32))) (q (q (w 0x192c19280170102 0x20841c781630c8e 0x343a889230eaa 0x1c15c87610542) (w 0x66c06983da802f 0x58c00b8393034a 0x20843ad8717071e 0x343a889230eaa)) (q (w 0x1c15c87610542 0xae415b8760800f 0x77c1af8006802f 0x191c414833b0d56) (w 0x203c415838f02c6 0x33fc613405f8562 0xa342a2821709ee 0x292c28e822303ee))))) (q (q (q (q (w 0x77c047826d04d2 0x1acc003835506be 0x191c3208023034a 0x1cec3ad871702c6) (w 0x20ac150800d0eb2 0xc2c4078017056e 0x17c1c7810d0562 0x1c5c1968948800f)) (q (w 0x5e150800d0eb6 0x2092003c0071051 0x56406982f318e6 0xad415981990282) (w 0x2841ad880f03be 0x8c0d286b30726 0xe3c0b1829d1052 0xa84006875b0e2e))) (q (q (w 0x17e00388111056 0x14040c18221004d 0xdc17a81850a22 0xe3c0b1810d0332) (w 0xa84006875b0e2e 0x17c03680071022 0x60c01740379056 0x8c036803703be)) (q (w 0x1c5c1c78163021a 0x20ac150800d0eb6 0x20a402f80071022 0x8c11784da800f) (w 0x9a42e5818b004e 0xbe323864104da 0x8bc57d81511065 0x8c2ef84db004e)))) (q (q (q (w 0x14a01bc64d0c8e 0x6441c4827b050a 0xdc0c585cb04e6 0x7e417282bd005e) (w 0x19043428689005a 0x31cc15482ab0c8e 0xf3c1e4864d191a 0xe3c0b183d9110a)) (q (w 0x1c15682af04aa 0x31cc47c402f821a 0xabc12a816307b2 0x1c1c7810d055a) (w 0x1e2017c02f006f 0x9541ec8c73005a 0x43400382ad055e 0xdc017838f02c6))) (q (q (w 0x10a42df83a4805f 0x161c2c2816102e6 0x193432583d103fa 0xa041344037855a) (w 0x191c320816d04a2 0x26a029c2ad0556 0x21202fc4ad043a 0x1b61c78163034a)) (q (w 0x1a1a042cd0d10c1 0xb4004820d00f2 0x23e4288850103f2 0xbc1c781630c8e) (w 0x1c15682af04aa 0x19452b408f821a 0x192c04783d103f6 0x43415682af04aa))))))))) (q (q (q (q (q (q (q (q (w 0x23e1c78163000e 0xdc04f8cb10029 0x7f432583d10b0e 0xde15682af04aa) (w 0xbc01b84fd0211 0x58c1e88587011e 0x9540fe864b071e 0x1c08682ad055e)) (q (w 0xdc2808980806f 0x192c1e881fd0b0e 0xabc12a838f02c6 0xbc0868007055a) (w 0x9a41358272806f 0x190433e85cb0143 0x52052c4f70c8e 0x1e402940a98442))) (q (q (w 0xcb405280a90bb6 0xbcc01686b30012 0x192c28485110a02 0xabc12a805f0c8e) (w 0x58c003810d055a 0xbc036864d071e 0xdc47c8037011e 0x260fb8272800f)) (q (w 0x972016c2af15d9 0x372017c5bd078e 0xf6201bc9f700c6 0x6c417d8893149e) (w 0x14e1e08037010a 0x293c1ec880311f1 0x304c040405f85f6 0x17e02f863d0362)))) (q (q (q (w 0x18e457831511f1 0x18c036c1f311f1 0x6a031c82b0c7a 0x13a4271832304a2) (w 0x1efc21e808d02e6 0x23e409985c107b2 0x27dc01b806300da 0x17c423808506be)) (q (w 0x1f1c46e80071056 0x335200dc8af06aa 0xde23e83d10e62 0x98a02fcb9f1041) (w 0x35446b406383be 0x20403188f680db 0x31fc61c406391f2 0x824065809703d6))) (q (q (w 0xbec1a4889307b2 0x23e203cc3c10552 0x7c416a808d85ca 0xc1c15682af0e92) (w 0x23e03680070f82 0x23c036808d059d 0x7c40f18748812f 0x1a240ef88f6814b)) (q (w 0x23e4040891f05e6 0x25e46b8097058a 0x1b404b808d05a5 0x77c004406d811e) (w 0x13445ee87208013 0x16ac070863100b2 0x884343818d0cbe 0x144448f81df0bbe))))) (q (q (q (q (w 0x1b40d0800f11ee 0x33940408307019e 0x16647c85010a22 0x9a4046c18902a9) (w 0x1a042e980f51306 0x165c0d8864f014a 0x247c44082a91126 0x339418380cf119a)) (q (w 0x25ea047c5010a22 0x2fec45482db01be 0x1c4425684bb1246 0x21041ab816f00b2) (w 0x204466885b011e 0xc1c440806d11f2 0x7b41784059819e 0x1a04050408f8362))) (q (q (w 0x15c42e983d90b2e 0x13dc02e81b10c9e 0x6f419a4097923e 0x14141ab88e312be) (w 0x1a0419b885b0152 0x13dc0078063065a 0x23e448f84bd0342 0x317a050c06d0102)) (q (w 0x210405088f703be 0x14042888ce5012e 0x12f447c8081123e 0x68402c87c1000e) (w 0x3c031806d065a 0x16428488f880b3 0x23c04682f080b3 0x29420e80f5039a)))) (q (q (q (w 0x5a40d8845107aa 0x23618380cf0552 0x8045f2834511ed 0x248c3a980890cbe) (w 0x216c0b787110e26 0x23442088f9119a 0x12b426884cf07c6 0xc1c4408491091a)) (q (w 0x33c040800f00da 0x2044c059132e 0xfdc1f8811f01e6 0x53408b83d907ea) (w 0x238c0ec833d00d2 0x12b404d84b9097a 0x2243e0808100b2 0x247c0ef826c8003))) (q (q (w 0xe4c1aa88f711f2 0x37c08786f30e26 0x66c007832d094a 0x12aa046c1bd08de) (w 0x15bc03f8be51906 0x130c47c891f0c9e 0x18c05a83d9011a 0x1f040cd8007001e)) (q (w 0x11bc000806d0112 0x23da046c081037a 0x2648f8be50012 0x23dc38b81df00a9) (w 0x247c004865f0eb6 0xcb40468a7f11f2 0x66c02c800f00c6 0x403680890f82)))))) (q (q (q (q (q (w 0x1a12000c081037a 0x247c47b8d1903be 0x411788f90013 0x1da000c08100b2) (w 0xb8424884db0802 0x2a5c20783d91106 0x141442082fb0362 0x90c4ac872110b6)) (q (w 0x77c011842908e2 0x18c19688f70012 0x1c0408059001e 0x1b404487c10336) (w 0x15647c800111c6 0x1aec01183170159 0xb8203bc1b111ee 0x24028864f0852))) (q (q (w 0x136c47c8401123e 0x220c49a849100ee 0x6c454b874907b2 0xe3c17d816900ba) (w 0x20402c806d00c6 0x404487c1000e 0x2562004c8f700aa 0x141442d88f903be)) (q (w 0xcb447b80091082 0x20402c800f00c6 0x1b404487c10336 0x6015800111c6) (w 0x235a004c1ef0ac5 0x1a1c51f8d190a02 0x21d436183410c8e 0x235a007c8f90002)))) (q (q (q (w 0x265416680a50186 0x443a83410606 0x647b800f11f2 0x2092007c66515a1) (w 0x6fc1a140018002 0x53c449402b8386 0x2e845a140518362 0x300416940558d0e)) (q (w 0x51c68b40598262 0x21403582d313fa 0x40c248405d85ae 0xab41db4063910a) (w 0x3c1108af080db 0x4400a40778c62 0xe627180388023 0x20605e80cd0ec1))) (q (q (w 0x8601086c311b9 0x248c1b2819d0639 0xcac250408990c2 0x1e0a047c4e5011b) (w 0x224423409787b2 0x29605d88ac8143 0xc618f81470061 0x236a054c0db1055)) (q (w 0x860b1881f0042 0x22ea058c2890001 0x409784c11846 0x16400382d28177) (w 0x4bc2d88a3903e6 0x9340ee40598002 0x161421583cd03ee 0x4bc2d881f3027e))))) (q (q (q (q (w 0x220a05ec001039e 0x72c1058481014e 0x183462483cd05a2 0x7cc1818585005a) (w 0x409785b11472 0x240a016c82b021a 0x1c42053c00106b2 0xe744308b7510ae)) (q (w 0x23a42da88bb17da 0xd7c35780070016 0x16c42c283cd10f6 0x31e00081f3025e) (w 0x1d411e874b01fd 0x68c16f8b5304e2 0x1c44385876701ce 0x28438087030a0a))) (q (q (w 0x1ac474831d10c2 0x35402c81d9064a 0xd7c35787a1021a 0x31c041860d10f6) (w 0x40f9813f108e 0x22405d831a80b3 0xcb41c987111246 0x43404180590336)) (q (w 0x21ec1af86af000e 0x31c0f9860d027e 0x29c4818001108e 0xf3401588ba80b3) (w 0x2f42c2860d07c6 0x409785b103e6 0x21ec00380a700b2 0xb6086882b005a)))) (q (q (q (w 0xebc2c2806d05a1 0x16c451c830703e6 0x16600080cf025e 0xb6016882b0f8e) (w 0x168c02682ff0165 0x2026c02d0002 0xf1c00040758b82 0x29e0f980008113)) (q (w 0x205dc5e70001 0x84c00040bd8b7e 0x3362b48000818f 0x2069c56b0001) (w 0x160c00040d98b12 0x3861e8800081bb 0x2073c57f0001 0x17a400040f3879a))) (q (q (w 0x3de2de800081eb 0x207cc1e90001 0x79400040fd83fa 0x4062c2800081ff) (w 0x2081c2470001 0x226c000410b94d2 0x44e38a8000821b 0x208bcb0f0001)) (q (w 0x2e140004119972a 0x48645c8000823f 0x2092c9fb0001 0x2c54000412993e6) (w 0x4e618c80008257 0x209dccb50001 0x289c000413d9922 0x50e0cf80008283))))))) (q (q (q (q (q (q (w 0x20a2cadd0001 0xb0400041478832 0x53e61d8000829b 0x20aac9110001) (w 0xd1c0004157867e 0x59666a800082bf 0x20b4c16b0001 0x200c000416b9a66)) (q (w 0x5be1d1800082db 0x208dc11b0001 0x234400041718b02 0x5de306800082eb) (w 0x20bcc21f0001 0x4bc000417b8c1e 0x4fe09f8000825f 0x20bfc3390001))) (q (q (w 0x10f400041858c2e 0x6264ed8000830f 0x20c5c7bf0001 0x13c000418d9456) (w 0x63e1d48000809f 0x2049c0930001 0x56c0004191875e 0x5f60be800082b7)) (q (w 0x20c9c3150001 0x1c64000419983a6 0x41e0838000833b 0x20cfc36d0001) (w 0x22c00040c18182 0x68e13780008117 0x2038c0710001 0x4cc00040ef81de)))) (q (q (q (w 0x69e0da80008267 0x209ac1350001 0x2cc000414b8296 0x6a61b980008167) (w 0x20d6c1fb0001 0xbac0004025804a 0x12e0258000835f 0x2032c0650001)) (q (w 0xeac00041b18526 0x6d60e580008367 0x20aec15d0001 0x24a400041b786a6) (w 0x38e07180008377 0x20dfc2830001 0xf1400041c5865e 0x1f603e8000838f))) (q (q (w 0x208ac1150001 0x31cc00041c99382 0x42608480008397 0x200fc01f0001) (w 0x254000415382a6 0x3460688000812b 0x20cac1950001 0x4c00041cd8476)) (q (w 0xbe01780008027 0x20e9c7e30001 0xdc000403b8076 0x65df8000806f) (w 0x75e07080fd0201 0x10942738c1d0591 0x163c013801307fe 0x168c0448115031a))))) (q (q (q (q (w 0x16cc0eb80d10552 0xbec05940d1825e 0x16406880b38b46 0x5842e781dc81a3) (w 0x52c1e0858f0026 0x1c40bb85a5022a 0x30c04b40138166 0x4e0688012812f)) (q (w 0x4a04bc0d7012d 0x4e016882b009a 0x69a016c0b10029 0x1bc09c404d8ce2) (w 0x52411784f480df 0x27c093842509b6 0x5204fc58f0386 0x122412540b1817a))) (q (q (w 0x7e4071868b076e 0x52059cae70182 0x204a061c01302fe 0x208445d80070022) (w 0x2c053812f0182 0x8ca005c0a7101e 0x4c061800b0022 0x6141f98c568017)) (q (w 0x14240388199099a 0x4c00580da8187 0x6b405980648017 0x1744189406595ce) (w 0x3bc01481d10586 0x5dc0848471146e 0x1c604480710392 0x5401dc1df0075)))) (q (q (q (w 0x2c00981cf00e2 0x4c06081b68017 0x1092005c00b00e3 0x11c40c0804d0282) (w 0x16d4461808c809b 0x236005812f098a 0x2ce17982f50351 0x11bc02681410119)) (q (w 0x2c09784c50b6a 0xa2c13e8122809b 0x460088012811b 0x24bc25d87510019) (w 0x204c40788111032 0x11bc00880590d5a 0x13400584c500de 0x97a026c24f0026))) (q (q (w 0x132037c98707e6 0x542026c00b00b2 0x14a427a84a501f6 0xadc0ac81ab00de) (w 0x22ec4cb80c90716 0x30409785b508de 0x125c2678509005a 0x232016c00b0026)) (q (w 0x10940be820b01fe 0x2c26784290532 0x24b40b8408d80c2 0x234037813f02f6) (w 0x8c24b812f00c2 0x2c28484cf029e 0x134061802d07c6 0x2a008c0110026)))))) (q (q (q (q (q (w 0xbcc064402d82ba 0xb401d8828809b 0x2c02c80130022 0x24bc408400b80e2) (w 0x2c40f4011901e 0x2e00588dc8027 0x4c09781210029 0x1b1c00a400b8016)) (q (w 0xb605f80aa8027 0xee06089870f6d 0x190c32580cd19f9 0x6c2030c63d00b3) (w 0x3540ba406f8386 0x64a038c4cd072a 0x130c0aa408d814e 0x192c43f82d08157))) (q (q (w 0x4cc046863d0c86 0xc0c46e808d814e 0x24c24840bf9056 0x30e14380ae8127) (w 0x8940b8800f00c1 0x18606086c30176 0x22405f8075002a 0x50c0148bee8193)) (q (w 0x23c02c82fd0c9e 0x196c26185010a22 0x30423781390366 0x261c67440298112) (w 0x23e060868b022e 0x18a064c0c9103d 0x18e04482f301aa 0x2fe05f819f0029)))) (q (q (q (w 0x19407181bf03a5 0x2fc064406595ce 0x2c2148038817f 0x18424180108073) (w 0x540588331039a 0x11bc06080bf05ba 0x1ab42d6865f0ea2 0x207c40c8387049e)) (q (w 0x46415800b017e 0xa8c31c843305cd 0x2c436180bb039a 0xc2400580bf002a) (w 0x33ca008c82b0022 0x71c070805b015e 0x6bc0af8103018e 0x15c06e40c98016))) (q (q (w 0x196c02f405781a6 0x18c400780370c02 0x1b0c0e682a300c2 0x30400a80b1167a) (w 0x16b400580bf1032 0x4400580bf1032 0x362008c81f1056 0x1dc40f40378276)) (q (w 0x2c4151807d0866 0x7340088a6d0176 0x4605480151056 0x2202fc09b0f75) (w 0x119c03e86370106 0x2615182530082 0x1fc498806900bd 0x8c47340418016))))) (q (q (q (q (w 0xab40da405f91d2 0x5141db80cf0096 0x2c408381d30202 0x64405380bf002a) (w 0x12e0058011060a 0x1242030c0c30015 0x4c408282d3125a 0xaac1ca80d5005a)) (q (w 0xcc0488c8c805b 0x1aac35684c108de 0x23a43a8865f0492 0x18463c8bc71246) (w 0xa8c04d88610402 0xc0c05881c70252 0x1f1c2d680a7038a 0x2fc00a819f115e))) (q (q (w 0x22b2019c00b0022 0x4405f88af033e 0x21140cf884680fb 0xce02580330022) (w 0xc0c05f81c1023d 0xe7c00440838022 0x44181816b0106 0xb42004c1e70546)) (q (w 0x1ec545805b003e 0x5ac00480b90762 0x29c18180b10546 0x260f38011017e) (w 0x49407a878900dd 0x6f406e810110b2 0x88c4748001042e 0xa8c10082e9178e)))) (q (q (q (w 0xc0c05380b10252 0x540cf81e70f8e 0xcc00880bf00fa 0x190408c40018016) (w 0x1be0048014803f 0x20e07480f10ea9 0x6019800100dd 0x31ec41c801f0071)) (q (w 0xd040cf8a3f0346 0x442380c114da 0x602580330022 0x741d081670f65) (w 0x5ac0b6810b0412 0xaa417c81290546 0x7e008819f0002 0x1ba42ca82010251))) (q (q (w 0x23a429189cd0e56 0x440cf807d003e 0x464152401f8016 0x4400082a9003e) (w 0x18dc04c805a803f 0x5ac0b68061003a 0x71c09482a3017a 0x417c80bf014e)) (q (w 0x7c00a801d8022 0x2a2c1d8401f8096 0x2fc151816b02da 0x79c008800105f2) (w 0x400f8227002a 0x5400e80130023 0x5400880088027 0x600080030026)))))))) (q (q (q (q (q (q (w 0x55c0708bcb0191 0x2c40af803d0206 0x2600088128007 0x93c0338cd10005) (w 0xc2c35684bd023a 0x24407835f0176 0x2c00082331056 0x40b1882b0046)) (q (w 0x11ac03d80ae8007 0x55c07981c70c62 0x5a40af81af007a 0x4600580b1018e) (w 0x2cc0ca81831021 0x28c01a810e8027 0xa5c0968761016a 0x59402c80d90a22))) (q (q (w 0xa3c148836300e6 0x60c00b80eb1022 0x11bc03381350c9e 0xb5c24a80290cb6) (w 0x1c0d286ad0182 0x1d6c38b80130dba 0x411984bd001a 0x1a443008146803b)) (q (w 0x11540218399051a 0x148c259854909ee 0x2c4009801d1042 0x69435680bb0006) (w 0x1d6c38b875112b6 0x2400687590e76 0x8cc4158023097a 0xe00081630002)))) (q (q (q (w 0x67408980870299 0x48464980970c96 0x4060815b0312 0x4e0fc8064801b) (w 0x30417282f30339 0xc006887a803b 0xa7c008400d8002 0x2dd2008c0010026)) (q (w 0x211c192835f023a 0x1c25e816d05a6 0x26ba00fc00b014e 0x1141aa8847105e) (w 0xa3c38b86dd19a2 0x1bd44de875b01be 0xcb445785ad0cbe 0x2d404b80d5022a))) (q (q (w 0x12f43568899003e 0x7e000800b034a 0x19d438985ad1651 0x3c19b85a919a2) (w 0x22409d816d05a6 0x740c480d9012e 0x56c008801f0176 0x12f435680a70162)) (q (w 0x34000800b000e 0x3e00080030466 0x460b6809d012d 0x63c05080970771) (w 0x2c4011800300f2 0x2942d6865f0ea2 0x8cc00781530136 0x2c000800d0d5e))))) (q (q (q (q (w 0x7e06a80c4803b 0x211c050835f0f2e 0x43578233000e 0xa417d80108053) (w 0x1d443ad8717003a 0x2c405285ad0cbe 0x26c0118003014e 0x1abc119800f02a6)) (q (w 0xe0058001001a 0x3e407e81b90061 0x7c08d806b005a 0x58a006c0d5000e) (w 0xe00a80010006 0x1a2c08280e70921 0x30406a82f305a6 0x22c02a400f85ca))) (q (q (w 0x21ec00080c1163e 0x40b180010006 0x7626681548023 0x59200fc07501b1) (w 0x6bc0af8025027a 0x20a40ef81131726 0x1eac0038ae70006 0x7a014c0110182)) (q (w 0xa4415401f8112 0xb60ef81128053 0x20ac00182f31052 0xb428880768063) (w 0x2cf4058803383be 0xc00b828d1052 0x20ac01887ab0022 0x2a401480110d66)))) (q (q (q (w 0x4da00bc00102c6 0x63408a85130126 0xa606a808901ee 0xe4c0b6805d108d) (w 0xb4a018c0170022 0x1c5c0188325014e 0x5c2d68a410eb6 0xc60058011000e)) (q (w 0xc445780291205 0x1acc00381a5001e 0xa600b80d50022 0x72c0318131013d) (w 0xbcc172800f011e 0xc06a80290f8e 0xbc4814029802e 0x14a017c0170026))) (q (q (w 0x684001839306aa 0x16b4520875b0e2e 0x4c014802f115e 0x2c00886b3002e) (w 0x63c0de88e68063 0x20bc4fb81a71722 0x2d41ec80d702f2 0xca41a882cd10c2)) (q (w 0x1d6c36e8031064a 0xbc45785ad1482 0x5c00183c10026 0xa400880070d66) (w 0x39466840138016 0x1a0c00d88e9105e 0x7c1ec818b05a6 0x2ac046813300ea)))))) (q (q (q (q (w 0x1c3598017014e 0xfa400880290026 0x6c437c84f48037 0x267c26d81bd045e) (w 0x4b4070813b08e2 0x7e00189f7002e 0xc8c07481d50461 0x151426f84e90092)) (q (w 0x7c27b818702e6 0x65c4fb844d0e6a 0xb44169882f015a 0xcb400381a10006) (w 0xd543d08017014e 0x7e000801119a2 0x114423882f0195 0x1b7439d801f07b2))) (q (q (w 0xa3414782910e2e 0x29044de875b0eb2 0x1acc44c88af0b5a 0x2c400d832d0342) (w 0x4c00a801702b6 0x2c0088029097a 0x2ec5c980368027 0x2c40ad801303be)) (q (w 0x5c0018015014e 0x56c5bc802c8027 0x1f1c00b80030f8a 0x20a009c0130037) (w 0xf740b68847010a 0x76402088af11d2 0xe54038800d001e 0x4c00b800301aa)))) (q (q (q (w 0x360058011000e 0x3b4023801909e1 0x1c1c05b8111021e 0x80c102872f0dba) (w 0x211c0748bc70936 0x8c1ee87a11132 0x14400a80a500be 0x29c00e807f00d2)) (q (w 0x1c00980170006 0x2c008800d0336 0xbf4015810c801b 0x6f42378069012a) (w 0x9a007c0110006 0x293401d83d307e6 0x66400788e90182 0x34256809b0972))) (q (q (w 0x4c0088003000e 0x40b1801b0002 0x6ec03681008003 0x29c058830703a6) (w 0x400a8191020e 0xb2001c0cf0016 0x2402682f3007e 0x1e414882b0002)) (q (w 0xb2006c3670001 0x20428085d7049e 0x5bc02b80f300b2 0x14058802502be) (w 0x20ac41480090256 0x58002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,152),(1,14295670937),(2,117110068748332),(3,117110068748316),(4,1474624),(5,102),(6,12080128054),(16,212),(25,626470506366942355521260617854),(39,117111478493287),(84,1474656),(88,233),(93,16980517101),(907,3547457),(1246,31435650307129169148248093),(1640,96718788372538105765666845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472822 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0x1c5c668835f0065 0x26f432f828d0eb6 0x2c440c85ad0976 0xcb4359800d009e) (w 0x2ec00380050012 0x400588291056 0xc05480010006 0x210002)) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h28 h56 h58 h60 h84
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,Z1859,Z2806⟩,⟨⟨(R u71 Z330 71),Z4083,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),Z2152,Z3200⟩,⟨⟨Z535,Z4161,Z535,Z535⟩,(R u84 Z1428 84),Z2361,Z3574⟩,⟨(R u71 Z736 71),Z1594,(R Z2588 u122 122),Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4026 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1002 84),(R u101 Z1895 101),Z2889⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,(R u84 Z1225 84),Z2217,Z3259⟩,⟨Z583,Z1498,Z2385,Z3663⟩,⟨Z774,Z1636,Z2642,(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4044 u50 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,(R u101 Z1941 101),(R u121 Z2938 121)⟩,⟨⟨Z473,(R Z4121 u50 50),Z473,Z473⟩,Z1320,Z2250,Z3304⟩,⟨(R Z625 u5 5),Z1539,Z2435,Z3789⟩,⟨Z804,Z1725,(R u84 Z2689 84),(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z289,(R Z4063 u62 62),Z289,Z289⟩,Z1123,Z2053,(R u121 Z3132 121)⟩,⟨⟨Z496,Z4140,Z496,Z496⟩,Z1374,(R u37 Z2291 37),Z3355⟩,⟨Z681,Z1562,Z2484,Z3875⟩,⟨(R u84 Z891 84),Z1799,Z2784,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4013 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z945 84),Z1868,Z2833⟩,⟨⟨(R u7 Z342 7),Z4088,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),Z2161,(R Z3207 u122 122)⟩,⟨Z544,(R u84 Z1437 84),Z2367,Z3589⟩,⟨(R u71 Z745 71),Z1600,(R Z2593 u122 122),Z3919⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4030 u26 26) u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1012 84),(R u101 Z1901 101),Z2900⟩,⟨⟨(R u65 Z418 65),(R Z4108 u50 50),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1265 121),Z2221,Z3263⟩,⟨Z590,Z1503,Z2409,Z3719⟩,⟨Z785,Z1647,Z2646,Z3941⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4049,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121)⟩,⟨⟨Z479,(R Z4125 u56 56),Z479,Z479⟩,Z1328,Z2256,(R Z3311 u124 124)⟩,⟨Z632,Z1544,Z2460,Z3823⟩,⟨Z811,Z1753,(R u37 Z2716 37),Z3959⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4067,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1128,Z2058,(R u121 Z3142 121)⟩,⟨⟨Z503,(R Z4145 u62 62),Z503,Z503⟩,Z1385,(R u101 Z2311 101),Z3388⟩,⟨Z690,Z1580,(R u121 Z2519 121),Z3884⟩,⟨Z899,Z1818,Z2791,(R Z3976 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4018 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z952 84),(R u37 Z1875 37),Z2841⟩,⟨⟨(R u71 Z362 71),(R Z4092 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1196,(R Z2168 u122 122),(R (R Z3232 u59 59) u61 61)⟩,⟨(R Z571 u28 28),(R (R Z1470 u25 25) u61 61),Z2372,Z3614⟩,⟨(R u71 Z751 71),(R Z1628 u28 28),(R (R Z2615 u49 49) u59 59),Z3924⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,(R u84 Z1019 84),(R u101 Z1932 101),Z2907⟩,⟨⟨(R u65 Z430 65),Z4113,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1274 121),(R u60 Z2229 60),Z3274⟩,⟨Z595,Z1530,Z2418,Z3754⟩,⟨Z791,Z1657,Z2674,Z3945⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4054,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1074 u69 69),(R u101 (R u71 Z1999 71) 101),(R u121 Z3036 121)⟩,⟨⟨Z483,Z4131,Z483,Z483⟩,(R Z1338 u122 122),Z2264,Z3319⟩,⟨(R Z646 u69 69),Z1550,Z2472,Z3858⟩,⟨(R u65 Z845 65),Z1758,(R u101 Z2736 101),Z3964⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4071,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1145 7),(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨Z519,(R Z4151 u62 62),Z519,Z519⟩,Z1390,(R u101 Z2320 101),Z3432⟩,⟨Z701,Z1584,(R u121 Z2532 121),Z3897⟩,⟨(R u84 Z904 84),Z1845,Z2796,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4022 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z997 84),(R u101 Z1889 101),Z2856⟩,⟨⟨(R u71 Z367 71),(R Z4099 u62 62),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1215 84),(R (R Z2193 u41 41) u59 59),Z3244⟩,⟨Z576,Z1494,Z2377,Z3620⟩,⟨Z768,(R Z1632 u28 28),Z2632,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4040,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R u101 Z1937 101),Z2911⟩,⟨⟨Z467,Z4117,Z467,Z467⟩,(R u121 Z1280 121),(R u60 Z2233 60),Z3294⟩,⟨Z599,Z1534,Z2430,Z3760⟩,⟨Z799,(R u101 (R u65 Z1698 65) 101),(R u84 Z2680 84),Z3950⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4058,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1079,Z2029,(R u121 Z3040 121)⟩,⟨⟨Z487,(R Z4135 u42 42),Z487,Z487⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2273 u124 124),Z3333⟩,⟨Z652,Z1556,Z2479,Z3863⟩,⟨(R u65 Z853 65),Z1763,(R u101 Z2745 101),Z3968⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4075 u56 56),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),(R u121 Z2109 121),Z3192⟩,⟨⟨Z525,(R (R Z4156 u50 50) u62 62),Z525,Z525⟩,Z1421,Z2333,Z3443⟩,⟨Z705,Z1589,Z2573,(R Z3904 u26 26)⟩,⟨Z908,Z1849,Z2801,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,Z1865,Z2817⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4085 u42 42),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),Z2154,Z3204⟩,⟨⟨Z538,(R (R Z4163 u56 56) u62 62),Z538,Z538⟩,(R u84 Z1431 84),Z2362,Z3575⟩,⟨(R u71 Z739 71),Z1595,(R Z2589 u122 122),Z3912⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4027 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1003 84),(R u101 Z1896 101),Z2892⟩,⟨⟨Z387,(R Z4105 u42 42),Z387,Z387⟩,(R u84 Z1226 84),Z2218,Z3260⟩,⟨Z586,Z1499,Z2388,Z3665⟩,⟨Z775,Z1639,Z2643,(R Z3936 u62 62)⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,Z1054,Z1957,(R u121 Z2939 121)⟩,⟨⟨Z476,Z4122,Z476,Z476⟩,Z1322,Z2251,Z3305⟩,⟨Z626,Z1541,Z2456,Z3791⟩,⟨Z805,Z1749,(R u84 Z2692 84),Z3955⟩⟩,⟨⟨⟨Z290,Z4064,Z290,Z290⟩,Z1124,Z2054,(R u121 Z3136 121)⟩,⟨⟨Z497,(R Z4141 u50 50),Z497,Z497⟩,Z1378,(R u101 Z2304 101),Z3384⟩,⟨Z684,Z1563,Z2485,Z3880⟩,⟨(R u84 Z892 84),Z1813,Z2786,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4015 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z947 84),Z1869,Z2834⟩,⟨⟨(R u7 Z343 7),Z4089,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1177,(R Z2164 u122 122),(R Z3209 u122 122)⟩,⟨Z545,(R Z1443 u124 124),Z2368,Z3591⟩,⟨(R u71 Z746 71),Z1603,Z2594,Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4032 u26 26) u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1014 84),(R u101 (R Z1904 u69 69) 101),Z2901⟩,⟨⟨(R u65 Z421 65),Z4109,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1268 121),Z2222,Z3264⟩,⟨Z591,Z1508,Z2411,Z3721⟩,⟨Z787,Z1653,Z2647,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4050,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1974 7) 37),(R u121 Z2943 121)⟩,⟨⟨Z480,(R Z4128 u62 62),Z480,Z480⟩,Z1331,Z2258,(R Z3313 u124 124)⟩,⟨Z635,Z1545,Z2461,Z3824⟩,⟨(R u1 Z823 1),Z1754,(R u101 Z2729 101),Z3961⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4068,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1135 7),Z2059,(R u121 Z3143 121)⟩,⟨⟨Z509,(R Z4147 u50 50),Z509,Z509⟩,Z1387,(R u101 Z2313 101),Z3390⟩,⟨Z694,Z1581,(R u121 Z2523 121),Z3885⟩,⟨(R u84 Z901 84),Z1824,Z2792,(R Z3978 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4019 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,Z958,(R u37 Z1879 37),Z2843⟩,⟨⟨(R u71 Z363 71),Z4093,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1209 84),(R Z2169 u122 122),(R (R Z3233 u59 59) u61 61)⟩,⟨(R Z572 u28 28),(R (R Z1473 u25 25) u61 61),Z2373,Z3616⟩,⟨Z758,(R Z1629 u28 28),(R (R Z2616 u49 49) u59 59),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4037,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1020 84),(R u101 Z1933 101),Z2908⟩,⟨⟨Z436,(R Z4114 u42 42),Z436,Z436⟩,(R u121 Z1276 121),Z2230,(R u60 Z3283 60)⟩,⟨Z596,Z1531,Z2420,Z3756⟩,⟨Z794,Z1658,Z2676,Z3947⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4055,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R u121 Z3037 121)⟩,⟨⟨Z484,(R Z4132 u42 42),Z484,Z484⟩,(R Z1339 u122 122),Z2267,Z3321⟩,⟨(R Z647 u69 69),Z1551,Z2474,Z3860⟩,⟨(R u65 Z847 65),Z1760,(R u101 Z2738 101),Z3965⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4072,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),(R u121 Z2100 121),Z3186⟩,⟨⟨Z520,Z4152,Z520,Z520⟩,Z1391,(R u101 Z2322 101),Z3434⟩,⟨Z702,Z1585,Z2537,Z3898⟩,⟨(R u84 Z905 84),Z1846,Z2797,Z4001⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4023 u26 26),Z61,Z61⟩,(R u84 Z998 84),(R u101 Z1890 101),Z2858⟩,⟨⟨(R u71 Z368 71),(R Z4100 u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,(R (R Z2194 u41 41) u59 59),Z3247⟩,⟨Z577,Z1495,Z2379,Z3642⟩,⟨Z770,Z1633,Z2637,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4041 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨⟨Z469,Z4118,Z469,Z469⟩,Z1282,(R u60 Z2240 60),Z3298⟩,⟨Z602,Z1535,Z2432,Z3762⟩,⟨Z801,(R u101 (R u65 Z1703 65) 101),(R u84 Z2683 84),(R Z3951 u42 42)⟩⟩,⟨⟨⟨Z189,(R Z4059 u50 50),Z189,Z189⟩,Z1104,(R Z2034 u56 56),(R u121 Z3041 121)⟩,⟨⟨Z488,(R (R Z4136 u42 42) u56 56),Z488,Z488⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2274 u124 124),Z3338⟩,⟨Z653,Z1557,Z2480,Z3864⟩,⟨(R u65 Z854 65),Z1765,Z2748,Z3969⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4077 u62 62),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),Z2145,Z3193⟩,⟨⟨Z526,(R Z4157 u50 50),Z526,Z526⟩,(R u84 Z1422 84),Z2344,Z3458⟩,⟨(R u7 Z707 7),Z1590,Z2577,Z3906⟩,⟨Z909,Z1855,Z2802,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4011 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,Z1866,Z2824⟩,⟨⟨Z334,(R Z4086 u42 42),Z334,Z334⟩,(R u71 Z1172 71),Z2156,(R Z3205 u122 122)⟩,⟨⟨Z540,(R Z4164 u56 56),Z540,Z540⟩,Z1432,Z2365,Z3578⟩,⟨(R u71 Z740 71),Z1597,(R Z2591 u122 122),Z3914⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4028 u26 26) u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1006 84),(R u101 Z1898 101),Z2896⟩,⟨⟨(R u1 Z398 1),Z4106,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1227 84),Z2219,Z3261⟩,⟨Z587,Z1500,Z2401,Z3689⟩,⟨Z777,Z1641,Z2644,Z3938⟩⟩,⟨⟨⟨Z156,(R Z4046 u56 56),Z156,Z156⟩,Z1056,(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121)⟩,⟨⟨Z477,Z4123,Z477,Z477⟩,Z1325,Z2253,Z3306⟩,⟨Z628,Z1542,Z2458,Z3793⟩,⟨Z808,Z1750,(R Z2694 u124 124),(R Z3956 u56 56)⟩⟩,⟨⟨⟨Z291,Z4065,Z291,Z291⟩,Z1126,Z2056,(R u121 Z3137 121)⟩,⟨⟨Z499,Z4142,Z499,Z499⟩,Z1381,(R u101 Z2307 101),Z3385⟩,⟨Z685,Z1566,Z2487,Z3881⟩,⟨(R u84 Z894 84),Z1814,Z2788,(R Z3974 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z948 84),Z1870,Z2837⟩,⟨⟨(R u7 Z344 7),Z4090,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,(R Z2166 u122 122),(R Z3210 u122 122)⟩,⟨Z546,Z1447,Z2369,Z3593⟩,⟨(R u71 Z748 71),Z1604,Z2601,(R Z3921 u42 42)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4033 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1017 84),Z1905,Z2902⟩,⟨⟨(R u65 Z422 65),(R Z4110 u56 56),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1270 121),Z2223,(R u60 Z3270 60)⟩,⟨Z593,Z1514,Z2414,Z3722⟩,⟨Z788,Z1654,(R u60 Z2655 60),Z3943⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4052,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121)⟩,⟨⟨Z481,(R Z4129 u62 62),Z481,Z481⟩,(R Z1336 u122 122),Z2260,(R Z3315 u124 124)⟩,⟨Z637,Z1546,Z2462,Z3830⟩,⟨(R u65 Z840 65),Z1755,(R u101 Z2732 101),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4069,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1137 7),Z2061,(R u121 Z3144 121)⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,Z1388,(R u101 Z2316 101),Z3425⟩,⟨Z695,Z1582,(R u121 Z2525 121),Z3886⟩,⟨(R u84 Z902 84),Z1839,Z2793,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4020 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,(R u37 Z1880 37),Z2850⟩,⟨⟨(R u71 Z365 71),Z4094,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,Z2170,(R (R Z3234 u59 59) u61 61)⟩,⟨Z573,Z1475,Z2374,Z3618⟩,⟨Z762,Z1630,(R (R Z2618 u49 49) u59 59),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1021 84),(R u101 Z1934 101),Z2909⟩,⟨⟨Z440,(R Z4115 u42 42),Z440,Z440⟩,(R u121 Z1277 121),(R u60 Z2231 60),Z3292⟩,⟨Z597,Z1532,Z2421,Z3757⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),(R u84 Z2677 84),Z3948⟩⟩,⟨⟨⟨Z185,(R Z4056 u42 42),Z185,Z185⟩,Z1076,Z2011,(R u121 Z3038 121)⟩,⟨⟨Z485,(R Z4133 u42 42),Z485,Z485⟩,(R Z1340 u122 122),(R Z2270 u124 124),Z3322⟩,⟨(R Z649 u69 69),Z1553,Z2475,Z3861⟩,⟨(R u65 Z849 65),Z1761,(R u101 Z2740 101),Z3966⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4073 u50 50),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1149 7),(R u121 Z2102 121),Z3187⟩,⟨⟨Z522,(R Z4153 u50 50),Z522,Z522⟩,Z1392,Z2325,Z3437⟩,⟨Z703,Z1586,Z2568,Z3902⟩,⟨(R u84 Z906 84),Z1847,Z2798,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4024 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z999 84),(R u101 Z1891 101),Z2886⟩,⟨⟨(R u71 Z369 71),Z4102,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1220 84),Z2201,Z3257⟩,⟨Z579,Z1496,Z2382,Z3656⟩,⟨Z771,Z1634,Z2639,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4042,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨⟨Z470,Z4119,Z470,Z470⟩,Z1315,(R u60 Z2242 60),Z3299⟩,⟨Z605,Z1536,Z2433,Z3763⟩,⟨Z802,(R u101 (R u65 Z1704 65) 101),Z2685,Z3952⟩⟩,⟨⟨⟨Z284,Z4060,Z284,Z284⟩,Z1116,Z2049,(R Z3050 u124 124)⟩,⟨⟨Z491,(R (R Z4138 u42 42) u62 62),Z491,Z491⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2275 u124 124),Z3339⟩,⟨Z656,Z1559,Z2482,Z3866⟩,⟨(R u65 Z856 65),Z1773,Z2780,Z3970⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4078,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),Z2148,Z3198⟩,⟨⟨Z529,(R Z4158 u56 56),Z529,Z529⟩,Z1423,Z2356,Z3501⟩,⟨(R u7 Z725 7),Z1591,Z2583,Z3908⟩,⟨Z910,Z1857,Z2803,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z940 u20 20),Z1867,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z341 7),Z4087,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),Z2158,(R Z3206 u122 122)⟩,⟨⟨Z541,(R Z4167 u62 62),Z541,Z541⟩,(R u84 Z1434 84),Z2366,Z3579⟩,⟨(R u71 Z742 71),Z1598,(R Z2592 u122 122),Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4029 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1009 84),(R u101 Z1899 101),Z2897⟩,⟨⟨(R u65 Z415 65),Z4107,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1228,Z2220,Z3262⟩,⟨Z588,Z1502,Z2408,Z3716⟩,⟨Z778,Z1644,Z2645,Z3939⟩⟩,⟨⟨⟨Z159,(R Z4048 u62 62),Z159,Z159⟩,Z1058,(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121)⟩,⟨⟨Z478,(R Z4124 u56 56),Z478,Z478⟩,Z1326,Z2254,Z3310⟩,⟨Z631,Z1543,Z2459,Z3820⟩,⟨Z809,Z1752,Z2700,(R Z3958 u62 62)⟩⟩,⟨⟨⟨Z293,Z4066,Z293,Z293⟩,Z1127,Z2057,(R u121 Z3138 121)⟩,⟨⟨Z500,(R Z4143 u56 56),Z500,Z500⟩,Z1384,(R u101 Z2310 101),Z3386⟩,⟨Z686,Z1568,(R u121 Z2516 121),Z3883⟩,⟨Z895,Z1817,Z2790,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4017 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z950 84),(R u37 Z1873 37),Z2839⟩,⟨⟨(R u71 Z361 71),(R Z4091 u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1184,(R Z2167 u122 122),Z3211⟩,⟨(R Z569 u28 28),(R (R Z1469 u25 25) u61 61),Z2371,Z3596⟩,⟨(R u71 Z749 71),Z1606,Z2604,(R Z3922 u42 42)⟩⟩,⟨⟨⟨Z87,Z4034,Z87,Z87⟩,(R u84 Z1018 84),(R u37 Z1907 37),Z2906⟩,⟨⟨(R u65 Z424 65),(R Z4112 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1271 121),Z2228,(R u60 Z3271 60)⟩,⟨Z594,Z1527,Z2415,Z3724⟩,⟨Z790,Z1655,(R (R (R Z2670 u20 20) u50 50) u56 56),Z3944⟩⟩,⟨⟨⟨Z182,Z4053,Z182,Z182⟩,(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z482,Z4130,Z482,Z482⟩,(R Z1337 u122 122),Z2262,(R Z3316 u124 124)⟩,⟨Z644,Z1547,Z2465,Z3854⟩,⟨(R u65 Z843 65),Z1756,(R u101 Z2734 101),Z3963⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4070 u42 42),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),(R u121 Z2093 121),(R u121 Z3149 121)⟩,⟨⟨Z514,(R Z4149 u56 56),Z514,Z514⟩,Z1389,(R u101 Z2317 101),Z3427⟩,⟨Z700,Z1583,(R u121 Z2529 121),Z3896⟩,⟨(R u84 Z903 84),Z1842,Z2794,(R Z3999 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4021 u26 26),Z35,Z35⟩,Z969,(R u37 (R Z1888 u5 5) 37),Z2855⟩,⟨⟨(R u71 Z366 71),(R Z4096 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1213 84),(R (R Z2191 u41 41) u59 59),(R Z3236 u59 59)⟩,⟨Z574,Z1476,Z2375,Z3619⟩,⟨Z764,(R Z1631 u28 28),Z2630,(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4039,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1022 84),(R u101 Z1936 101),Z2910⟩,⟨⟨Z441,Z4116,Z441,Z441⟩,(R u121 Z1279 121),Z2232,Z3293⟩,⟨Z598,Z1533,Z2424,Z3758⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2679,Z3949⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4057,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1077,Z2022,(R u121 Z3039 121)⟩,⟨⟨Z486,(R (R Z4134 u42 42) u50 50),Z486,Z486⟩,Z1341,(R Z2272 u124 124),Z3328⟩,⟨(R Z651 u69 69),Z1554,Z2478,Z3862⟩,⟨(R u65 Z851 65),Z1762,(R u101 Z2742 101),Z3967⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4074,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1158 71),(R u121 Z2106 121),Z3188⟩,⟨⟨Z523,(R (R Z4154 u50 50) u56 56),Z523,Z523⟩,Z1393,Z2329,Z3439⟩,⟨Z704,Z1588,Z2570,(R Z3903 u26 26)⟩,⟨Z907,Z1848,Z2799,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4025 u26 26) u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1000 84),(R u101 Z1892 101),Z2888⟩,⟨⟨(R u71 Z370 71),Z4103,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1221 84),Z2202,Z3258⟩,⟨Z581,Z1497,Z2383,Z3658⟩,⟨Z773,Z1635,Z2641,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4043,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1050,(R u101 Z1940 101),(R u121 Z2937 121)⟩,⟨⟨Z472,(R Z4120 u50 50),Z472,Z472⟩,Z1316,(R u60 Z2243 60),Z3300⟩,⟨Z609,Z1538,Z2434,Z3787⟩,⟨Z803,Z1712,(R u84 Z2686 84),Z3953⟩⟩,⟨⟨⟨Z287,(R Z4061 u56 56),Z287,Z287⟩,Z1121,Z2051,(R u60 (R (R Z3077 u28 28) u59 59) 60)⟩,⟨⟨Z493,(R Z4139 u42 42),Z493,Z493⟩,(R (R Z1366 u28 28) u59 59),Z2276,Z3341⟩,⟨Z675,Z1560,Z2483,Z3868⟩,⟨Z859,Z1788,Z2781,(R Z3971 u42 42)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4080,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),Z2150,Z3199⟩,⟨⟨Z531,(R Z4160 u62 62),Z531,Z531⟩,(R u84 Z1425 84),Z2358,Z3572⟩,⟨(R u71 Z733 71),Z1592,Z2586,Z3909⟩,⟨Z915,Z1858,Z2805,(R Z4008 u42 42)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
