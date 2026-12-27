import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s18844 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 783720904437121068) (lf 548869) (lf 548869)) (node (lf 134702591025301) (lf 1130537660042870852) (lf 134702591025301) (lf 134702591025301)) (node (lf 141302345490649) (lf 1099005860212703312) (lf 141302345490649) (lf 141302345490649)) (lf 85771571191836)) (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953575607) (lf 738668409583337486) (lf 12953575607) (lf 12953575607)) (lf 16577781927) (lf 11275624526)) (node (node (lf 253979) (lf 1071941932995690510) (lf 253979) (lf 253979)) (node (lf 59928820162573) (lf 17181098064) (lf 59928820162573) (lf 59928820162573)) (lf 135805928128694) (lf 1135019264605519939)) (node (node (lf 101166412513444) (lf 91269867372582) (lf 101166412513444) (lf 101166412513444)) (node (lf 119311441748167) (lf 140753863868464) (lf 119311441748167) (lf 119311441748167)) (lf 3424567) (lf 8264852999531353325596))) (node (node (node (lf 7158066364012550996100) (lf 1376334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653868811560468630) (lf 1130538759688732742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892547) (lf 1335440)) (node (node (lf 9961593105863866925062) (lf 16912449614) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 581699) (lf 1098969578476568614) (lf 581699) (lf 581699)) (lf 1941613) (lf 1135001675037114412)) (node (node (lf 999886538786652302) (lf 138001998053446) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1062970472097464460) (lf 7305793448880598712356) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104127525053) (lf 15033720928)) (node (node (lf 59926672416781) (lf 1130538757541249062) (lf 59926672416781) (lf 59926672416781)) (node (lf 679963) (lf 1099008063799459948) (lf 679963) (lf 679963)) (lf 3457357) (lf 8265006121918684200988))) (node (node (node (lf 122887) (lf 11677532206) (lf 122887) (lf 122887)) (node (lf 2056381) (lf 138004548747372) (lf 2056381) (lf 2056381)) (lf 7852564549) (lf 954870333855924252)) (node (node (lf 1187982) (lf 137998104920076) (lf 1187982) (lf 1187982)) (node (lf 954875284410613892) (lf 127553281785936) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407344877742) (lf 12080144436)) (node (node (lf 1368227) (lf 138001998069830) (lf 1368227) (lf 1368227)) (node (lf 1513254010252525640) (lf 1098979475289178150) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 3211529) (lf 95668787085358)) (node (node (lf 61026184060943) (lf 134150821412912) (lf 61026184060943) (lf 61026184060943)) (node (lf 1810525) (lf 1107993268392165444) (lf 1810525) (lf 1810525)) (lf 3440987) (lf 6641602572536254922782))) (node (node (node (lf 11476770955) (lf 138550545711156) (lf 11476770955) (lf 11476770955)) (node (lf 8389107757) (lf 1130538762238869612) (lf 8389107757) (lf 8389107757)) (lf 7986815079) (lf 918821190502998046)) (node (node (lf 810733704834072708) (lf 85222218645518) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4899528773) (lf 108861718052912) (lf 4899528773) (lf 4899528773)) (lf 7852433461) (lf 12885450816)) (node (node (lf 1368103) (lf 1130511269615927332) (lf 1368103) (lf 1368103)) (node (lf 119311307530437) (lf 134152767569968) (lf 119311307530437) (lf 119311307530437)) (lf 3326245) (lf 12080775220)) (node (node (lf 12282405043) (lf 138005219573878) (lf 12282405043) (lf 12282405043)) (node (lf 14832803997) (lf 1044953874094161990) (lf 14832803997) (lf 14832803997)) (lf 3195245) (lf 7896071241543333707806)))) (node (node (node (node (lf 1204357) (lf 918828893258481708) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759972) (lf 108862053679174) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140752589668572) (lf 1108016358136594512) (lf 140752589668572) (lf 140752589668572)) (lf 95668451541038)) (node (node (lf 112710479093893) (lf 1135023662652096584) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819292319) (lf 140747018207246) (lf 12819292319) (lf 12819292319)) (lf 1621353597059760200) (lf 810742501865848876)) (node (node (lf 1269899) (lf 10403102868) (lf 1269899) (lf 1269899)) (node (lf 100344827939109294114947084) (lf 1099005862494503016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 25233899636) (lf 116553870327875)) (node (node (lf 127555698237604) (lf 891803996086911014) (lf 127555698237604) (lf 127555698237604)) (node (lf 135804250415303) (lf 140750643200068) (lf 135804250415303) (lf 135804250415303)) (lf 3375425) (lf 783718704608559132))) (node (node (node (lf 565253) (lf 98967589650476) (lf 565253) (lf 565253)) (node (lf 106115288703145) (lf 16846094416) (lf 106115288703145) (lf 106115288703145)) (lf 1925283) (lf 92369916755996)) (node (node (lf 96216999387271) (lf 138552693194836) (lf 96216999387271) (lf 96216999387271)) (node (lf 1630403) (lf 17181081648) (lf 1630403) (lf 1630403)) (lf 15906726093) (lf 1008901984982138926)) (node (node (lf 253981) (lf 138004279754856) (lf 253981) (lf 253981)) (node (lf 44535523106831) (lf 118758262308900) (lf 44535523106831) (lf 44535523106831)) (lf 17249050849) (lf 16912449603)) (node (node (lf 103915460010125) (lf 138001863180336) (lf 103915460010125) (lf 103915460010125)) (node (lf 2056413) (lf 972886384317087812) (lf 2056413) (lf 2056413)) (lf 3211601) (lf 10469621788))) (node (node (node (lf 4764852231) (lf 138550143057966) (lf 4764852231) (lf 4764852231)) (node (lf 2056383) (lf 1130533264412213352) (lf 2056383) (lf 2056383)) (lf 16443580645) (lf 1134992876326379548)) (node (node (lf 12013707411) (lf 1130512367516958732) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 134154915315828) (lf 1630279) (lf 1630279)) (lf 17248919785) (lf 107215269199936)) (node (node (lf 10773348927599370608674) (lf 138004279771240) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14430150867) (lf 972886382303821862) (lf 14430150867) (lf 14430150867)) (lf 3391755) (lf 11275468878)) (node (node (lf 131403384971431) (lf 17181925424) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820749) (lf 140751985475652) (lf 6241820749) (lf 6241820749)) (lf 3408225) (lf 9297933719155262193694))) (node (node (node (lf 1155085) (lf 12214452278) (lf 1155085) (lf 1155085)) (node (lf 12953559197) (lf 140754334629998) (lf 12953559197) (lf 12953559197)) (lf 7449927751) (lf 1008913529518686238)) (node (node (lf 954862087519248516) (lf 85221681004558) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 57729796874309) (lf 135252279476342) (lf 57729796874309) (lf 57729796874309)) (lf 139104664461525) (lf 13086867528)) (node (node (lf 96218610196615) (lf 90170356006948) (lf 96218610196615) (lf 96218610196615)) (node (lf 134705007239381) (lf 107757508788272) (lf 134705007239381) (lf 134705007239381)) (lf 3309863) (lf 13691387980)) (node (node (lf 16308953267) (lf 1130512371275055172) (lf 16308953267) (lf 16308953267)) (node (lf 1826911) (lf 140751985492038) (lf 1826911) (lf 1826911)) (lf 3482023) (lf 10603790366)))) (node (node (node (node (lf 1204359) (lf 95668786495534) (lf 1204359) (lf 1204359)) (node (lf 101717107957911) (lf 1044943975603830854) (lf 101717107957911) (lf 101717107957911)) (node (lf 106994141370981130044981282) (lf 1108016364713328750) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 13087408200)) (node (node (lf 7526974222789667537028) (lf 13690847308) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 141300197744825) (lf 1153052356020912142) (lf 141300197744825) (lf 141300197744825)) (lf 1925227) (lf 878307491996762156)) (node (node (lf 846763051944411276) (lf 91269868191782) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 130305886871693) (lf 747687703466000420) (lf 130305886871693) (lf 130305886871693)) (lf 2056435) (lf 1008922877850550356)) (node (node (lf 15772000427) (lf 138003206160422) (lf 15772000427) (lf 15772000427)) (node (lf 8191327264458147414166) (lf 1098987173078532166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293509) (lf 95667980976156))) (node (node (node (lf 10000375941) (lf 11543314476) (lf 10000375941) (lf 10000375941)) (node (lf 105565532897448) (lf 138004547862608) (lf 105565532897448) (lf 105565532897448)) (lf 1876069) (lf 878307490923020316)) (node (node (lf 783705509597364358) (lf 698136016963354636) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 46734412161093) (lf 107762072289348) (lf 46734412161093) (lf 46734412161093)) (lf 15906676909) (lf 864790095440904244)) (node (node (lf 794655) (lf 138005219278966) (lf 794655) (lf 794655)) (node (lf 61028197523471) (lf 1098968476817162276) (lf 61028197523471) (lf 61028197523471)) (lf 141304157438144) (lf 92369581113374)) (node (node (lf 1062944631225090188) (lf 16844980272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2056415) (lf 9002902928456405270596) (lf 2056415) (lf 2056415)) (lf 3473749) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 954862082686779444) (lf 13355835527) (lf 13355835527)) (node (lf 2056363) (lf 140753058881640) (lf 2056363) (lf 2056363)) (lf 15906676933) (lf 13087506460)) (node (node (lf 7748434236364146507923) (lf 1130531059214909452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821735768159698950) (lf 140753327259756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17181802728) (lf 107215269249088)) (node (node (lf 99517413531813) (lf 17181925526) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430134419) (lf 9076870032243798425638) (lf 14430134419) (lf 14430134419)) (lf 3244303) (lf 864785696119324716)) (node (node (lf 1071961176664260774) (lf 12349300816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241755165) (lf 9076861041537218084932) (lf 6241755165) (lf 6241755165)) (lf 3162467) (lf 7822230222052832739358))) (node (node (node (lf 86321394720907) (lf 9298077853035035983936) (lf 86321394720907) (lf 86321394720907)) (node (lf 16980091061) (lf 828752500785184780) (lf 16980091061) (lf 16980091061)) (lf 16040927463) (lf 10940039198)) (node (node (lf 118208171532423) (lf 1130511268139532302) (lf 118208171532423) (lf 118208171532423)) (node (lf 5302231115) (lf 1062957274266173508) (lf 5302231115) (lf 5302231115)) (lf 1103514964915290292) (lf 1335368)) (node (node (lf 8486322024707362447522) (lf 1062939682415673380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134704738771093) (lf 14496170032) (lf 134704738771093) (lf 134704738771093)) (lf 3211569) (lf 14362476630)) (node (node (lf 11363716799950764785700) (lf 118760410144836) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6376054863) (lf 9076861042636729712710) (lf 6376054863) (lf 6376054863)) (lf 3187075) (lf 963857187447881758)))) (node (node (node (node (lf 1335435) (lf 918839888374759488) (lf 1335435) (lf 1335435)) (node (lf 135801968320663) (lf 1071965573368102982) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876163) (lf 9076870070726705397868) (lf 1876163) (lf 1876163)) (lf 116557896908867)) (node (node (lf 7527046286980976582788) (lf 138552156323916) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 140750441922748) (lf 90169886244900) (lf 140750441922748) (lf 140750441922748)) (lf 15906726091) (lf 94568939372588)) (node (node (lf 8117414155484147122316) (lf 16845832340) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 130306960629901) (lf 1044925280483147812) (lf 130306960629901) (lf 130306960629901)) (lf 14020088513050675347516) (lf 14362001475)) (node (node (lf 59926403964965) (lf 1130533259983028262) (lf 59926403964965) (lf 59926403964965)) (node (lf 15034163414) (lf 127555697705040) (lf 15034163414) (lf 15034163414)) (lf 3293511) (lf 100066027552796))) (node (node (node (lf 13221666949) (lf 11543363628) (lf 13221666949) (lf 13221666949)) (node (lf 1564861) (lf 138005219033168) (lf 1564861) (lf 1564861)) (lf 7047258149) (lf 918841536836894748)) (node (node (lf 9731948684) (lf 1130493675819008012) (lf 9731948684) (lf 9731948684)) (node (lf 97926681115943859833552900) (lf 1044943975134068806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9298226494919463764140) (lf 954862087988478004)) (node (node (lf 794689) (lf 16845553712) (lf 794689) (lf 794689)) (node (lf 53331750412365) (lf 1153055656032239652) (lf 53331750412365) (lf 53331750412365)) (lf 3449251) (lf 86871082909726)) (node (node (lf 26941189349415) (lf 129752774836272) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728667) (lf 1044942872669454404) (lf 1728667) (lf 1728667)) (lf 3424599) (lf 864783498035593246))) (node (node (node (lf 145140366753796) (lf 12080234548) (lf 145140366753796) (lf 145140366753796)) (node (lf 4362575917) (lf 1130537662727225452) (lf 4362575917) (lf 4362575917)) (lf 15369543845) (lf 878296495940796446)) (node (node (lf 99516339626117) (lf 1130534357749841932) (lf 99516339626117) (lf 99516339626117)) (node (lf 1035945575395639430) (lf 90170020200484) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9224480056519836713138) (lf 1135012670153392192)) (node (node (lf 6641602578041397330052) (lf 137999715532836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1531274456545771588) (lf 108863999754288) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3178789) (lf 95667175931950)) (node (node (lf 35737416622125) (lf 130854233006190) (lf 35737416622125) (lf 35737416622125)) (node (lf 16980386013) (lf 1071965570347958342) (lf 16980386013) (lf 16980386013)) (lf 3178857) (lf 100066161770526))) (node (node (node (lf 112710479093899) (lf 9298113881832055013440) (lf 112710479093899) (lf 112710479093899)) (node (lf 1564735) (lf 1062950676525318156) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 95668787241006)) (node (node (lf 963870386419851410) (lf 137998239399950) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1679437) (lf 140750777139270) (lf 1679437) (lf 1679437)) (lf 65428660084791) (lf 954875276826345539)) (node (node (lf 101716168335525) (lf 1130537657895387172) (lf 101716168335525) (lf 101716168335525)) (node (lf 9003002017000365523092) (lf 1108015258624950320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391797) (lf 6641539521041959993372)) (node (node (lf 103916265447589) (lf 1062957274601717828) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101321375) (lf 129756868477008) (lf 15101321375) (lf 15101321375)) (lf 3416479) (lf 9298122870339612098590))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810742502201393196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915996881045) (lf 1130538759554515012) (lf 103915996881045) (lf 103915996881045)) (node (lf 141302345474265) (lf 1108013059601662032) (lf 141302345474265) (lf 141302345474265)) (lf 89620802043934)) (node (node (lf 112710479126669) (lf 138551351017536) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953575599) (lf 9076545759876487626766) (lf 12953575599) (lf 12953575599)) (lf 15503777959) (lf 123156577935456)) (node (node (lf 1286299) (lf 1130534357884059662) (lf 1286299) (lf 1286299)) (node (lf 59928551661581) (lf 135254426959990) (lf 59928551661581) (lf 59928551661581)) (lf 1112522164304265398) (lf 1135019269370642508)) (node (node (lf 1044936279962468516) (lf 138001058676774) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311441748119) (lf 891820490707484740) (lf 119311441748119) (lf 119311441748119)) (lf 3359035) (lf 9297870667660967264284))) (node (node (node (lf 1089541) (lf 15033761888) (lf 1089541) (lf 1089541)) (node (lf 106115288719541) (lf 140750777180230) (lf 106115288719541) (lf 106115288719541)) (lf 1892515) (lf 1179715)) (node (node (lf 87420906365067) (lf 117661971955796) (lf 87420906365067) (lf 87420906365067)) (node (lf 614467) (lf 12349243440) (lf 614467) (lf 614467)) (lf 68726792233005) (lf 11544059948)) (node (node (lf 999903581552459926) (lf 10403086416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8707854107422429315212) (lf 882795692287361060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445872513900345000124) (lf 15033172035)) (node (node (lf 59926403915789) (lf 140754334040102) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608356753915930) (lf 1108015263054217324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408207) (lf 105563585773596))) (node (node (node (lf 319495) (lf 11677581358) (lf 319495) (lf 319495)) (node (lf 1564851) (lf 138004682965102) (lf 1564851) (lf 1564851)) (lf 7852564517) (lf 1008895937198424092)) (node (node (lf 1187980) (lf 101165472776204) (lf 1187980) (lf 1187980)) (node (lf 1026932878448541828) (lf 129752305074256) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040960233) (lf 1008906383028650038)) (node (node (lf 1400995) (lf 10403102800) (lf 1400995) (lf 1400995)) (node (lf 1513262256791076936) (lf 7305793449980110340134) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3227913) (lf 98967321968692)) (node (node (lf 25841409253391) (lf 138005084799024) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510321749) (lf 140750642348100) (lf 6510321749) (lf 6510321749)) (lf 3473755) (lf 7084324430306089467934))) (node (node (node (lf 13624254603) (lf 105565330604086) (lf 13624254603) (lf 13624254603)) (node (lf 8389107741) (lf 1099009161364930670) (lf 8389107741) (lf 8389107741)) (lf 7047274567) (lf 918841536971112478)) (node (node (lf 954848892909928580) (lf 738675560569667598) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57729796874311) (lf 10066985008) (lf 57729796874311) (lf 57729796874311)) (lf 68727329169461) (lf 13087801408)) (node (node (lf 10847144907794593103878) (lf 891802896575283236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 134704738771155) (lf 135252279214128) (lf 134704738771155) (lf 134704738771155)) (lf 3162407) (lf 12214992950)) (node (node (lf 12148170899) (lf 17181376667) (lf 12148170899) (lf 12148170899)) (node (lf 16980353229) (lf 1062968272603676742) (lf 16980353229) (lf 16980353229)) (lf 3244397) (lf 8265006123018195828766)))) (node (node (node (node (lf 1335429) (lf 94569274916908) (lf 1335429) (lf 1335429)) (node (lf 9002857884217955877012) (lf 138001997496390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140752589668568) (lf 140753863868496) (lf 140752589668568) (lf 140752589668568)) (lf 98966986424372)) (node (node (lf 112711552835717) (lf 14362001480) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226783) (lf 1107963581578215438) (lf 12819226783) (lf 12819226783)) (lf 15638257833) (lf 819749701120606252)) (node (node (lf 1286173) (lf 16845553812) (lf 1286173) (lf 1286173)) (node (lf 100344827939107644646129676) (lf 1108015260772515948) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 25233883240) (lf 138551552344142)) (node (node (lf 3154485291) (lf 1130512369261789222) (lf 3154485291) (lf 3154485291)) (node (lf 119311441649815) (lf 108863999836230) (lf 119311441649815) (lf 119311441649815)) (lf 3408193) (lf 864783497901375516))) (node (node (node (lf 2483134469) (lf 105564659515436) (lf 2483134469) (lf 2483134469)) (node (lf 864792845495992488) (lf 127553751547984) (lf 864792845495992488) (lf 864792845495992488)) (lf 1990851) (lf 774708756574732316)) (node (node (lf 96217938927759) (lf 123159664394326) (lf 96217938927759) (lf 96217938927759)) (node (lf 1663171) (lf 12349243472) (lf 1663171) (lf 1663171)) (lf 15906726061) (lf 11678277678)) (node (node (lf 4362330141) (lf 129752775164012) (lf 4362330141) (lf 4362330141)) (node (lf 61028331806735) (lf 1044925280483409956) (lf 61028331806735) (lf 61028331806735)) (lf 17249050817) (lf 16913031292)) (node (node (lf 130303739076749) (lf 108862053597232) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810587) (lf 8560181070686570725444) (lf 1810587) (lf 1810587)) (lf 3244369) (lf 9298113862040845713436))) (node (node (node (lf 4765048839) (lf 7822284277342989189172) (lf 4765048839) (lf 4765048839)) (node (lf 1466539) (lf 1071984265065775208) (lf 1466539) (lf 1466539)) (lf 15638241477) (lf 1135014318951071772)) (node (node (lf 14161191059) (lf 85221547048972) (lf 14161191059) (lf 14161191059)) (node (lf 47834058006599) (lf 140753058824296) (lf 47834058006599) (lf 47834058006599)) (lf 15973843176) (lf 918839888039215168)) (node (node (lf 10773348923200854310916) (lf 129752775180396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16309199059) (lf 118758396526630) (lf 16309199059) (lf 16309199059)) (lf 3195149) (lf 116559508013140)) (node (node (lf 131404458746023) (lf 138001864130628) (lf 131404458746023) (lf 131404458746023)) (node (lf 8389369941) (lf 8707908145663846449220) (lf 8389369941) (lf 8389369941)) (lf 3440993) (lf 94568603549726))) (node (node (node (lf 42334217805837) (lf 123157516910646) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980123837) (lf 1130538762775740532) (lf 16980123837) (lf 16980123837)) (lf 7449927719) (lf 1134996726899245086)) (node (node (lf 100615985488019) (lf 137998239137806) (lf 100615985488019) (lf 100615985488019)) (node (lf 5436416069) (lf 17181376662) (lf 5436416069) (lf 5436416069)) (lf 1135041812513980628) (lf 123158389325896)) (node (node (lf 127005338443943) (lf 138003206144036) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510599237781) (lf 1098986069003108400) (lf 121510599237781) (lf 121510599237781)) (lf 3326247) (lf 1179726)) (node (node (lf 16308920467) (lf 107762542051396) (lf 16308920467) (lf 16308920467)) (node (lf 6510338135) (lf 8707908146763358076998) (lf 6510338135) (lf 6510338135)) (lf 3252619) (lf 7822338308443889827870)))) (node (node (node (node (lf 1335431) (lf 95668786544686) (lf 1335431) (lf 1335431)) (node (lf 101717107859607) (lf 1130531063107223622) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 140753864687732) (lf 1892581) (lf 1892581)) (lf 112163273441356)) (node (node (lf 7527046280383705464964) (lf 116561923440716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 141300197728441) (lf 12349259924) (lf 141300197728441) (lf 141300197728441)) (lf 7449976939) (lf 107213927022636)) (node (node (lf 990878240020267148) (lf 137999850569766) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130306960629957) (lf 891802890870849572) (lf 130306960629957) (lf 130306960629957)) (lf 2056427) (lf 1135023665269669972)) (node (node (lf 11745452171) (lf 1044926383417786406) (lf 11745452171) (lf 11745452171)) (node (lf 123709622509781) (lf 1107994372333289542) (lf 123709622509781) (lf 123709622509781)) (lf 3342661) (lf 7822230220953321111580))) (node (node (node (lf 11074117765) (lf 7822338316140471222316) (lf 11074117765) (lf 11074117765)) (node (lf 105565532881064) (lf 130852286480464) (lf 105565532881064) (lf 105565532881064)) (lf 7315726437) (lf 85766739353628)) (node (node (lf 783713206245908618) (lf 85222084411404) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 97926681115943860034904130) (lf 1044942875622441028) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16980484301) (lf 864790088998453300)) (node (node (lf 6510092319) (lf 90170356580388) (lf 6510092319) (lf 6510092319)) (node (lf 100948774286038799349235726) (lf 1107975676206120996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3187075) (lf 774706006990356510)) (node (node (lf 1062952877763674252) (lf 16846094384) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1826971) (lf 9076689904751377694788) (lf 1826971) (lf 1826971)) (lf 3490133) (lf 774711505488019486))) (node (node (node (lf 11208417415) (lf 1135006070465953844) (lf 11208417415) (lf 11208417415)) (node (lf 2056347) (lf 140754334580840) (lf 2056347) (lf 2056347)) (lf 15906676901) (lf 92369916772382)) (node (node (lf 99516339626131) (lf 1062934733606715404) (lf 99516339626131) (lf 99516339626131)) (node (lf 126458200121538) (lf 140753461477486) (lf 126458200121538) (lf 126458200121538)) (lf 1990771) (lf 954868679756505152)) (node (node (lf 95119098552453) (lf 747687708499165220) (lf 95119098552453) (lf 95119098552453)) (node (lf 8929188018558074372242) (lf 1153052357631524902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3375389) (lf 94567664255020)) (node (node (lf 1071952929991475342) (lf 16845832272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8389369885) (lf 118760544010310) (lf 8389369885) (lf 8389369885)) (lf 3195235) (lf 7896017198347805163550))) (node (node (node (lf 95117487743115) (lf 112163071557696) (lf 95117487743115) (lf 95117487743115)) (node (lf 12684992669) (lf 8707601870102859120652) (lf 12684992669) (lf 12684992669)) (lf 16577798375) (lf 10603749406)) (node (node (lf 118209782210711) (lf 891797947900542990) (lf 118209782210711) (lf 118209782210711)) (node (lf 15772262603) (lf 1098986071285203012) (lf 15772262603) (lf 15772262603)) (lf 1135041811574325428) (lf 589891)) (node (node (lf 8486285992611741450374) (lf 1130533259848810532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134704470204565) (lf 134148203872304) (lf 134704470204565) (lf 134704470204565)) (lf 3244337) (lf 15033565280)) (node (node (lf 1387172460931489842) (lf 138003206406212) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 6376054815) (lf 1153055658313941062) (lf 6376054815) (lf 6376054815)) (lf 3219847) (lf 10603839518)))) (node (node (node (node (lf 1597579) (lf 112161460944968) (lf 1597579) (lf 1597579)) (node (lf 7010591510958326464662) (lf 1130534361642156102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876131) (lf 9076897092324469669996) (lf 1876131) (lf 1876131)) (lf 123156242235488)) (node (node (lf 1171471) (lf 14227767374) (lf 1171471) (lf 1171471)) (node (lf 140750441922744) (lf 1062939681945911332) (lf 140750441922744) (lf 140750441922744)) (lf 15906726059) (lf 107213927071788)) (node (node (lf 10551960982613777399822) (lf 107762542608452) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1062970472097464516) (lf 1098968476816900132) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 14020088513050675216444) (lf 14362894422)) (node (node (lf 33538393350181) (lf 1071947981182058534) (lf 33538393350181) (lf 33538393350181)) (node (lf 15034163412) (lf 135252279214160) (lf 15034163412) (lf 15034163412)) (lf 3342663) (lf 7527136358968959959068))) (node (node (node (lf 13221798021) (lf 116559775957036) (lf 13221798021) (lf 13221798021)) (node (lf 1548467) (lf 17181925456) (lf 1548467) (lf 1548467)) (lf 7852630117) (lf 85767142006812)) (node (node (lf 9731948684) (lf 747682759690207244) (lf 9731948684) (lf 9731948684)) (node (lf 125908377247941) (lf 1062958373643583558) (lf 125908377247941) (lf 125908377247941)) (lf 1957999) (lf 1008905283517022260)) (node (node (lf 303139) (lf 107762542624836) (lf 303139) (lf 303139)) (node (lf 53331750412361) (lf 101166210220070) (lf 53331750412361) (lf 53331750412361)) (lf 3482023) (lf 1134993977180651550)) (node (node (lf 34637904994343) (lf 138004547862576) (lf 34637904994343) (lf 34637904994343)) (node (lf 2056395) (lf 1062957271447371844) (lf 2056395) (lf 2056395)) (lf 3473751) (lf 92369580572702))) (node (node (node (lf 1006739467) (lf 8265096207105371308084) (lf 1006739467) (lf 1006739467)) (node (lf 8389140541) (lf 1108015258624950299) (lf 8389140541) (lf 8389140541)) (lf 9003074085041038983332) (lf 810737553727979550)) (node (node (lf 117108525670533) (lf 1130537656284774412) (lf 117108525670533) (lf 117108525670533)) (node (lf 1035945575395639430) (lf 101166076837924) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2007157) (lf 1135012667535679552)) (node (node (lf 8412490009117514285188) (lf 101166076878884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1531287651155091538) (lf 12348686384) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3195173) (lf 11678122030)) (node (node (lf 167129056133164) (lf 138004682702958) (lf 167129056133164) (lf 167129056133164)) (node (lf 15101304989) (lf 1098987168514834502) (lf 15101304989) (lf 15101304989)) (lf 3211625) (lf 7527136360068471586846))) (node (node (node (lf 86321394720901) (lf 116561118134336) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362592303) (lf 140749837533196) (lf 4362592303) (lf 4362592303)) (lf 16040911047) (lf 98967322124340)) (node (node (lf 963870385950048390) (lf 1044920335231418382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 59928551710789) (lf 129752439291984) (lf 59928551710789) (lf 59928551710789)) (lf 135805995245751) (lf 954875284275494988)) (node (node (lf 128104447402149) (lf 1130538757407031332) (lf 128104447402149) (lf 128104447402149)) (node (lf 1761367) (lf 140753326932016) (lf 1761367) (lf 1761367)) (lf 3424565) (lf 7084261378811794538524)) (node (node (lf 103916265447573) (lf 1130533261996294212) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038111) (lf 130856380121168) (lf 14967038111) (lf 14967038111)) (lf 3441021) (lf 117658348077086))))) (node (node (node (node (node (lf 1106053) (lf 864785697729937452) (lf 1106053) (lf 1106053)) (node (lf 134702322458773) (lf 140750642962500) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709958095064) (lf 1108015258624950352) (lf 123709958095064) (lf 123709958095064)) (lf 86871082819614)) (node (node (lf 112711552868493) (lf 13690830920) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953575583) (lf 1153012773601722382) (lf 12953575583) (lf 12953575583)) (lf 9076870068535266164902) (lf 138549740724348)) (node (node (lf 1302683) (lf 1130538755930636302) (lf 1302683) (lf 1302683)) (node (lf 100344827939109294114947140) (lf 17181638806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 135805122822326) (lf 13690830915)) (node (node (lf 127554691580068) (lf 882796796832153638) (lf 127554691580068) (lf 127554691580068)) (node (lf 122610110881991) (lf 107764488208452) (lf 122610110881991) (lf 122610110881991)) (lf 3440955) (lf 86871887822876))) (node (node (node (lf 106501) (lf 16912810108) (lf 106501) (lf 106501)) (node (lf 101717107974313) (lf 140754334302278) (lf 101717107974313) (lf 101717107974313)) (lf 1990891) (lf 1597584)) (node (node (lf 96216999387275) (lf 9298167936022699835476) (lf 96216999387275) (lf 96216999387275)) (node (lf 680003) (lf 129752305074224) (lf 680003) (lf 680003)) (lf 13429720636300764741676) (lf 11543273516)) (node (node (lf 999903581552459918) (lf 16845537360) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1062970472097415308) (lf 891802891542118436) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 9445872513899808129212) (lf 15033983072)) (node (node (lf 90673421238059478307651596) (lf 16845832240) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1827037) (lf 1099009163311087726) (lf 1827037) (lf 1827037)) (lf 3457359) (lf 10469572636))) (node (node (node (lf 581639) (lf 117659421818926) (lf 581639) (lf 581639)) (node (lf 1564843) (lf 17181925592) (lf 1564843) (lf 1564843)) (lf 6778560549) (lf 1008913529384468508)) (node (node (lf 1204243) (lf 882790748511567884) (lf 1204243) (lf 1204243)) (node (lf 1026937276495052932) (lf 130851816718416) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17248936173) (lf 12215148598)) (node (node (lf 1466531) (lf 16845553744) (lf 1466531) (lf 1466531)) (node (lf 1513262256791060552) (lf 882796791798988838) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3293449) (lf 105564391735360)) (node (node (lf 34637770711055) (lf 138005219033136) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510321741) (lf 1044953873959944260) (lf 6510321741) (lf 6510321741)) (lf 3318163) (lf 7527046288075924013086))) (node (node (node (lf 13624270987) (lf 12214403126) (lf 13624270987) (lf 13624270987)) (node (lf 12953559221) (lf 1130537662861443182) (lf 12953559221) (lf 12953559221)) (lf 7047274535) (lf 107212987547678)) (node (node (lf 954862087519248530) (lf 1130493675953225742) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 5436416071) (lf 130851950936112) (lf 5436416071) (lf 5436416071)) (lf 139104664576213) (lf 112161125400648)) (node (node (lf 10847144912192639614982) (lf 1130512369127571492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311307530389) (lf 17181376560) (lf 119311307530389) (lf 119311307530389)) (lf 3211559) (lf 12886081600)) (node (node (lf 16308936883) (lf 17181925560) (lf 16308936883) (lf 16308936883)) (node (lf 14832738461) (lf 1071975471858434118) (lf 14832738461) (lf 14832738461)) (lf 3309933) (lf 9298023791147809767454)))) (node (node (node (node (lf 1597573) (lf 963864889532268588) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 118760544624710) (lf 1499191) (lf 1499191)) (node (lf 140752589652184) (lf 1062977069904658536) (lf 140752589652184) (lf 140752589652184)) (lf 105564056191040)) (node (node (lf 112711552966797) (lf 15033172040) (lf 112711552966797) (lf 112711552966797)) (node (lf 1581121) (lf 9076861011850404134926) (lf 1581121) (lf 1581121)) (lf 15638241449) (lf 864785697394393132)) (node (node (lf 10478164998020038606860) (lf 90170356564004) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 130305886871749) (lf 1108019658819027060) (lf 130305886871749) (lf 130305886871749)) (lf 1024123) (lf 639043)) (node (node (lf 11745468587) (lf 91269867634726) (lf 11745468587) (lf 11745468587)) (node (lf 135804250415255) (lf 118760544862278) (lf 135804250415255) (lf 135804250415255)) (lf 3195205) (lf 11275567132))) (node (node (node (lf 4630618117) (lf 918828887084433452) (lf 4630618117) (lf 4630618117)) (node (lf 105565532897460) (lf 138004279394384) (lf 105565532897460) (lf 105565532897460)) (lf 1990819) (lf 878296495806578716)) (node (node (lf 96217938911371) (lf 138552827412566) (lf 96217938911371) (lf 96217938911371)) (node (lf 1728707) (lf 129754721321068) (lf 1728707) (lf 1728707)) (lf 16980484325) (lf 11677491246)) (node (node (lf 6509813789) (lf 130852286791790) (lf 6509813789) (lf 6509813789)) (node (lf 61028197556295) (lf 1062939679261327396) (lf 61028197556295) (lf 61028197556295)) (lf 141304224555201) (lf 774704907478728732)) (node (node (lf 846771849111306380) (lf 138001997414448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1827027) (lf 8707755023276515573828) (lf 1827027) (lf 1827027)) (lf 3391829) (lf 117658213859356))) (node (node (node (lf 10134610055) (lf 9298023803242437673012) (lf 10134610055) (lf 10134610055)) (node (lf 2056371) (lf 1130534363923857512) (lf 2056371) (lf 2056371)) (lf 15638241445) (lf 10940022812)) (node (node (lf 12013723795) (lf 137998105182220) (lf 12013723795) (lf 12013723795)) (node (lf 98531217785703672605851654) (lf 1099008061383540844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17181819116) (lf 918839882200670272)) (node (node (lf 10773348927598900822020) (lf 138004682424430) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295916691) (lf 1108004266729979942) (lf 14295916691) (lf 14295916691)) (lf 3244301) (lf 138549740568700)) (node (node (lf 131403384938639) (lf 108864000450630) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820701) (lf 9076843027138708570180) (lf 6241820701) (lf 6241820701)) (lf 3490145) (lf 95668115193886))) (node (node (node (lf 9887797112474035109892) (lf 138550679928886) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12685058221) (lf 1062930885316018188) (lf 12685058221) (lf 12685058221)) (lf 7986798631) (lf 1134993975838007326)) (node (node (lf 118208171532435) (lf 101165472792590) (lf 118208171532435) (lf 118208171532435)) (node (lf 7047028805) (lf 891820488425783364) (lf 7047028805) (lf 7047028805)) (lf 1135041812513980596) (lf 138549404860488)) (node (node (lf 100616656707719) (lf 1044925283906158628) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704738771141) (lf 108857020432432) (lf 134704738771141) (lf 134704738771141)) (lf 3375405) (lf 1135023663994601556)) (node (node (lf 8929043885775664726162) (lf 138001863278660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510338127) (lf 9003056051943247773766) (lf 6510338127) (lf 6510338127)) (lf 3424633) (lf 7896125284738862252062)))) (node (node (node (node (lf 1597575) (lf 963865989043896366) (lf 1597575) (lf 1597575)) (node (lf 135802102669479) (lf 1062958374113345606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 140753998905462) (lf 1925349) (lf 1925349)) (lf 13087408206)) (node (node (lf 7527046286980976582794) (lf 117661435084876) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106115624304824) (lf 134150486130804) (lf 106115624304824) (lf 106115624304824)) (lf 7315742795) (lf 918828892922937388)) (node (node (lf 990895282651873428) (lf 10403086384) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 121509793800333) (lf 90165322580004) (lf 121509793800333) (lf 121509793800333)) (lf 2072701) (lf 14228414548)) (node (node (lf 8633859947400709554314) (lf 1130531060959739942) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123159866687700) (lf 140750777417798) (lf 123159866687700) (lf 123159866687700)) (lf 3162439) (lf 9297969746852769595420))) (node (node (node (lf 13221601413) (lf 9298077842039919706156) (lf 13221601413) (lf 13221601413)) (node (lf 499739) (lf 138004682096720) (lf 499739) (lf 499739)) (lf 7852597349) (lf 107212853280796)) (node (node (lf 783713206245908614) (lf 85222218629132) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97926681079912863791333380) (lf 140750642905156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16980484269) (lf 98966985834548)) (node (node (lf 532509) (lf 137999716368420) (lf 532509) (lf 532509)) (node (lf 100949364644900102929465358) (lf 140748494864420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3195139) (lf 864777999537930270)) (node (node (lf 1062952877763625100) (lf 127553751547952) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728715) (lf 1153030369411907652) (lf 1728715) (lf 1728715)) (lf 3359063) (lf 783718704742776862))) (node (node (node (lf 13355901063) (lf 12080185396) (lf 13355901063) (lf 13355901063)) (node (lf 9224227824150015983770) (lf 1071986464089030764) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443547845) (lf 774708756708950046)) (node (node (lf 117108525670547) (lf 1130533258238197772) (lf 117108525670547) (lf 117108525670547)) (node (lf 117661100425350) (lf 140753864130676) (lf 117661100425350) (lf 117661100425350)) (lf 7986913395) (lf 1008911880586788928)) (node (node (lf 99517145063557) (lf 1130494776941264932) (lf 99517145063557) (lf 99517145063557)) (node (lf 1744981) (lf 1153055656166457382) (lf 1744981) (lf 1744981)) (lf 3490077) (lf 918828891647868972)) (node (node (lf 1071961176664260750) (lf 16846094520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101305045) (lf 1044943972181082182) (lf 15101305045) (lf 15101305045)) (lf 3228003) (lf 9297969747952281223198))) (node (node (node (lf 112709673787531) (lf 12885540928) (lf 112709673787531) (lf 112709673787531)) (node (lf 16980091053) (lf 9002749775282748817420) (lf 16980091053) (lf 16980091053)) (lf 15638257863) (lf 13087522846)) (node (node (lf 819742003734659206) (lf 1130512367651176462) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13758980235) (lf 108861718134854) (lf 13758980235) (lf 13758980235)) (lf 2023543) (lf 1597512)) (node (node (lf 8486322021408760414342) (lf 1071946881670430756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8117540287063797563540) (lf 17181638704) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3309873) (lf 16912613500)) (node (node (lf 101716973740197) (lf 1044942876092203076) (lf 101716973740197) (lf 101716973740197)) (node (lf 6375989279) (lf 1153056757825585222) (lf 6375989279) (lf 6375989279)) (lf 3375485) (lf 9298113863140357341214)))) (node (node (node (node (lf 1335443) (lf 138549740404808) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651925158) (lf 1098987171132375110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 1153056760375722092) (lf 1925351) (lf 1925351)) (lf 138549405024380)) (node (node (lf 25840603750411) (lf 14362001486) (lf 25840603750411) (lf 25840603750411)) (node (lf 140750441906360) (lf 1098968478964940836) (lf 140750441906360) (lf 140750441906360)) (lf 16040943819) (lf 1008900885470511148)) (node (node (lf 105014031999119) (lf 138001863835716) (lf 105014031999119) (lf 105014031999119)) (node (lf 990904631520952460) (lf 101166076264484) (lf 990904631520952460) (lf 990904631520952460)) (lf 14020088513050138345532) (lf 1135030262339436640)) (node (node (lf 26941055082509) (lf 1130534359494672422) (lf 26941055082509) (lf 26941055082509)) (node (lf 761939) (lf 17181376592) (lf 761939) (lf 761939)) (lf 3391821) (lf 7822284264148849655836))) (node (node (node (lf 882795696851353733) (lf 117659287601196) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1548459) (lf 138004280311912) (lf 1548459) (lf 1548459)) (lf 7315693637) (lf 107212853329948)) (node (node (lf 9731948684) (lf 1130494775330652172) (lf 9731948684) (lf 9731948684)) (node (lf 117111747289221) (lf 1098987170662613062) (lf 117111747289221) (lf 117111747289221)) (lf 16040943791) (lf 1135006073083625524)) (node (node (lf 319523) (lf 138001863852100) (lf 319523) (lf 319523)) (node (lf 53331750395977) (lf 1098969576328527910) (lf 53331750395977) (lf 53331750395977)) (lf 3514795) (lf 10604380190)) (node (node (lf 26941189316623) (lf 130852286480432) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663131) (lf 1071964470836330564) (lf 1663131) (lf 1663131)) (lf 3359067) (lf 1134999475678314526))) (node (node (node (lf 80396297311661228071944203) (lf 9298167918430513791028) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4094074925) (lf 1108015261108060268) (lf 4094074925) (lf 4094074925)) (lf 1892455) (lf 864777994370547742)) (node (node (lf 117110136348821) (lf 1130538755796418572) (lf 117110136348821) (lf 117110136348821)) (node (lf 44535120453701) (lf 90170020462628) (lf 44535120453701) (lf 44535120453701)) (lf 8389566549) (lf 1135014321366990912)) (node (node (lf 8412526037914533249156) (lf 138001058660388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1531287650685304900) (lf 14497022000) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3227941) (lf 954862086713409588)) (node (node (lf 167130062790700) (lf 134152767569947) (lf 167130062790700) (lf 167130062790700)) (node (lf 14832804045) (lf 1107994367903793222) (lf 14832804045) (lf 14832804045)) (lf 3309929) (lf 864777995108745246))) (node (node (node (lf 95117487743109) (lf 8265105220901695832128) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228309039) (lf 9003074034455920082956) (lf 4228309039) (lf 4228309039)) (lf 16040911015) (lf 11275624520)) (node (node (lf 963870386419851398) (lf 1130531059349127182) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 59928820162629) (lf 134150485868624) (lf 59928820162629) (lf 59928820162629)) (lf 135805928259798) (lf 1008918477656555596)) (node (node (lf 128105521160359) (lf 140748495478820) (lf 128105521160359) (lf 128105521160359)) (node (lf 1540282755446358086) (lf 1108016358136594480) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3506485) (lf 7526983236581629083676)) (node (node (lf 101716973625493) (lf 1071964473856475204) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 135254426697808) (lf 1843297) (lf 1843297)) (lf 3506557) (lf 123155906297886))))) (node (node (node (node (node (lf 1138821) (lf 94569274867756) (lf 1138821) (lf 1138821)) (node (lf 6936804533563976614036) (lf 140754334285892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1153045214564942040) (lf 140753326932048) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 94568939913260)) (node (node (lf 95118293049477) (lf 639048) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819292335) (lf 1107963581577953294) (lf 12819292335) (lf 12819292335)) (lf 1908841) (lf 1376419)) (node (node (lf 1269907) (lf 140747891392526) (lf 1269907) (lf 1269907)) (node (lf 100344237589254090412032012) (lf 1062977065475473512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986913385) (lf 13691805772)) (node (node (lf 127555698237606) (lf 1130511269750145062) (lf 127555698237606) (lf 127555698237606)) (node (lf 122610110881943) (lf 1098986073566904388) (lf 122610110881943) (lf 122610110881943)) (lf 3350935) (lf 774711505353801756))) (node (node (node (lf 303109) (lf 7527055302971760164908) (lf 303109) (lf 303109)) (node (lf 106115288719529) (lf 14496784464) (lf 106115288719529) (lf 106115288719529)) (lf 1925315) (lf 878288799225069596)) (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (node (lf 1614019) (lf 134150351650864) (lf 1614019) (lf 1614019)) (lf 16980484331) (lf 13087637548)) (node (node (lf 8191210140077751713934) (lf 127553751908456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 61028331806791) (lf 972886382169604132) (lf 61028331806791) (lf 61028331806791)) (lf 9335178535360133824700) (lf 16912769148)) (node (node (lf 130303739125901) (lf 107762541953072) (lf 130303739125901) (lf 130303739125901)) (node (lf 1810635) (lf 891820483728162884) (lf 1810635) (lf 1810635)) (lf 3178833) (lf 112160655638556))) (node (node (node (lf 2617368583) (lf 123156980039726) (lf 2617368583) (lf 2617368583)) (node (lf 1564827) (lf 1062977065811017832) (lf 1564827) (lf 1564827)) (lf 15906709733) (lf 1134996726765027356)) (node (node (lf 10134659219) (lf 891797947766325260) (lf 10134659219) (lf 10134659219)) (node (lf 8412670172895966150788) (lf 17181081680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17248936169) (lf 13087719478)) (node (node (lf 1351717) (lf 127553751924840) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 891803991053746214) (lf 5839167571) (lf 5839167571)) (lf 3326217) (lf 112161461502028)) (node (node (lf 61026049777679) (lf 17181138992) (lf 61026049777679) (lf 61026049777679)) (node (lf 8389402717) (lf 1108004268743245892) (lf 8389402717) (lf 8389402717)) (lf 3375457) (lf 7895981169550786134046))) (node (node (node (lf 7453250302387237781643) (lf 112162400469046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953559213) (lf 1130538762373087342) (lf 12953559213) (lf 12953559213)) (lf 7986864231) (lf 954849988058832926)) (node (node (lf 954862087049461892) (lf 747682759824424974) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7047028807) (lf 129754721337452) (lf 7047028807) (lf 7047028807)) (lf 134706483601589) (lf 112163272884296)) (node (node (lf 100617059377319) (lf 90165322481691) (lf 100617059377319) (lf 100617059377319)) (node (lf 117112149942421) (lf 891820483057057840) (lf 117112149942421) (lf 117112149942421)) (lf 3227943) (lf 1179720)) (node (node (lf 12282388627) (lf 891820488761327684) (lf 12282388627) (lf 12282388627)) (node (lf 16980353181) (lf 1108004268877463622) (lf 16980353181) (lf 16980353181)) (lf 3342701) (lf 105563719991326)))) (node (node (node (node (lf 1138823) (lf 11544100908) (lf 1138823) (lf 1138823)) (node (lf 1396180759832092722) (lf 138003206422598) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 843877) (lf 1108015265201700972) (lf 843877) (lf 843877)) (lf 105562780491840)) (node (node (lf 6346382602072256233604) (lf 16912449608) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1441187619047702576) (lf 9076870019049658892302) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 128108541542568) (lf 864785690951942188)) (node (node (lf 103914386137229) (lf 137999716352036) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713566560397) (lf 140753998364790) (lf 112713566560397) (lf 112713566560397)) (lf 2072827) (lf 1597518)) (node (node (lf 11611234443) (lf 137999850012710) (lf 11611234443) (lf 11611234443)) (node (lf 9076798002144061571270) (lf 1044943977549987910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227973) (lf 94568469331996))) (node (node (node (lf 4630814725) (lf 94563235069996) (lf 4630814725) (lf 4630814725)) (node (lf 101717040857256) (lf 129752774836304) (lf 101717040857256) (lf 101717040857256)) (lf 8929278100447367282850) (lf 810737553593761820)) (node (node (lf 96217938911367) (lf 138553498501216) (lf 96217938911367) (lf 96217938911367)) (node (lf 1613893) (lf 891820488291565636) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 13087653934)) (node (node (lf 532511) (lf 138004682408046) (lf 532511) (lf 532511)) (node (lf 61029271330887) (lf 1071946878650286116) (lf 61029271330887) (lf 61029271330887)) (lf 17248821441) (lf 10470162460)) (node (node (lf 1062952877763674276) (lf 10402529328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1827019) (lf 8781541999571487998020) (lf 1827019) (lf 1827019)) (lf 3424597) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (node (lf 1400987) (lf 1130538761970434152) (lf 1400987) (lf 1400987)) (lf 16443613413) (lf 10469531676)) (node (node (lf 14161207443) (lf 1044920335097200652) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821732469624815622) (lf 1108015260638298220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17181819112) (lf 918841539252813888)) (node (node (lf 88255274414894044026257412) (lf 138005219295350) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16309215443) (lf 9076861025044543668262) (lf 16309215443) (lf 16309215443)) (lf 3162383) (lf 1376400)) (node (node (lf 855780147877691534) (lf 138001998348358) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8389369933) (lf 1153049061109858372) (lf 8389369933) (lf 8389369933)) (lf 3514795) (lf 7084360459103108497438))) (node (node (node (lf 9887797121270128132100) (lf 12885491776) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12685058205) (lf 140747421614092) (lf 12685058205) (lf 12685058205)) (lf 6912794663) (lf 1135014319085289502)) (node (node (lf 100615985488007) (lf 882790748645785614) (lf 100615985488007) (lf 100615985488007)) (node (lf 7047094345) (lf 107762206507076) (lf 7047094345) (lf 7047094345)) (lf 1135041812513849524) (lf 138551552344136)) (node (node (lf 127004935774343) (lf 1130531060825522212) (lf 127004935774343) (lf 127004935774343)) (node (lf 119311307415701) (lf 118760543928368) (lf 119311307415701) (lf 119311307415701)) (lf 3178801) (lf 14228258900)) (node (node (lf 1482805) (lf 118760409694235) (lf 1482805) (lf 1482805)) (node (lf 6510338079) (lf 9076843028238220197958) (lf 6510338079) (lf 6510338079)) (lf 3449251) (lf 112160789856286)))) (node (node (node (node (lf 1204363) (lf 98967321378868) (lf 1204363) (lf 1204363)) (node (lf 135802102669463) (lf 1130533262130511942) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 9076861061328427384936) (lf 1990885) (lf 1990885)) (lf 116559172468820)) (node (node (lf 7527046286980775231620) (lf 123158993305676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1153027620231151800) (lf 101166076821540) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315742763) (lf 918841537910636588)) (node (node (lf 990895282651873420) (lf 16845537328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 130305886822541) (lf 118758262046756) (lf 130305886822541) (lf 130305886822541)) (lf 14020088513050675347548) (lf 14227767363)) (node (node (lf 1417261) (lf 1062940781927301158) (lf 1417261) (lf 1417261)) (node (lf 14564376788) (lf 14497022032) (lf 14564376788) (lf 14564376788)) (lf 3227975) (lf 98966515908636))) (node (node (node (lf 11074183301) (lf 112161729380396) (lf 11074183301) (lf 11074183301)) (node (lf 94905178124558540946620442) (lf 138005084799056) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7047258181) (lf 918820090991370268)) (node (node (lf 783713206178758790) (lf 738675560435449868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97926681115941660810297348) (lf 108861583917126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906480301) (lf 918833290969448500)) (node (node (lf 794653) (lf 137999850586150) (lf 794653) (lf 794653)) (node (lf 44535523156041) (lf 9076861023945032040484) (lf 44535523156041) (lf 44535523156041)) (lf 3350935) (lf 918821195066474526)) (node (node (lf 1433647) (lf 138004279394352) (lf 1433647) (lf 1433647)) (node (lf 2056403) (lf 118760409792580) (lf 2056403) (lf 2056403)) (lf 3408215) (lf 810740302507048990))) (node (node (node (lf 13356032135) (lf 112162266251316) (lf 13356032135) (lf 13356032135)) (node (lf 1548349) (lf 1130534364192292972) (lf 1548349) (lf 1548349)) (lf 16443547813) (lf 774706001822973982)) (node (node (lf 117110136283283) (lf 1071941932861472780) (lf 117110136283283) (lf 117110136283283)) (node (lf 126457193447558) (lf 140753998348406) (lf 126457193447558) (lf 126457193447558)) (lf 16577880275) (lf 1008913531800387648)) (node (node (lf 125906229502117) (lf 90170355744804) (lf 125906229502117) (lf 125906229502117)) (node (lf 12544308438262509879364) (lf 107764488110128) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3359007) (lf 11543904300)) (node (node (lf 1071961176664227982) (lf 138004280049768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101305037) (lf 1062958370958999622) (lf 15101305037) (lf 15101305037)) (lf 3309923) (lf 98966650126366))) (node (node (node (lf 95118293049483) (lf 8265096213702441074752) (lf 95118293049483) (lf 95118293049483)) (node (lf 16980091037) (lf 1098955282677366796) (lf 16980091037) (lf 16980091037)) (lf 15638257831) (lf 94569275613228)) (node (node (lf 963857191810515078) (lf 85221681266702) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1053954476615417994) (lf 1107994370051588166) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986667575) (lf 112163272900684)) (node (node (lf 8486322024707295297670) (lf 1130534359360454692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834406036) (lf 1099008059235991600) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3375413) (lf 756691609286066204)) (node (node (lf 101716973740181) (lf 1130531062973005892) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101321431) (lf 127557845188688) (lf 15101321431) (lf 15101321431)) (lf 3391869) (lf 116558836432926)))) (node (node (node (node (lf 1597587) (lf 1376328) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925142) (lf 1130537660177088582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 1153055660998295662) (lf 1990887) (lf 1990887)) (lf 138548129792067)) (node (node (lf 43433863667727) (lf 15033172046) (lf 43433863667727) (lf 43433863667727)) (node (lf 565315) (lf 140748495421476) (lf 565315) (lf 565315)) (lf 16040943787) (lf 1008913530458210348)) (node (node (lf 855771350710796430) (lf 108862054236230) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1062962225558880396) (lf 1062950678135930916) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 114852565098911132447113276) (lf 1135030264486920288)) (node (node (lf 59926672416805) (lf 1130537658029604902) (lf 59926672416805) (lf 59926672416805)) (node (lf 1007699) (lf 17181638840) (lf 1007699) (lf 1007699)) (lf 3440973) (lf 7896071240443822080028))) (node (node (node (lf 1105927) (lf 123156845821996) (lf 1105927) (lf 1105927)) (node (lf 1548443) (lf 129756868862060) (lf 1548443) (lf 1548443)) (lf 7315693605) (lf 954848888547205148)) (node (node (lf 9731948684) (lf 85221546786828) (lf 9731948684) (lf 9731948684)) (node (lf 1026937276964839618) (lf 140750777122886) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16040911023) (lf 12080930868)) (node (node (lf 1351843) (lf 108862054252614) (lf 1351843) (lf 1351843)) (node (lf 12396644407632502292552) (lf 140748628820006) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3178761) (lf 94569275457580)) (node (node (lf 61026184060967) (lf 138004682096688) (lf 61026184060967) (lf 61026184060967)) (node (lf 9224371956932425629850) (lf 1098986069003206724) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391835) (lf 11275583518))) (node (node (node (lf 9597722763) (lf 123157382692916) (lf 9597722763) (lf 9597722763)) (node (lf 8389107765) (lf 1108015258960576620) (lf 8389107765) (lf 8389107765)) (lf 7449944167) (lf 878307491057238046)) (node (node (lf 117110136283269) (lf 85222084427790) (lf 117110136283269) (lf 117110136283269)) (node (lf 57729259987013) (lf 12349259824) (lf 57729259987013) (lf 57729259987013)) (lf 8389566517) (lf 12886237248)) (node (node (lf 8412526040113556504708) (lf 882795697320525860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1531287651155091524) (lf 129754720993328) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 3309861) (lf 1135006071808557108)) (node (node (lf 3691421747) (lf 138005085356148) (lf 3691421747) (lf 3691421747)) (node (lf 16980353237) (lf 140750776565830) (lf 16980353237) (lf 16980353237)) (lf 3342697) (lf 7822284265248361283614))) (node (node (node (lf 112709673787525) (lf 117660629778496) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228309023) (lf 9076861010750892507148) (lf 4228309023) (lf 4228309023)) (lf 16577781959) (lf 112161461657676)) (node (node (lf 237595) (lf 1062934733740933134) (lf 237595) (lf 237595)) (node (lf 44535388872717) (lf 135249997512784) (lf 44535388872717) (lf 44535388872717)) (lf 135805928259766) (lf 1008918479804039244)) (node (node (lf 128105521160357) (lf 140754334023716) (lf 128105521160357) (lf 128105521160357)) (node (lf 1540295950055694418) (lf 140753461166128) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3359031) (lf 7895918118056491204636)) (node (node (lf 134702591025317) (lf 1130534361507938372) (lf 134702591025317) (lf 134702591025317)) (node (lf 1585320401457348688) (lf 1062977062656868432) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3383707) (lf 138549069316126))))))
set_option maxRecDepth 524288 in
private def p18844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1516022800305ce118c2a2853f0b8a17c42b48c97018a2ccc106850081332c74592809915b916560018487030a2b74029859512d30aa42418c708b2b000c243818915ba06145928099808a000c17384630542084c029814112d230dc1bd82cf0b2a17c429f8a99018e0164011802916460a9c1b782c100420e6c04c83d7185d30de07d80c71531177e2a385df09112cae2ef854680072cac0018475055230da2bac54503b617142ba45d380aa174a1b2c365077d30de61b8adc8bc317cc2f04003964a000c594454f8be2153a58ac1a1087a0c0c4b3400380062cac1708b230ac62a62540c56f03b5160e05b81b703b5158e225821986de086227cc5ff0b0608da001c00309f2015456e44f99656000c6528b11164a11bc56e8b15009a2a0401f8cd30ac617c429f805909f22ca2669c13d19b532960298adc991711a419882cc966b050407e42c5854e0b122a8c0a10aa2165a597c3e1022515be2b78562965b123c20b84fc88770a9c21d41fb84020dc427841f783f607dc12a4967892612922e9c475190d1636669859889230aa4223843b806a163218ac315061e0efa001cb2b0006124421d458d862e0b0a21dcb2d087a2c8c21d8b3108622ca41b68219153115262f985d3082105d60a081748a6b11d4281c44b091d125e14f8029056d000e59584910005125603480c284330a9c10c449189922cd2001cb2b18e6000a19acca50b19000e5968b2b164a011459484f900b215142e28569000608340628b11163a084c56e421980720b12062c13d08de0592001c04509f2016456e8b1d00061244588805d88ee322a001c5450b8a15a42a385870b3615042f985350ba60a844b3847304320e34588850301f604f42378cab09a6005c0628411059e058c58a80030926125424b83f1036e06f454083350162168c06185f900d2152402e421984320e3428044f9804600a466f4491966611bc09e82a10a82151c2a285f30b0e17142e9859b0ad20b3c0b2816309f206dc208849109262cbc23884c099bf2a64591836f19bb0a9c22582c499b706f40b14cd9836e02da66bc37b0a01082e144820a99ab0dbc0714cd38b8a15a21c3c38719a30e0c1df4ccf99261762666c1bf02c531a602b8c688ba30a9c2e84ccb8b8a1512664c449091d331e2b385518bd61542169c2a905a50b5e02882d68b6b0f541fb840481fb015c2da40f981fa004407c4cc5827e00cc0ac44f3818e0382277c4f3082e13ba617c01700f230ba661c529081121e626f84e110f1330622c815e997f017c0474125847e08e41fc81248417082c1164cbd818e03da2efc5870bbd052e09d802b0346052a65dc0c701cd32de02f80929877031c02f80208a0b143c29845018a02107c282440d820a30ec1df40d581aa32da205c40d074a102a2c0c5ef0b0132e61538455058e0f841b98114996f0f8408a41178206045a65ac3f908090d2e1a584d89967050c0c78020994301146504cb1984e0382657c283052932b6009842e995711bc166c2a10599329e0138ca699530a8402582ce993f02d429f475f85ca327a3aecca90ebe13743ae4ca989be13843b64ca782760b94021814b0ab701642ad8ca58be615022b9c5eb0ae5328e05a85d88adf17c42b74c9f992e327c02c45a79926169a650c2a1059a01642ca8c9f8be214fa64ec5071471326e1ab8c998bf616be2f785ae89af10bc28884d7077d325e150813d0ac616540b284f7059d0a3e13d828e8bdb17ec28485398a7217b264ac3c70a2d0ad614f82b4992717c42ca45258276052a28cc50d0a31145e286851689d30a7c21b82e90569026606380e2812b0254003809889cb13a4272842e853b0984251851c8247041409140e987c61492072c0e5001203a214dc29d04720a6a648c0390581323e24e82f6991b112c15f4c8b8282084c0be8174991310e40a54c87855231c2642c3710729320e1ee832085b30aa423a82d8990300e40734c7f802e03da138c27104ea057a63ec0c701f50b5615482d498f70a9c09f803b004131e60c681ac9203240c48083be98ef116401d82c28b2317142c84c758be6156a16ac38b05a931ce23a8c6c98e30e2c16c45f5819209522b0c3890a0514de29b856080cf042403345578bea155a637c2a905a931b615482d698d711ec24181d098d30aa424182d682ef05040bb4c6781b6035401042db85520b6a632c2a909060b6a62dc10318b5318e13482988b1f163c2a6c5eb0a993186135829898b3040c62c45e38bd6178a62fc50f0a4931762f9858c8b6b120c0ba45a58bfe16d229dc53b0b4917d62ff85f48b7314e42dc4c538206314a62dc3e518b309a408b4c578b2217142af455587ca1552629c3e718a531562c685f30bb5314e13b811698a3137c12f851a989f15ec2f785fa989b06340e84c4b8a7a17f2624c185103d311e1338294988b022408b4c438286051412a4c41831a06ca616c50d185930fe618828e987b02bc0924c3b819e048a2bcc5f90af130e615582ad077d30de02a82d6986b0784619c18d04da0952618c5f70b1530be08b811304de039a616c3d30a35174622a82c4816b17c42b140b38166003c05a45338a6617442084c2b818e0082614c10502490dde1a483768bef17e42fb4c27845230961328294984709b40d745558206023413981168a7b14f42aa411582060452610c2f30635) (ReplayFast.packedGroup 6 0x5940ef825d0386071427c856d0349336e56780390ba3303c1b78459058901b66078cdb182e2b3c01c85d1183610d40ba8b4f08ca2a3402d836f058a0b0422c82f9166e01b42b28cfc80db00942a58c7500da053408581ef01c933f62ea8b7899b734145674c7799a62de259ac45919fd298601b8cfc864b111419244f387f630a2101c17b02b9072601b820302b209cc27941a9806a0b020baca8d008205d40d481c917e2343c59b8a5d82f22e8a0f6c4390055072e0318c768393015c196847d18d906a60d4832c82eb2a3419681750353307460b4175865a11f40208a6114ba2e8c66d8171166a05d40e581c917e200440028d0f166e06a412a81f503da105c0ae4cdb9746084c58541a98082343c59b81a903f229fc0ac819719b5343e23182e7004e10e467d4cdb88c60b9c012805b1a0e1504665854b0bba01bc628848905f2336c5e84d0d832a0952685c425082a13c2684c43908be2cc40154d07804a010402c40fd82f203f2681c02500b133fe01d82c499f7177c02c4385870a0e041df4cf385de3012196c32d099530661b78c70963b117c1938b1c865b33fc5f88ce7183233fc5f88b79065a2d3c2b58c04865b0cb45e88c1919fe2fc42348cfb14c2297402785bf166e009c6798c048b7f00ec594432f80721742196cc1919fe2fc4234804516f2296c52f802919420164196832f064e150429f8c5d18ea02d46498099059e2d3c6818b37088a00ac15b82b507920d1c18485a10b7d340e23b844d02f6123a594c17b16510266235809899ff33c467dcb7918322a345d18cff016a33ec5a7805d161533fe5d18cff008214fc68180589a0b158c6074d0399ce34065f88c0f0ba62c2a67fc023004e2cdc5678cfd82fe11340fe815c99f711ac2ea4cf980aa31ca67bc445056933be235802519dd32962228ca499eb11a40128cf3864e3282678c47505ad33be0e38c9f80b2327c0b14ced890605ca675c1ef029d339e1728c04835307e40d44cbd85c6122258ecb1d0599315615a8c55091100ae015819d0a4930762638c1c9947104c6364c8b84da3102643c44d02b52cc663a85db091106a60d48158965311dc226817502e60574598815a8bd711640ae45a788b2056a192c02f056e05341aa8b28863f0c7c1d383248ad711bc02581bf064e15aa2cbc46305c60b342cb8c930b56176467344e9839a11f40bb41b5818e06d465e449b839a17aa1b5cca309d10d961b58364834f069c24d85a68aa3012464581c10aa10dce1b982c6893f127c2d3c0610329163e21e805b005a0684037858f05690cfe64385a7067d33a611e81168ebf011c3af40d781ae0342274c02d09d1339e1a0848905f2336a672c44b0585338e1d7840899c309a408a4cdf850a047a66dc4310585333e0f180d0965b11cc5964ccd87ca044a663c3f9024117461b985d099830bd40334cab92c625941df4ca585fe0ad2651cc5518a10d0e1a18c86992f118c1664c8988ca058a628c4370911311623d82da8687169c1a1458d8b1a0312274c2ff09d115ae2b58c86987b11441614b1180e200823afcc9708de06f42b545ff8a5e0a6a2fcc3f9185117ce1ed81128bdf028466381628ad7166c2b581628bd711f40b9446d88da1d7a2f4c4330911175e0208b108bab010c66945cf8276322214ec50d053917361f28c448a3f143428f4149827605220a7c13b029d053609d814c821b03fc08642b3853e0aca15cc29f0571046e080811a859f0a841674163827a058a2e2c28b1879170e2868c508a37143428d42d185420b4228ec50d0a3916ce2e785cc8b0f173c2d945478b0e151a2ccc5c50b3116862f485a08af717bc2bd45858bf216122cec5f90b3916f62ff85bc8aff17fc2bf45ab8bd616aa2a5c5f30a9510462eb84108b83175420843a38b820e8a2dfc5c3074516f62de83a28b0b16fc1d142378b0a08da64bc46f00960ca41664b2f82062cba648c47b05a5322e0248c8a991f0f6c65a45b5872616d2062c04b01890b5e15482d6991b04fc660434b8a220d2a0a5c43f0295321e0258caa98ef0aac64740e98a1e03a2638c2a7192131961418c4685ab015416a4271827e09c261bc2a7191930d602a8c8681a3041c06844d98a2213620cac143032905ce0a0817282e305040b842f785560bda088c1030221044e08181128233040c08c415f827e057a0aec13f02b9056e09f815a85830a9c16042c7854e0b1a291c50f0a4507b60a281ec86a70ab41a94159827e0562090c1050241049e0828126823f041408f45278a1e149a616c26318590b0e15382c2857f0a9c15f405d80a60172617c2a718ed092e1258245043906d60518020836306c411e81b4966711ec636420b848608e4105443b88a210ea598c28718692ca60f780e68ad7161c2b54b2599461222591c06501612c76667848895bb0f9461745ad8bf216b254cc05718c90ade14f82b682cb04f40b240fd828203f204cc13d1999000e54c80991652000c1c58adc80072ca458e809900062b7402a80c701f6085c599839706e2141c59840fd842603f2588c46519a517c603183be8b2b014416d4545886e117c244409996522c94022800305ce118c150859501322c4458e854506f60b3c2cc85c50ad20314106822f15ba0e3459985071662080454c4545953202645888b25008a000c173839706de1514591802900b1)) (q (ReplayFast.packedGroup 6 0x68469c898502e6120c23b89e713ea0b9c4034d39837e20022f2c0370212041c63d80231a6a179448d456f837e11ac02181db0ade058a2f2c1a1060610f458a88270bca06fc2c882b5122205ec17689269a6b00dc4594cd3838202dc458499b933634d4469499b833a06844b846998d3207040de899a8d330ef41d983ab0772239c0df89008cab042408280b6805b08fc12781b3077a041c1d58109020a00b44dc88bf19a6255c0d18d3906460a9c0108141084619544c08c6d029626ac2ac846f009602d40b181b7016e1a6404f88e89a73255c0d18107021234e418189a7054e008420d82c299a722fc4dc83bd020e0eac084813f18f6008419189a705520c0c4d582e10dcd00b601683bd020e0eac0848cd3033e068445b813f18f6008419188c50552231c69b88cb05ba1b9a69ec109020a02dc0db8c9e99a708fc12781b3005a334c1d583bd064634dc69cc10702121a5434b80209a6f34dc18082fd118934de465830313d5334e0848107054e008420d83bd075634e2016c23f049e06cc69b83bd020e0eac084802d0042106c66989f91a730c841614cd3932e04fc4b888d3084606e42ac80b519a631b450a4cd382120414237804b19a500b611f824f036634dc469899705522854025846f054e27e40168109020a0b8402c853f016a334e669816319b223fa69bc3bd020e0eac084814100420a9c1548419064634dc46989f9142a00b469c897102b605ec52382ed008a118c69dc43719f534e615389f9033a1a5c17f8a2e9a6f0eac1de82a7064634e469b4b319662173a69cc3ab077a0a9c191819f0d2e34e446282fd119534e61538303060227aa69bc41905520a9c69b81a10d2e0c0c4af89e702b605ec4fa82e70d2534de45b815b02f2230a69ac19f116d12be6658058895312a4257842e890b05ac2424d3387c2019402f83bf0482045a698cc530062345a102c0ed01e200820ebc20503ad34be15382ab06350bc61e282f081e70a241fd80f3024534b61f5887e9a57107c20984f08b77314c1f38277022a00c41638cb9095a149a29dc3330a7616ea694c28901de047a5e7c08902312ee65dc82e117a91fa65e182ef179d03763f4812f01b9349e1b7831c9a4b126417b4d2384ee148a68ac3e71a29345e1f38d16994f08f411c8169194d075e22b815e83a7075c12281d2853b0f145f8829c9a4312cc18d424b82ce092c0e84d1f889a057a68ec08318a5345e13b811481bb03744374d118106044a444c4df09c22222586c3d9161934161e385c298bf09ac62f4c2d9a0a17ea586c52d18bd03763f480dd02521e92445c5ed185903763f48d1704d20f6c08a80dd0a5a344429140dd84d20f6c08a852f0532102c204828107ee0e5c07c80dd06e21404432888f10aa222c26f84f71619345e098888c9897345c625810c94bf0f5452f4d1b82ce074268cc52b0535316e1e183fe8aef020c62d43a183e615dc2be84f90b0e0e841ad4d1789460f3c28f4d1584ee317a184c3cf05390bc6178830886ff0d1c1bf4d1387ee1022688c40908160fdc1b883969a0b16bc1ad4d01896212ac2174ce789be339a67fc2270529301613a8c0499fb0f5c202407380fa01cc0104cf3875e0c8261fcc3f0a3505b60b6821a94bb0f2c2848a5d0a35339e0ef8c2584be3092602c3d91809313e1398c4e99b70d340684ca78152073a602c529180931de294840a989f0f6c2c04c2b88a60572612c1f30af617ec28d4c1d84ce2a3260dc08118a5305e04280c2981f013c010485189ba137c4284c05896a317a5f8c5fd0b660ffa5e8c3cb0b8529861458a609747313c0f94b798796137428d4b4f89ba30b259bc0dd02292c2e2d78356959f0ac45e34a8d85060a621b1c363077d29fe0ef84f894bf0fdc52f4a61815617e2203c3d5080d297e1c9840682e311dc0b84a5d8a7217ea52dc5fb0a72142a2e8c2f7077d1606040811684470a041118c2489370dc42774159806e0562196c3db18b107161ed81168377015463741b9888a00aa036c32d183a01b20bac04d185503f62ad802a80db06e459b806d008601145858b4f17e203f45d1406d82ea01b45f8417583722cdc0ba802300522f442e88ace82eb305c173846300b214fc05a8c9302ea0b3a0d2c04f09d105d61bd81b9166e05d40d28b0b14ba2d3c062820d18fa2b3a0dcc06d17e201146878c1683370fec091406d865a11ec16b806c82eb0cb4036856d17e2071459b832d14c2305c23881750886332460d4175865a2de40368175169e11bc021849b038a2cdc0138c0500b214fc05a8163037206ec062854118ea296c52f8ca7029a066c0ef82370b02083a530c06d038a2cdc1968175169e010c687449b80da0cb424d856d80a22cca24dcce717e10c9601980c2839310d424441c5974607140fe8ace838b2c2c56781a5027e01b401b80c7039205740ac8419004232cc02f81b2834b01b40268b0a82eb013c24d406d834a2a34020806d17a200a402c853f016a05d45a78c7717460694546804100da2f4401480590a8231d462e8acf02ea2d3c207846f08ca2fc460b8a61166e2de40158a7f00620c940088c72838709a414a41a580da2f441768c1705c23402036cacf02ea2d3c546804114b6297c0368c0f0ac6305c66d8b37004e06946798058834b10e401384650082150429f8c75016a173c0a685d71912) (ReplayFast.packedGroup 6 0x51c0d6803d0ace00e43a980bd123e00940848105008a33d407e840f016e34f4488892d02ce13a2037c03d1066159c400802d077a0ecc1d583b900de32ac67a88e280df075c012803d005a20cc2b38801077a041c1d5810918f60c742c1881b02f6262402180590a8214fc2a580b500de02642204583808a04240838c7b03ae009401e88330ace2004016805919ea15042a1854b0ae601bc2c1844182f611022c1c3bd07560c7401e8109020a1d1c2c180bc8883130c1de824f0766091c1d583b9021204140e887c486830c9c1a041d7921a150401e819d004a00b441985671002245467a88e319ea31740cb8025020e042463d84c313fa0ad42208a6303ae24b248acc5d033a065c083810912c631ec4f382b5088228740eb891e921b00f441985671002340c0228043131224fc02e89cc91c7130c4ba4801877a041c1d58109119e28ac50882e511c624340ce8800921b233c5158a1111c60b941de810707560424486880192da04fc63d831d0dce2004010490d91c6011417280250212041467a805901fa292c2a0840f0a9601bc47d8d3d016e07344c948e3808a0b9401281070212041417f89f518f625b40ce805901fa150c207857319420ca42c188fa8acf20cc08381090552159c0a0802118e6238c01e883318e628ac4678109020e0aa42b381410042008c4fa85d512da200601b89268bab0bac2ea81b88cab131452845d598ae32922b3cc73059220cc01e824f020e08fc08488cf1456264c01280430ace292c2ea89f518f606b44b68185033a1cfc05e880101fa103c69e45d58086009417f82eb00b2150429f8c5d016a0ad420785d502c6195447d4567808600940838109037e02642b385690ae6332c0ed8059033a0bac4b68c7b13e923fe17085e491df009401488c491a711a465048c3804e009445b41d7806e075a419c5e510660bbc1738a27141231141c58942906717940838109106631ec41ac2ed05de27aa419c5e5007a0bbc1738a27119628cc0018a09033a07b42ae857303b606fc4c68969128519560db8654901315b405e4593884a12e22afc0291a7515460228d0e86d7016c1988550859f01141674215842a13fa01ec03d136a179417789ae855f0ba41b5414b883a12e201ec03d00590276083810501ed00f626489c6805b00b404e803d134e00e448a403d813a22fc4dc802d007a068c0a58956807b0274016803d029700dc48a403d87560ef41578323013a22fc4dc8303005a008c11f824f0366255c01e814b0b26037c10088330a4e20d44e0414b92ae0c0c21e814b1012157c0c48591056a0b8463989aa8b270c0c21e810301ca0d5415c85930a6e052a2f2c10501b9027604e802d0bca27e401188d3118625c401b892a918706e42af8ccb1186291c6398a15008a0b8402c48c38372157c66582ed1a0e016468488ff0086295432a81cd132d179601c892a8b1f15cc0ee406f80b601ba04ec09d0b1e179459988c68bcb163c01685e505ca232a2f2c023008a01642a08c751a6a22dc21f899b0a4a22da2efc0450212041405b81cd117611bc69e458f813a00b4011823f049e06cc2f288c3008a163c2ef88fb0caa06dc0e6899308de058c69e856505c231d44fa814b007625b22efc04508660b9c2318cfa8b1f177c2c789f511c700e4493458f85c2163a2efc43305ce118c2ef8d0691872ccc0d08a111186237e01c891e91870ef41d5832313ce0c0c176882c90030bbc2b68a108bcb027401680230bca10fc400804501fa0b8417288c313d520061de83ab0642068411f824f0366200405e856d098e288a400c8010ea9230e01c8922906b137441a48b3941a0b9451348019a6e00e418089228bcb027440085e502fe131c4f14801813a17940d0823f049e06cc1de81070756042463d83231a6e20222f2c4c712f9163e181858e813b02740db802d004620044cd85e5087e1494413c55d0ae6076a400c24f048e02740e881d5005a08fc0d983bd020e0eac0848c7b064600dc084810718f606dc0118801104e22cc46181a103b615c42f08b151235230e46282e1118522ce02c85430ae6076c0d088b2904f235c4fe81a1060620240bc89d8900304240838c7b008a230c41388011431230e40088c6904f06840ed85710bc22c544f3880189060b5a2f2c99b116e25d40ed85710bc22c544af803912190276016823f049e06cc2f2899b013a209c400856f12a520062f28827047e093c0d9802d013a266c0118801118605dc46f817d12b5237e0c482131265230e22e848308ee258c4b6804508660b9c67d48018212041440081c1016e238a413c827047e093c0d9802d0bca02744cd814b0aba178c2b9854d162a042408288c3016e23ba461c02d0072042408280b711bd209e11f824f036600b42f2809d1336008c45b843f0a4a156405a8827118622ec669c0430131230e45b843f0046149463a85db19a6233c0be88c299a7117c24482ed118a00e44594827847e093c0d98109020a334c400454d8382076a04ec99b12ea10fc46b814b0aba157c2a68591013a00e449647c5816e240204ec8d700460ef41d58105064627f418188270f8a0ad41de83b307560ee417082ed00de2864525809d19e224022f2c02d006e1794496498588ee05ca2f2c3ab077a04240838c7b064600b401b823f049e06cc2f288b3034226141818836930b))) (q (q (ReplayFast.packedGroup 6 0x30a402f8832918f034c06c8020918b0bd441948c3815a008245fc123081a03ea45dc1e3004122de0698020916704544598116916b00cc64348b38062024a458c117022a00c465b483583ca0952419c12318520134058482f802e03ea400c1f504a914ee1f0853a8bbf09bc2ef47c5831a308a3a4c26f0229055e13681570e6306340d744bd897a12fc21745e988ca17a234cc1031a6519a61718b1c8ccb118c65e4655800e2b722f7c0a901810bc619c82f08bcb00bc67b458184e616022efc3e1166d080e22682028b9b0a142fc45c582061732229c1050b8906ae22981aa8073115401c45a78076169a2eac26b1619159e1f38d228a9f00ec6464541822e34c4049453b822a045c02f8c6689d305ac217851103ca30ca0b5c16b097e3132248c245047206ba235c0810185103e2958c6087e30fe41dcc52f08110dce61480dc865707440ea805f181d0c4e12d8b78861b0f9408b41ab806606ac0af42cd861a0c4c1df424787e20d1c29d837c8213010c644403980720dca050c107021202820b1c1ef09dd02ce5928162813f013405b4057805e11142924053896e024201fc567049e041c1238109007e0b3402985e500ae0ee40a084c306560dac153843b0042013c0ea80bd013e02cc0be81c111d90ee62b3803f0986179402b88b3081e014c19581bf0771103e4c482e513190ee62b385e500ae0cac127824703a200fc1b5843b0ac600ac05980bd009a250c172891e81670414059875909d2103c1988a08865728641728a3280af014c166803f0ace093c12382a900ae0cac0158051039e130c05e86990eb50cae01f8cf90bca159c21d894305d624ea02dc0151959014e02989ab0bca0b944d7405380a6150402888e905520b3402b8981008600fc2b384c3137a0ee445f805b065626ba1dcc4910772269a029c54100a223a415482cd00ae2604021803f0ace130c4de8cef08d622fc2b48053095d150601f8567005612444d385e507730bac4d742cd859a0ee42f24443864e234a1dcc005005600d41b5c36b05c20bac504436b93ce0b944f542cd800a31cc01fc567007e179421d88350bca00fc2b3843b13ea0bac51540a1827e00cc0104053820604240118029004e269c4ab83170356025a01fc03f014200ac1278247009e074402940a18ace00ac01f85df098a288c05080a90cd21d9a050c03f00a704142a0403f8bbe00ac01f8053142226ac47988c700b617bc683853f0a9e0b3405081c106d62862166c2cd06d7159c2628a22859b23cc2218a0880a700ac01f836b05ce118c1dc8053059a009465085d500a623822eac02b00a60ca44a142cd88c60b9c45885d50a7e324c166832911950ee617383b9004a22fc45888bb0ebe232a1dcc02b05ce00fc2b383bd07660eac1dc80590a7e02d432a88e911ce026448084c5120d19561738463005600fc02c853f016a328419489af08c60b9c65083290bae26321b5c567136a23ec467866506d61954525466985ce19961728a2a8bdf0bbc504446b88d602640b181c711d1177e01580550bca251c17789428bab341c45a415b8066056a0ebc03903ad056e22981ab02b516ae332812b0c7901be083810900dd159e2b38a2e80af041c084814100ae00822c1c031012d15d6222802f0ab7156c292457185d6037204ac3bd02060eac0848095011e00d418d45678bca252c17282ef142a291c2e98a3e8657071c235832b0bdd153600280b68a97013c05b454387a6098c28e4343864e0d0a2a0c0c3016513a6207844386560ca450c444180ae33b2207c3bd07660eac1dc88f712020c9c47941d7820e040c66a409f820a1cc41de824f0766091c1d583b903aa1d243a0809f11d223dc4808699064e015c47941b9904e07b20a3c2e519e903f60df8a81013100f60178445007a06e2037c4190836008201ecc57056900b632281290cd100ae01e824f048e04240828567005628242748a33005a07444c680b7037e02f447b83310eb100b60158567007a20cc40089d100ba250a015c0fd00de00f44198567100200b4015833703ae103c17f88c70886051a207c9e7064e130c4fe41d780de03f40158337007a20cc2b38801005a093c0838247021204141538c7b0986051c0eb8a19065623cc05b81d10282237c01041d7877a0ecc1d583b9021204140228327065225d4480819d016e01640db8574828f103c46340fd820e04244618c7b11dd00ae2b3802b118e0b9401e802d10662004650846901f900ae037803d1066159c400802d05fe00ac4f382e5028d00ae01e806f1066159c400802d049e041c11f810918f606b417c84c30212041c63d8447077a0ecc1d583b90a8232ac50c819d03ae20bc2b888b318ea0afc015836d088115062648109020e31ec172882f033a25f2274c03d005a20cc2b384c3100101be01e88330ace200403782e505d622cc4f38563123d075e08481050a9a076c66c88f280df00f44198567100201bc0eb88c6881f0c9c46b41d7808a041c08481d7116e31ec47788c500b215042a18c5d0b560ad41a0840f11ae3284221c3290bbe22c20ebc045005a009c02c85430b560d0407ec4c311ad01be01e88330ace2004016802500de175407e89e7028f130c67a89fc81fb075c037823f049e051c0d68807054e08fc1278147035a041c08480fd0042030c30344418886287207ec23f049e) (ReplayFast.packedGroup 6 0x2cac50c4457808602642eb890308b20a9c2328165041a144c1dd825307620ea409f858d14ce135c50d853f1a0623644a6804d08ad14fe29f8c9319ae16f22c6c0430132144428785070b35115e02f8c7b018e24ba18bc0fd0bae2954232804302ca1abc288850f08f224a44a48d0311ba16342f4850703fe0c5c0d5845711b50c5e288850f08ae29620ffc4590a26143c0ff815114b2236c18b84b88b1b03f43578465008605942eb8a5508f224a44a488dd0bb2324c2c648dd8086340c106890511ba24c40fe81ab00da17a42ec8c930b7a0dec4a7804d18f9252623285110a1e14fc6658c930bba16f424484f7086a1d7c535492994aa11e423d85110a1e28842838a1f0ebf07fc22b459b88ae29922a3c59b0a8e28622c6c4f70b7911b60148a1881fb291c357817f132a010c4db846d149a02642b480fd1996065c02c8029166627da236c6af02fe28b452389950ebe15b40bf8a1308da29542c68ba3149d11b60bf8a13145a04fc2108479149e25245d1803b08da013401288d1187624a25d1ca13145a27dc014846c8ebf26544db851304a209240e788fd09821d7c59bc47b1425291e357817f166e291c59fca3d05aa252259bc6af02fe2cdc58ecb1d14252cde357817f132a2c54599c54f03fa24a258ec2e514592c5652a847b149a065c02180fd136d163628884fd09fe0dec106858c93bf0bac50549db85c21bd22c6c58d0b7924ce2898511055224ca4c1c50f0a0e27544ef836d0f691abe35789cb14aa2c5424589d68d5f061c58e89cf05c2260c1288249027e11344d286af08e207444ed8b25837e2102357c9a51306144c1288511049210bc59281d113b606fc3574b25898e279258ec5130a2204fc1548b1513ae11344994b15890e061a586c36d09d5281e1708a0695bb283c17089f291cf14444734a4b93e60ba451447e386e213aa3d0ca4b13c11e063bd8781025e04a43d047818fc604d43c04a8195020b8c17489e89503282c16f89ec94ff0ec41248a2a94c704d43d24a5d88f6130252ac5130a2204fc1538459085d294623184651315292e28389de948f284c51fc2e113ed28ce21b84351401145e13585168167067c2924047808e06f40594a2f84d20442059c465016528ae09180dc944f0fe41428122943b012c07e4a19808601622dec46f19510ae601782b88a3709a44ba42b998ae0ae228bc52d0a450dde1ea839306ed0bee135852d053108d626e83cf0a1a0d1c1f58c5b0b8e17242d685f706ae146c28b823505f616f2074c26b0a5603a250ac47505a528465e884e3185926160278984852f09a414b41b3849e00fc250823f0365283601380028657244419541b5809a06d2236c04b08d907ae08381ea941304c409b862693fb04dc3c249f98262197a4d3c2a90282269a197c209065e081a10fc239043d003e0078005012d192e32084dd0c9527d61b7890093d70fbc39e49e79302123a4f1c483085d276601a82c293a30e2c1cc49cd802e002404949c78196038a4dac13f136927061f3852686d30bbc68440d7869a035a0f2c1e506d126f61768bb693730ab4215842109fe0e3a463c8c7022926d60a181ae935f1da419e87669357128401f49a7890612a22a0c3e718a6017c2a0499b88921134104459382621cf220bc4170b25265e1f2831a9327040c298850507ce0efa4c0c13f1301182630481d90c0d078e03f802081af078c06b498d883610a425c414b8826052a273c0f901a10da6273834a86c70da41b14989848603424c0c141030120065e982e717ed1dee0988139026e1dea3d9c451057d1d163d987b883f307e440047418e821d12438c3c7078a21c245dc26f0206310c45d82548f6b107c20984ea8ad70b942b5430d81060c3232cc6630cb20c243374735826204e439a47b38f6a07643d9474193021d02417c00f105d26060ec873e919f0984467497d87c21602452c1b3006e30aa42ec7fd02521eba22bc45709d9216e42d88a510b9216e26f885a92eb0f8408b497198620a3a42dc4dd10b5071e0e38b3e92db00dc0d64969806a32da4b1cba312c5135e23f84d6918b0ebc462427f84fe21aa4b1c25f0a3d257e003801701cd256e68b8d3101cd23a624688e892af005c00880b092a70c3c1bc48a589c222924a5c27d14fd07c60ef81f083d714440f58254928f138c1e58c2492870a0467f4183827e05040c1415382a6022c0d8493f850a099c14c493b89c207ca499c475085d24b6142840e9257089c14d415d831a31040d78033089a05722f5c03b0bd5249e22484ec924721ac455c4f71155247e141840e8963246c25880929237003c0028092922b006c006808e8a33064c03c8cc08333066428c4911828605040e840ef81de03ac01048358a2220d247dc8fb0acd232e1f2826f119522de1a883be82ab09bc06c81548cab177c137810307ca171432a88b70e91015602a80fa82db0a240b6490d85fa1792483c285185124061ee831a91f7080468b48f787ce345c1008526852f0a1414b48f38306132414d405380a606b2477c123009a30a2476c26d01b2021c08848e9891610ba473c47309fd12c600480fa82db03bc0b641578962055a471c0f1024123860a881b082ab055410340e9896603a21bac03506e9237e1d28cf291af0b9c5cc48d3820e078c61948c3815e230a467c4dd14b9232e06c8bce9067)) (q (ReplayFast.packedGroup 6 0x3400d84c5035e1634049471b8cb21c941fc86e30daf04bc33a466387960d1c50845ab8b561964392858d096e131415382ab07ae0c7448a869109861b5c06e463989ba29f22d5c6590e4a16ac29784270842003400d84c1183a025c06186248b571b8c31285ab0d221c6c06e45ab8c4a1a4406e85ab066e18e409586628e3f02dc06042078fc6081a32cc6590e0e1bd419e871b85520a9c32f84c70e232f0c1708bde8e071c1c19c870e8dff0fb438746fb8a9e1302357c437005e315234fc0ab0b35196632c86250c62194232cc6250cb21a462138421098219be05580c08cb304b433a41338cde0f1c1ff85c90bee1a7c32c829d02661a42313c56706e2345a17fc6af05fe189a363c6c709ee1c6a36ec001035d1b5e32f82eb0fd11b460008251048206ba367c13913f11a7e36781330cc519be33781330db9197e15482a70cbe0b9c5dc465f85520a9c5d382ed17a9192e1cd85bc8c8b12cc68a46418a56159c20c842b1a2e0a6c0fd85e087c70f8c368408d85560a9c25b808c8c27007c00682730c2518c615582a707ca020c18e4613810225f407381108bd314ac25a8c5e823309dc08c452187ca3442138c4dd01c7096c61f409186720a72016c7590552007c00682a701c62afc55a82710a4200b41eb8ac705ba024406e42ff8d5e04d432f4091958e024401682a9157e109c210893f14c217a419384c115a502461538ab5001a006c0488a6f05fe184a016c02d026e04d449f86d684e3007c00680e30d3e1904381802d0c8a04e431882850c9609c414c469f803e003407186fb0e0604dc34f83e309ba1c7a34fc69f001a006c37f809700d629ba381c2a7156a109c20c83d907ae2b1c25c8ad105fa137438146fb854e2ad42138419026e1c441ec83d7158e12e437d82fd15a11486290802d0c8a24fc09c86308a430f64325427187c61064006801b04e209d4290862d012e2a7c56881a314dd1d6615387591872281415488ff14451d6619186f48dd718d409b86ea86470aa451282a7140d02361f2808d06451b4615582a71a411abe09781290c6117a609a86d08bc316f437a44f3850a13ca059c43f0165015e0cf80568b1f157409a858e805b282401645d78842106424745bd85520a9c2de82e505d62ea22dec2a9054e2edc1708bd28b370a2c614458d87ae34ba2b0c403080230e202dc2650531016602d80b08083010417780588ab70114013855a8abf10e4244454f84d22a322a4c2690a7500f617f803c8a7f30bc04285a68a2f0f5420242b7805e0ada26bc3d90a2d0cd650b832714ad0ad619a82b4895f119429f44a598d2266224bcc6913290cd619a8a188903010c64f447f8a0e28e40d58a28809301241948c9688db0bf440d42158a22120410a40398a0e270a000c0390002207a07ec1bf102100e607e8c2f007210d617282e113d900e607e8c2f0072056e4ef89e881fb03f401c800102b6169c52a8b35032e11dc238843506de116422b898a88b30b944924457943615bc4d6415b80020eec1d4831d02b60c6a21aca0f07130b9451440fd81fa00e458e431785de0b9c50540fd85ce00e407e4253950228fa084c3290eb100e61c48317007227dc18b813f08b207244ca8001162a169a01cc38905de042452a82530a0e260c01c8a3684a70ec4154813f0752144c1dd825308b2135c51c41098a2227cc21a8109140510d628389cb007228021c4c2ed167e0c5e09f844d126507fe288847f0ac103f61778a0a8003000463480fd000205e44e741c98a26144415489e281fb00040bd817913ae000407e8a55090205e44c189e081fb0b9c2318045000205e42af89ca807712bc2ee40018d5e03f4000803b130e0bb40e48a5118a2176c62e800101fa00ec4c386af122600dc0b2835503fa039c06389368393264401c899f0356141c4d041ab8a22042201dc0010d5e264401d8937122607f41b78cba821311fc1c484fc80031abc01c80fd000202d42ec810905ce0c5c35780fd000215a466580b50bb2042417380390b3216f41bd80431a0617a407e81ab01fa1abc11281ff0a0210d42838665147106ae0e48665086a236c0d58a58839328c40d588cc82cb10dc17684968213000405a85d90ad2332c07e84650d5e04fc01c8165054e11640e48043086610d40848a5905de340c21d88da8393072417784888393144c1dd825307620ea45058a3709ae32720b2c6af0072000405a85d901fa28cc0e482ef027b0bb44f64001808603f400082ef05ce02664d885d7013228d4505856d11f1042621a8a3680031abc288850f0ebe03f400083170bba332c23680430d5e03f4000813d0bb2324c04c85d708ca05941068109036e27fc478893d009a115c4f485bd06f631f448e44578a26297218bca3303931194244413d88ca26a401c89c3039210dc2ed8c5d092e0d5448b803703fa039c063893880731444287875e800303f4357831700021194288850f03921d7c4e1400194aa11940218165041a17646498001137e11ec4d68c97127200e44758329136100e664985bd06f6013463e8916800326c42ee8ccb0bb6178422c82a70086119409e85130776094c1d883a9027e115c2a7819700b2000401288c1122e06ac4dd8433092619a42528549135a0be426b8039138a13544e1445783fa245a18bc04301fa1abc04c831708ae07f4497453f8912) (q (ReplayFast.packedGroup 6 0x9040d7804b12de0a9c51642a985da10f4000821900060bf4000850f0912176c62e890f056608041aa84ee843310f4017819f1661058e000850f146225cc524802f088a0ba410c82a918a2176c62e8c75056e05341aa816285531184232806d042a266210cc00d14920004289851108b6296410c845d08ca10bc0a08998843300044b98445005e31442ed8c5d18ea0adc270814c8097003401d85130a220ec4124804b028211dc0be805d042a10bc2648cc90862112c263821914560aa421a82ab98d227a2154c00d0a22144c0a0842f086208541758a31146e28e426a8a350002000c09d829f0926119c299855900ad094e0d088b8843300044d88959137e26ec4d489c3138a04ec249829f08ce1354208859105d62432025c03b0096131c10c40fd84a209240e88001048206bc1298a4301fa0bac51440fd900e0cc40cf80fd1331086610c84c91366290c000896b1322031452042198ba60ec4124894514560bac49e844b0432242a153c19f05fa20da129c001130e27ec4b089ff018b067c2b7404b8076031402582a704a6207a153c00d018a144c288848b091a10bc3788253886a158c22c404b8076012c0628161001a144c288848b091a0e241534161876e0ec41c7800104a2090412484c7099207440d789b31322058410b81bf1022204c1658814842f00044bb819f14ad0586405880705962032062c98b099226b40008965142e067c263845680970ec41db88e702c2085c1c88941001a05841bd88e7042e083423985130a2229fc155846f009603142b2856918ea16641688253044e10d4282844b072610bc00582c484a7132428184c704a60aa415682dd00ae28c2156c9ed064e27fa155c2e5131d0aa6000800305ba2582129c9a905ba26c201dc253144a00ec1728a3a82c3144423984fc807700ec52989e502c2268c0be881e82c3003401d8a530a2614440b08a6908e2207c24682a78de210ba0b0c4bb02c2094412489c903a22c9201dc253144a0b9c000897f08c6157c173800112fe0114013803a84a7291416a8950840f000428882410a1e09342248207124d078e444885110a506e6065840d047204520adc10507b6323c66881228267098c0358c4a814306740dc408f801a01d40f1402d801a01ec588401f801a0284015401b8b5e167a006c00d0c4900561fd869e801b1bd400687250b7a192c1cc8015011e16f400f81030c6225f41f08627064630e438183e907f604ca00ac00d0b7a0e64392801f05560ab400a899307f61b3a00ac3c1001b1784006801b005a00541b58560805b007c36481350c69006e29485e10206313c3188561002a109c20c84b90b1a0aa43748253066a28c200ac2a9054e056a006c58d0bc2109c20c800d07b6313c318840907ee0e5c313856a801b003400d80c3002a0f8c6028096802b16342f083fd003e108420c82a9002a10ac17f8a6107f210241ea839709d603cc01681771816307c5f98b5505ca0d0a086c2630219071e54481c716fd04261418c4c811b02040d6401f8c4a0424392801f08420aa42158469011a020462c861304460e9427f853d13721b1c3818bfc8a7b042400f846912fa0e6a234c1090783023c3924319878e2fc42e1408f826e194202ccc5d0bc9007e37a85bd0212007c15582a700b224041cd4059811e1bd40848725003e03a402c833b01861c2c2d584a102121c941e384690bfa14f437a8059067601a40848725078e16ac34d863d04c2043202cc4a1007e16ac0848725003e03a402c83c1063230e41f4872b078e2fc423443c18b560424392801f01d20aac153831d07821bfc1ff85c90bee1cac234c51d0a860984316408f8b561bd400f800d054e006c0478469063d16ae00f86f505560a9c4cb863108d30424392846906761852234c2a9054e197c2648710803f04243928703054e16ac00f8bbb0552276c5eb401f884e106425c8d19084e106425c84690992175c320801f001a08a40708ac68baf175c23445ab8d4e1c1c250858d099a128c295872a88d316342138419099e132c29584b8866300044b542538dce1a4c25186ee80b316341548611146a282c02c88f906621c3a02cc2a90c22282c15385ab00b210d432c40598552282c2c68a3508d20a9c4f680010006109c20c83a905560c6c17c8241084210ac00d8059151a132451682530d5d18462d581090e4a1c3c19d86110cb318c408486ea8b57042439284270a1e106425c858d055216ac32c86750d2e1a4436b819f135a0c9c4df46d780020ec41d4858d05520aac1568977064e32aa348c0010006067c4d8467580020aa41538339000627b450589b1033e10d402285748cb31c2c37b84a30d3516ae3818a30821314bc084457184a21b72084c015003618940848c1d127e1c7a084c10907b210642c683d7084e15aa084c3f102121944094867486d70aa4153836a82b710d40ad41098b1a109c20c86410212313c318856b89721332084c1030b5630e41fc83f70a9e09a421082a9002a10ac1538299050213f40bb86c702122ecc2b88bdc8213005400d80b70b1a15ac5be8b51151e30240de81088ad7005400d80b70cb22a1c545856b1505196619886148b5709a412482988b1b109c21086590e4a16ac2c6852f0df5163637186590e4a16ac1ed81030e3630e436b87590cb21c942d583db0482045c348800104a2) (ReplayFast.packedGroup 6 0xfe40ee42a9851617e2153c28b0156047a147c28b0429094e0ec828e843309a41ed81c504320452126cc2911de059210dc4e106b5086651382090b99085e1fc8452842b0fe42fc800d0245084e2378547059d00a601482eb0569082602f80310019081e61482058472045a0ffc3d907f209dc08a81c51a6217e4091805f001907b60288c6e83bb0f5c20441db893205d603182f6801b00340ba41c9801a15220dac00d118d06ae00688ba81df003407741a5801a19520c4c00d11850596006853a82c700341954161801a13a20a6c00d1a01051e00684bc827b003410240fd801a12a2050c00d18cd01ce006807280b300340da404b801a32ca022c00d09c9010e006842e80430034010404198da00f620e82f6807314a43138c76804b009401c803d0086010418b82d50096011417489d2808b01144e5404b862e0924126821b03fe1e82024c36f1901011e0798396808700e46348317008300e424380250002062440f403d804a275201cc039004a00ec000851304a20eec28882410752143c0208927007a13240d78047134a010c48c85630636274c024804b05d6272a025c50f103a201c26f819f14b10126000896112e60bac23640438002094412081af102e200c02182eb05ca01240cf89610a6a2592024c9fb0a6a285a023c00d130223a201ec03b004a00f4246803d0896111c26389b3008e31a407e40478002094412081af15ba26cc0008a4112ba067c403403d801a144c288803c8083003400085130a22090412682091336081c01ec03d126610bc23b8473091605844e7403d8846279a01cc9d7004b010402582a7009600944db8025009626cc4d8803d05d206ac4d489c500720116288850f08aa2c32020c025009601041d88249136e26c402282ef06e501161d882490ada069401e8213145501060258025008226c44df8045135a0c9c4434045937e26dc22f89b1008205040e48045135211442654045800225642af85db18ea317421c850f005e315417e89bb02ca053422783551112270a020cc69007b26dc4d882e31359009601e8059009600ec0008025008a0284023800312de25cc4b282ef0866199440384cb0bb20614649804900822392023c047145a2924509843f05ca156a050c04500b210ec2628047145a234450981471499011e18b8830808b0004022843b098a011c00189651172051c4bb4047833a23442a888c8808b0004021804512e629242a88a16808b003405080350002067c4b7896505de10cc02286690b2e085c194890f11ca017c02081850cfa05d449a40418a2611f40e684c0804b00f4025803b00020094020804712de067c52440478076012c01e80250082010c00082ef008e25cc21c8027095e1292023c04305de0004219819f18d2255402384cb0ada2392021c691146101061648001008604f400180270082173a09ec04300b200941778753099602662b680c08087010c01280010a2625bc524843f004e14942ae85e30ae607740ed828d036e026417c896714ba293204cc00d006a016412082c30582106c04c88fd00a2017c29d8096813306f44ca8a99147a0e4c2824043804a01641dd83a9064202840218a2d1492234418087551012132a021c0250142016402182ef0131028600080a104a625ca050c19f033a235204cc4cb10121d4a021c2c90002000c46681ed0083156405a8043131e05040e484550081010e0218098804b016400085130a22143c228843b097213144d3813d004a000c4668a35131e06fc0504025804a00044aa899d06d222f2012c00108ca058c4bb88b905de06fc012848082c710e410c413d800225bc4688a4d132a06742b740598002094412081ad087615c201ec04b000200f44b78a2d13ee111402c819705d615d42ad8043092e284a02cc04b007a27dc51682eb009600f44fb8a2d02c600ec51e8249076228ac000896f005e1314526813d042a0be402c85a8842b04f417c834506820ff44e88a12827b143c0a58c350886284a01ec16300760004289850f007a000c4f6802f088a131451a845f042a04f42a286af0bb60be462e8c7509720adc0a6844f06aa222451b42158002000c4f6802f032e173c63a85db05da1512020ca370a0e0aca01ec03b02c6085417484370082131401484af007a117c22182af119231a445e403d800225dc01e88d8808300ec0258163042a0aa4174800107760ec41d483b7005201042628977088632ac2418331186a24d2020c03b00960aa400685510052050417484c5055615142ee8ccb008231a447a89411242017c0188174855731a450d42a985d20a9e0008c4884330bbc01384ae842b00044b0843905de009c25785510556261a0b1c04b0002094412081af02c625844fd819f106227dc17789ec82c70ea41dd831b009600040b1821508b60a9c15482ad000628dc10c847f15010ab600682a90002144c28882fd05d2086437284cb12f210bc23c850712f50aa6006800104a209040d785130a2225bc516819f05fa20b434a82dd09962cdc21742a7801a0ea41dd831b0002094412081af0a26144422e842f054e25bc516819f05fa1a52153c14108c21194156898f05fa1b9210ac04b02c60ea41dd831b0002094412081af054e0aa42308465055a0acc17e882d033e25ec10a8954856728e410a898e855b0ba45408a4b035628e2153c00104a2))))) (q (q (q (ReplayFast.packedGroup 6 0x50c00e813f023a131c1cb81810bbe08b414481d502b7182436f411d85a21a1a07ac29102c61a1c0298141027e0a4c1ed83f9023a03d46478409130206140298115083610b40fd868700d60a440b181030032158c2648025136a310c459828905f208b42ef815b0c3a137430b415b828204fc58d8b3d16e60c045b540f588360a44216868700a6058c13784ed04e604741fc83db028204fc204815b021e06142648607065603d20adc41b085a09bc27683db0be60ca4553815b04ae0ed44a9415b87b60fe42048c8f048208e40818141003a10b409f83bf02b60d4c1b081cf12010476343805302c60a441fc841b0282002c09f8c8f023a08e41378123030a030c2e98083021e0b0c20d842d09da2a9c1918316823b014c081811d004a310a08ec05302c61a1c1ed813f07f2102421181410026061406084c7023a31b409f8ae315c22b6457282e5004e110a149c06b083610b4149839b0732177c07984ed066208b45b042938a622dd2148c1630d0e014c0358141027e0c6c13b828905220cd40c042918d0e014c0b1831b0512050409f8291030907ce0f986d48523345c0358141027e13242b382010301058e343805300d61b7c0978670828b137c358406b883601ac0a2842d02c608a42768143027e02340cb812d05220cac5c04291883610b42768143027e01ac046829106d20cac4e1416380d6099c4da8141027e23ca029c29302c61834029806a85a3050409f818482c70bfc035826702c606dc168801300321c7a168c687028204fc17f806b050a0b4449f81cf0da10e3e1fc838987b2330a1b9c13906e50dde34686d909461b2a1b9c71d0d3a128c37e436b84de0c321b4c10304e6310a194c3db0016006408a83290be502ce059819f104d0d0e1e384df0bda170a1a0c27713810816090811f074a081215bc1b10bd60c7a15ac2b50eee04d43dc42b5825204bc3c5413387a204ca000c0010b7d0aae0008b2883ff0c6c0ff41db8622076a13ac8ef117d05860ab816083f320bc25841b584de06d20f4c00103f10706140840e830707a426c412d825a1a8c0c1826704e60bfa0c1c183028604fc0d680810c41060e17f8163801600743558a8d0506058c155414584ea0ad2096c6a30c4204fc0a1808d05fe05040a1813f04ce26d4250803f096e188404682b70a5e1324096828503820614340867f06721a0a096c143028a009412a8291030604b215bc13f02861884046893f056d07060a082d10532131451a81bf131d06f60e08a91037a2d4a046c27301190cd647b822c8603111401442ff85261b7a168c33500d50ade33881290c990ad625a89b485570a0c19a4201840208b2149c1350c9909ae0ef8946846f13dc28441f38d3a076435441cf899206120d1c14102860a2c0e740f581ea2dda08cc3e7023101ae035868704522602035c06b05021b14149810104d614340d1806b050609e435f86a30d56097c0ef818b046e15ec0f9429380d60a14338426b80d60a143388727003a04c409487210c9a00e44ad41c18976071c0e081bf1509068e180806b09b608e4295852307be1afc2708714833b0d8418a406b804a01ac18d800b0032004c0a1814504d6095401580e9012d04b63148653025a1a0a07ac0f50346068458d40f594ea067c53b406b80d603d40ce826904ca0a4c168841b085a04fc27686771702067c59c42938836002c00e842d027e32c42768ad505fe2a7c0cf8aa8833b0a6407ac143028a067412a8103020a03d43298629025a14bc34140f5833a0a5408181050016004c00e8227196203d44844257856e137c15a419d85262604343406b807e310c132806b052626041a1406b853609a413284290836002c00e842d01c20e3c276806b0c5e0d043148227033a0aac25c8acc833b004c00e80f5152901ae132838f003a09a400580e10536095c0a0813f07120614113839100d60dcc0a0814300260064094819d131a130c1eb81d107e202dc0608602833b106c21684ed001600645668aa506d206741b5406b883610b4276801d00160384214801300321af434481290cb6289c15580fb0972025c35b837700d618e435c4391803a002c0708429083604fc00c81290722196c34482ab0972025c35b806b14e50e4620d842d09da04fc54e8a9b06d226321c4c2650cf61a141c48676871f09a40a0813f071e06143418141027e06141c841cf8156073a1c7c29b04d2099412b8487076e089c1e083bb071e04dc32383c714b6147a1e0c6bb0662190c38e86c307a6077c4b143bb826e18ba1dbc2690d060e4609b8628871f04dc1a0438982520f4c26f865302660aac33f43738c561a8434583d303be137c4b1436b812e29b21b4c129026e0cc415584df0cd50d1658f8b5f033a29e21a1c29b083605040a1842d0cf61a1427684df16822d845d084c503a22e940df86788683137c32343358286051413389b513560952198c6bb09be1c72195c61d09be182a029c2670016050c09f801900a626d2194c27301250c8e1918ab705d62aba191c2e105ca2ac218dc1030a1e09dc621430186021afa18bc6b509be1bb2180c4df0e4d0bfe34484df0d410b4633d84df0d090b3e1f783f5113d0ade35e84e10e250ad626e86b8841f077c10742b388ea1652157c73906721cda0eac1d5122206220b1c00104a215c40d684c502c50ab614282fa8557) (ReplayFast.packedGroup 6 0xa144778273016220cc00380e1145d07de1fd8285024603b4477810511da012c4198c59145e0ea40fb42bf82721d92073c1370e5d0046008800501cd032600b80c91a1907fe14581fe854b021c00c401b8036259a151c2850385006e2f1801b0b8109b600d853283ab09cc14f41578516041425b826d031a055c64588350da2022c03988d303a90a860d48c710be509ee137829e82a309ec42240f584da03d40a884ab0e610a7e1ed81c5022a00c4149c28902c6017c2fc42918502089c0e1425f87ce17a2125c8fb0535010e297854e8037006c09b8042840b0a141fd825f09e5049e1fd806b024d07ce03c80890031068e1fd834907c2040c0908c29040e01ac12485f081c70fec0e48121040a081a00dc01b0e46193c07183c5049607cc38240e381c6193c0d1824a851f0fec279828518a6345c12fc00b0245068e09886730346188a125c1390dc10816038806a81c7038c38c409187da02420d1c5770e0a006c391829f054a0fec27981430e1a026c38b8339040a068c2d14247861207644b8422586a203b40698cce840b0a8415183ed066507ee10281c9814e028c00c416582020a241f0811f185203ac1d7802d02ca06d2080c0a71a51038e08080430c9e04c415082a507d60df42dc85cb0b6e17dc2ce813903921b8407181f38aee188a071c70518a601a46988d1704ee0f9c15082a507d60df42db859d06f6006c14f82a3078a0c2c2508527197232144f889ef01c5072614f82a30392199c336865d0c0a0f841e3857712fa3164330865700d2128c18541c983921b4c36d860f0bbe0f1c4be86b30d1e097c184851d0d9a12841868083035608e446f8c2883930fac0f983ff039218642bb86f906721c220f9c3c5078e0a3a0e4c3e118b209a406a8623005a06e605380c0836b014c59741ab814e08920a1c269050a050a0d1c5ad06b1040600d8723054a0a841f581390786193c31186e10aee1c14386833907fe171c2d2837c80871c8c00dc1ab0202068c021864f065a09a4034801b0e0a0c34311401b853e0a94151801a835707cc0da83f300860f3407f81a3053e0a94150837d01c616dc28685ad0e5206ac1ab41b58ce604040d1804305420a8c2e6809b048e1c32080c1a30a5e1bcc0d18043036a10241f483f90e1a19cc19b81010e0a03a40dc8728836b0f5c38683370e09010e02186e103f61c5c32781b50e520ab40948672836b0f540e487190a1a0f4c0da83f10ce507ee38b852f0816177c1ed8ce103920a7c15083710c4e0dbc360872909be2bcc0dd8bb083e71c640e4c24b07261c5c0d181f3052224fc0e4829303f61ca435284dd026507ce12583930e2e07240fd82bf03e619b20fdc1fb07ee0f6420442bf82520722149c3f705220774382429184960e4c38b81fb8392068c29681f30e5107260d183f70522068c1fb82bf039218cc19b863a8393092c1c9829f05460b44149863f0c0207ec1e481c90b62168424a830680370f24183801b06b10b460d183f705230a4415fc3db07710a4e0d183db07ee0ee2148c1a307ee18dc29781dc851f1c042bb861e8393072432441fb8792068c14f82a50546175426b84a109b607ea0e4c29f054a072212bc2f30039092e0d181cf8a5e102a0d1c6e10087010c09a864e81c70a9415081a28087092c0e780e30e0a1c5c2da812f0ce6188c1fc830d0a4208e409280db0086048a126c5210106349a125c24b049a14a4394424d8c8a1ca2125c0e30e09089605180530a4108661eb8cb484130b4c6378413000a0b0a071c0e318ee086410486730e5214341e785b5036a1c6210cc3f90412038c28b42098e2e086429482088433038c17c829f05422f245f482c1057e0014651421589c6326a071c0e3042a0e5a071c623026a193c09786730bbe1b0401c8c4f14c21ca435286ad079e137c0ec827b01c508561c983f70e2e0e24104c1cf0e5107ee182801b06ad068e0d185b706f907ce1e9829f054a2d3c26e8c9a83c30fe41ed8408836b040415282a307e616142db81b4839f0a7c15284dd0796326c18941b9879606e20e4c4dd07960d5a0dcc29f054a0a8c28684dd16160e8a0dac2a505420df20d5c4db09ad05b61ae839d06bd05560f0822502aa05b400c41a587c2014c1bc41a385460a942c2418984e602046204165805a33a4033416387f203bc0914161850e089c125415b820606e41df414d84ee1502070c01901c2039c03b89748017002c104414780160a3a0a2c00b0429050e005824c8283002c10c402d801600b2047c00b011d0036005800c827f002c0e4413d801606d2077c00b01dd04b600581a4823b002c0c440fd8016059207ac00b02c10286005814c80e7002c0a3406b801604f202cc00b01f9014e00580a0808b002c039404380160162010c00b0089007600580428033002c0104013874a048a005c68700a6058c310801305221a1c029800b0c420ff40358143027e0234214841b003a0064137830d09722dec1b983768033106c21684ed00322e0200ec3fd00d614c200cc139028a1b62005c1630d0e014c03580f50016186c0a1813f011a068c0f9400b82c61a1c029800b002701ac0d1812d0dbe0764355400b8d0e014c0358163025a065c0a0800b0286004c09f8019003a03cc0128181045a06ac145815a803b1a1c029806b07b6058c1fc8409025a065c64781410016)) (q (ReplayFast.packedGroup 6 0x50e1f883d50a5e0e5c205413d868e0a8a029c34907260f541fc8453055202b4058805306ea06d2084c3fb02f103f611385fe81ef08f40c988b2810f021c16940e78f6630dc26840e384de1d24069802d022d02e616b80c0810f07b423d8c6903a500862958020802300dc0088139026221cc49687ee80c3143c60d8086802304e405c803700222254439889901c6215c09885df0fde1da44498061044620dc0dc886681c7004401b88950172198c4498343026213dc3f787690122219a05cc037026e1e9a048c10102ca028c07e81b500a608ec03d802d01de336a030c273010223b405c8110806f04e401b8765006e02443ab801101ce1dc41f580610eea26bc14e40918022039c3b883c504be1dd404887610bbe1dbc4d7823481230fac2e185fd0b6626bc1ff406198a60f9c13488b300c2273448d814d1a2e143c008810307fa14ac2b38c8501220a1466f829704aa084441740918a5603dc582408d850a02042c08a2f074a23bc63e812280ef02ac0644037802200dc03b887f011a21d469683c506720ffc2e485cb0b3a14e409e88630122314c03482f109420d0426d82368123220c048882b04e602044be81110212038a09ec3fd027a20ac04888830a1e021e6298d31010e01c407782a681930a24064811e827b306c139808112fa14c4088839505fe042647680b981a602860e480b8811b04c401b87e680ef00dc09b87a2806f0234098801100ee00dc48f866f021204f405087ff0fb21f2c0dc87f6827b19bc48f813105221ef401b81f70f95042648f803702621f1c3fc80910fe101de09883c500ee0fac084892d08d6050c09e8849114221b419c84f704fa0ffc2e3857f0b4a083c1bf88610bbe22a209ec46b027a177c0de8339012208d441d41bd90d2226c41c81b989ee233a09ec46b027a06e40c8414384460a440808191104a04f61f583c5028617f42d983ff06722164331889a821304c41e283fd0212140407c87d909ee2c0c58783950a5607ac3ff410987d604c41408223081e1ffc3eb81090cc61fda084c97d04460f1409e83ff053a17242fb8108827b0a4419c87ba80ef1fec496846b00ed02360088137078a04f41f5808d125a0a143d487b106720ffc2e485f71a0a1e5c0d6cc270f1904f609b87ac81930404075802d0171021e62980711a2e09dc1f38103051204040168053027a0324253830680ef20f444e80911159005627b87d88023004403b8087002a1da2043c07702621fba03bc077002202c40d6808701ce34c412941b384ba077c49d41ad80ee0fec34f801083130c2c4ad407780ee021c00881310e6a247c0e341098f92170c3e04077827201dc0b440b7814a02a400c40778022023448f813103f600de0c680b7006e0a0c0e18c6304d2062403b84c502110646134851b01aa00b20a1c3090b8620a205bc08103210286134851b01aa17bc016404b82fa133a008c011009604dc09887a70fde1da414780e107f603cc44c88570286219c1358892802300443ad801100960284123813100221f32050c1370f21004602581ad125a164c02581ad0a56103c14d8281011a34542b38d1718a623ec2538071004234ac0508011098202dc0de41ad809606cc0d68245048e094e3ba875701221daa123c28507f6048c07688ef005a030a122c131035a07ee3e587ff03ef02443f941eb8bbe339c3eb41c793d61cec39982af053906ce0d681370f621ea4048878e835b021c235804b010e023414283fb11de048c076816f808a030a046c13113f900de1348081011a229451740219a2a12b412f80370ace129c010826918c60a0414d8c5301aa08bc016848b02de06120b1c28902c5068e11484ee832331940c682830366099c0d6407d80fa030a025c19111220644025833b11090646025833d0672221a0c7c18f03220bda0bcc06b024505b612c8252809704e4025416b84b6091a071c86301c6220a090c3e107f6068c03d820681c30fec11280e100f601c40e4806b024103861fd822502d607ec03581c901c1012e02580f302d304c43f340e390f609ac427404b809604c409b87650fce0ff40b487a280971d94071887310e204c409b804b0ef61f943ee83ed07fe0a742e487c30b5a17dc040897d06021f7c26e816d192a0c0c25088e1046229ea025c87110ea1e8c44183ed07fe0a742e4882b0bee160404081f7074e089447681fb0392012a0b5c26f01b20442071c765026204dc3f387a307f6143c68a83e718a634c40ed815b01c505a61fd81030a6214141f3827718a6345c69880e301a603540ad80170233076c18340e1985209140708206806f057c01b8033023102860bb8021002101de0b5818d02f205a463c873100ee07ac05041bd837a071a18bc48d003907a627087f4835b07a40d64183869e13ec0c1430d898e061a15bc1070be9054e19d87668117022c0a982b68617041c45b43079a160d02182c49d00ca0bda180c7cf0b861f9217fc4ef18260bce43c884d09ba212a168c3ed0ed50a961e383c30ed90a8e26e835a81e32ee417682e7174d012e078806b0096019a0fbc84f1a0a220a020c041077d03861d38066802f005c1a885d080ef01dc15240b187f60a2c614812301da0472043c59307f6039c13980b1051606346148123015a01ac043896d022102c607382bf07f60a1409180ed09e602c40fb82a28163) (ReplayFast.packedGroup 6 0x1b61fd80a711c5019e0088120809709f40c7816c808701941b2401585060a6411d8a61008600540368ca70096019c1eb81dd1a2602541d680f9063a0344047407398d631b2033c04b05060a64021806d194e005460e8c6314c2019c639832301b9019e06180c1014a025c0198a61030a31a406680dc80970a0c14c804300da329c00a823b14c200b4025806707ae077400c8d13075a139a025c02d00860a0c00a8299047629841608a5f01f2336c05b80c0802b00541418c6300b603941b8840a802b0304205828318c6016c0728a5f053208f411d80430a020d2c036829b14c20dbc0e38501009601cc24680dd02ca056409480150ff5012e02581d082cf07a409484df09c21eaa0b0c0e506ca101a021c1670bfe089c021819502c213d40d384df11161e320d3c167044e0a0c17d88248087010c0b34195832a059c11180430f2d0656111812902ce29840ca82270f6d06562ff8167838224ac113816705060a5411e830d1a3505860ca81a7025205841138a610f7d069e0ca852f02c2089c2a7878c832b05840c8c227038105860c8829b02c214bc0e04191995e0a1c11d821d039a03020c4c1350ec905de245831682cb05940bb8c0305ba2f320bbc2e305be2f020b2cbdd17660ba45f7414d970a0b845c541418022074a09fc7ed14be1faa093c80105de049a08cc1e9025e0bca077c0ef0efa04d43ed41178b6a0b12078c2e511ad033606682ef01e104463d181290fcd03be09781290f35033607882eb05ca2eaa055c24f029902561d38ce2811b084409a803680ef081443f406d80b6077a016c0350185005e07083db07f2143c68e895b0312314c08c8016803f00ac00f824f047e00fc25081af012900360a08121048e033400680c1011a02ac053813f02820e54036400d8186040403b826912860a1403d802d010201c4077800d03ce0654212841d09fa0592036c191050a15dc0a08269026e14045fe811100f600b4038800d034e065424f806d082a107460882c702ee0b6c5e38b4d17ce0bf416e832704950446088811718fa004a066c1410241003614282690206096c4838123019a003412a83a919c1096e1428269074a0ec415b8ce084b3112c22884d080431ed466440118022008212bc01110b5094e008827e8497004419f4245802221da11bc01110f908d60088896845f1d7456a42258eca04bc39e4221910604bc09a8782843f0fe42fc8699028900762888513003906861a2819f034229c210dc3db0e9108560288c44842300443d741e983d21f4426e87d483d3137c0f441fb83f62fdc1758bc483f70bbc4de41f7802222320e9c011115d07060088822836700443fe41ab802220fa09ecc99027905a6008885e82a7331c0918239116104e6008886a826f004449141318022211a090c0110ee503a6008889e806f2204008c139026e03a40088131036606ac01b40118022074c3b581530022074c074812105a20c640d5412183a6164a008c765002205a40d580e903ee21fc09080f310f609ac10a40e98382084400881fb01d21e8a0e0c77503821d9210ac8630ec6074c3cc42119106074c3d841898a1e06220fbc1f7057d077e117829a82b3077c3d64113998a0564089419b850a066a107c23b043d081627b8862823f31bc0dd8051023d07de0fb8205002204c409c8137006e15dc1b587ce806f00dc3bc4205835607de0fb8663002204c409c82050aee1f9c008857710f602ee04180ba840b07dc09b81b3878e34142fe85b30f5206cc3d241fb9a3a00420fbc137002207ec2bb81f683f704e444181370272004468e87a282f30f740bc413d879604f200bc107002d07de07487b083e3105c22784ec83d7085418441df89ee1e620c9c1d90f0d01d604780c2806f07bc01b40678326029417a807500cd071e6358594824f0b945f0411d85160894465811d0a32049a01bc1ab0262004401b813703be164a01bc13902620ff439a81c7006e1f6a0efc5770f09071e1b58780835b140460a41ab835a06ac0ef81d3038d06ae09b8796817706ac05d41df835a1d820e3c1ad0272213a0dcc4f70ec506b609c81370372077c0e382850359077e0e381d38aee00420e3c01106d61e8a0dcc13702721d940dc81c181d200420dec4f710d106e63b280110372155439741b9802209940de81b90e5d06f63b881bd0eae1dd4152876f04c204f464c8b78837b177c39741b987ca3384102811683670fb419d83fe81af03ac06b401b8926006a0c7c1df04ba162c0c7857903e1066604180c2831f14342c4858b09f217dc0cc4121835604820b9c31f19060aec12b409f809a31fc04f4061800e1532010c0610042306c0d9414d831e0efa030c88102e6306c010c02101d2220468e817280430084030852b049606ca030c881037a04d401088970f5e018407085df10d6140445588a7072a16ec567888c81ab2e4c1728b9a804320fc0a680d5004206ce496885c804303a42958c630a9e159c010827909b6217c42388a7112e09740ef818b03660f240dc414d838221aa06ac88102e620fc0de866f10be06f46988277029a03540e1c1c90181053644081c1114e211c435814d036506f60de888083830704440817300c206f609787fc82f3023c0bc41b98afa0e842c3839f043505e618f8321057a0bd400c4173826a1eba0b2c173044105362bc858b02d9))) (q (q (ReplayFast.packedGroup 6 0x6542648b5f087e00a201ac06b0a0200d2024c053000217140e28079015a0f9408a83f9020632d402a83150196012202ac05307ca000414f800d045615540cc81150b8a071403c81470e822b7c063806b00aa0282000c05303320fe411c812511de017404481f3052600044ab402996b62cec0148b5680bb09bc0298ccd04720fe409180c701b623bc13b8125047a06641f28cb503c2071c24d80f304a1014e0e080530436034c06c81c300e2014c10d80d904f609bc0e283db001a040c125805d02a622c404981f916ba17e40318249070d01c6029827b048d01763a08cb70551014e02980c30382014c03d8071015a0034149822b02c6092c1ed811307f203040e4805d02b6076c03940ad87b609241208145022901ce556800b15cd0176407819f15b6002c54b4053849607041ed800d01f61d040ff82a9042e0a2c07b80ad00e6014c3b8805d12d2028205dc0bb027d01760da805c80a7003407d824b03821d0410b83db01ee0a2c0ff807301e6014c11582a1021d017602e80e8821f13bc3ae824481f7092c0e0815301f601340a583db1162043c0068233154503ee12581c102a60f6c1fc800d024a081c14f81151166246c4e6822b01f6257c1c98b5c82a70f6c1fc815280bb1d2c02e874681d31d2c1a387470e7e1d34074874281b732041b380da829707042f980c7038a08f411c83f907b6081c62981630496003465a81e10092126c12880f3038e02840798cb50ba60854265814b0b29071e18f831d099223140e380cc84a303ec1c9838b0eba07920b1c00d0382058c14f822b07b604540e280c100162b7a0b1c1c1001a094409280a302c601ec06142518456030c0878aa28497092c2358120806b00d45b1424b989e1d3a123c00d046109161228b9083e307c45b441b183622f0a0a6cb85029a2e2a02bc2b900ad09160a68b8684772edc0a68bd2827f04fc5dd4237968a05345a3421d843a2ef20f8c14d16d9054620980b8827f05345eb410b8b1e1e3a05dc15702f62eb201cc03910fe0f6c670852f07e209a414c840b050203e41cb836f031e07ec580403987b61604085883d025e1fec33780f102a2211445681d90072228c1e58270807300e43d6812f027e02ec3fd413f92fa14a43fd883d112a22b4337816b108900e601c83d506aa1eb44be81e10bbe102c04a824d025e1fe43f887c70fa6137c09f84a30312302c0f88c06807300e43d6416d82da04bc09a877e843f04bc3f7421d829a05ec5ec421987b6038a109c15717c508160a68af483f7055c0bd8bb483cb07945ed814d177d07de0bd8bfe83d7220c40c84a31009079e21f8445177507960bd81571761078e3fb8129025e1e720efc1a9018504f611b813d048907460338b64839f13bc0728ac8836305345ef409f813e03020d6c25913b1069e0b484df03a506965e0814d17b9065658b8195163204740014195800606540ab8b128343001416241958ba62b620c7c1ed01810636600815717d904f609e8b7882e311040b880cc802f0bb400b4189866e005a0bdc2eb002d05ce174801682bb0b9c00b415785ca005a0a6c2e1002d049e16e8016823b0bbc00b40ab84a202aa06dc0db043d03de0c680f681eb0e24008403980720042078c38f002103a61e481ea81ab2854045406780ce14c205fc0cd0ada133a050c01704660532022c0450141019603280be819f0acc06040af980a0042052c14d002d022e0fd8016810f005c0c482d9064501661ec806680970b2c00b403583721dc2000c0170cde0a2c0828087015e000405283d707e208c411680f50096022c6378501072e177c0f280cf00b205cc65f8035019a30840bb40cf897e122c24240b1833e2872045c0a500020f5c1f8822d023a19bc0b2404b84320292000c0a507f20f5c204866f0242021c057804b18e6053426484c7004a02b4145810507f20f5c1f88cb50246158c06a823d03a2000404580b10be60c5406781f281170f5c1fc828b02ae022c0d88109061e09d206ac087009602bc639814d07ae32d42b183f107f213242638025051604540588157189a05740bd873081630534093866f01621dc428081b901a902c614581230cde04140588383006a0652025c0af0516012c2b6811f00e6132c1fd823d0966048c14a82d519fa14c2052c66f0241012e078804b1715021e14585f90cde02940c78771010e02dc28a81370a0214c45fa82cb01d1063e33785cd024105360c7814c832b0af459a82cd03421cb409a8750831f0bac1728b828287169c197412796b60b945ac40e1824e005a06ec53f116a0336066801680bb0ac400b405b86f206942c1404b85de0b945c74017802e21bc0a181f701ba0a141fd8a2b01da13cc02582ad039e03841c687670392008c1c5837b0a5e016c14d84ef01ca078c0ca8abd00ba084c55040e18a5e297a025c18f002f298c06e81f7002e29843b34017828603740fb828d01e621943b38c4f0b6a038400b822d09de078c4ee884110aa20c4025888e832b2b5456b85071595050e0fb80dd032a1e9409a814310dd06560fb83db01ba00341fc876710de1a7c627884110620e24447840502d60e5c05d8884831f21bc00680dc8313062455882ef1565062617682eb158105b63f081290f3d05960c4872e82b302dc04681210a2a03842ef83950a6204dc0d640b780ce074a052c3fb0b35) (ReplayFast.packedGroup 6 0xc0cf8467092604ec0f3814f0ab209b426a81e506c60274484405b8002021c062805d019e131c02d844d116a123c0cb847703e208742b7823680b7177c0f78001098e031404380070006079c060801703e2283402f819f029e025c2ac87c5016a2614032403d800201740628087019e01ac06f8063076a031403c80ab000a035402d803d199102ae2ef800100c60ed4003806b012e03840558c2281c3018c226803d091d037e00080070396132a062c001000e00b40618c2f004a01ac03c83610189021e0008007004a01e403580c3010e0d84617802d018b0b0c20a800f02ea0efa04cc06d031d021e000805d00da063c04380c300da033404c85df018a08c406380d7022102661198098810f030c03680050062021a067c2330299026606280cf08ea01b424784470131035e1cb80cf01c203ec14682330bbe0ad406080a701ae072406f808681f7033c06240e1851a08c406240bb805a0b1204cc0bb013207ea062c17b02ae2e0a04cc0bb0132133205dc0c119e2055c009808b0182131c00b817b175e009c59083250406347c5a181970add009e013819f016615bc0db8b43130a05f45c1408b82f6055c5b34017818a055c5fc80170176022c2b18ac2818b022c00b80bb17ae084c2b18aba80e301c400980c3005a0d8418a8ce48117005c045811d02ae2faa045cbff02ba2f5a00bc0c50116005c0fb40d380da057c2778181030608b2062ccf9011605ec57d408b8116031460682d5160d03160628a1518e6001406940c581162f2c67c8af08117047404580e101f603141b78ac281f704741c58afa81c304745fc40c598de0b4c20981a0811704745dd407980e20002037c1a502f6055c5d9401180220302027c107069a0c52008c08b00aa00b4061805f0876004403c806f009203841d984c7018a2dbc5f18be501f62d2402782ab0a962c9c0db8027016503ee045843b17c62dbc2b7819f164e03ec5c640c58116004402483b300f210ec02f802d02ae2dc45fc8bfb018a2d2c2b7819f00062e5c07dc17f0a7d031602782ab0a96000c50681b70165024e5eb8bd9018a2d1a008c06b002206a2045c08b006a03ea037c04900e6063a00ac22109ba078a007c103047e093c03781af001d000604980fd002a1fec00081290f59005607f810f053600541138820802b024c07e80ff002a063c28081bd15ee024c07e80ff002a055c57f410f8096024c07e80ff002a063c57c40ff81260454049810f01fa063c08080ff0312044a08ac10f01fa1f9a089c1290f4601540358095049a21ca087c0fd025e04d43c2812f00aa03f40358095049a087c3f9828d01fa063c0c480fe821b0964161410190ea04bc3f940ff97be012c04fc00102d9005600a809e81fb019c02a805300d60e5a07bc34d072d0356004816e80cb08dc669821c800f03542648065000e01b43d980cc800f132403280070199022609a872e800f03541cb84a1007e01c40228025000e30f2032c06505aa0352032c0fd01aa011426480f701120334250803f004a01941c2408981fa03dc264818f0199010e0448043036903f607b84c901aa01c40228025019a024402e822481ef017406a8071183230bc3d980fd06da0894549820b0245001e1b0800701ed01960ed80651a4902460828091024601440f6828b16460e1206ac4c901c2022c06a87b281fb00b461e40d58102082406a40fb8476055c0bd8ba881a7112c06940f79a4a0efa01cc7450256064c3c4400180720002078c219000103b60ea800081d305840004015802a0002071cd130001036e13d800081a7045c0004095812a0002065c21b0001032607e8000818f0a4c00040b7853e0002056c1e10001028e0ee80008143289c000409b8bf20002049ca5f000102466638000811b17fc00040898be60002040c5b5000101e665a800080e70fdc000407188020002036c393000101ae1ea800080d314a4000406787f2000202ec52f00010156205800080a710240004049880a0002022c403000100de1ed800080230f5c000400d803204240358988800300040228211006e02dc00081b304a600440908577059e00040d981210182030c04d80810236155c0064037806e08440008045825206ca01bc0110522070201ac475017100460008037025e06ca006c011035500060228121000202dc286866f001a084409880ff04c60f4c09c80c300d200d40c580491296154c086404983820a146138168806b048401a84f3033603b40e4807d03550116000804502b208b2022c067173e00d409081d100ce2e74036866f026201241c580ed172a049c01b8b8903b200b402281aa8093019c57540358002140409b803500ce0e6460a403580020a1428081370732047c5f3815717f900a60fd81b0802700b466e4011861208d2000c12100220004048808c802306440088001012208441118289188e05040098295005213d40d3888a8053040410780eb00e9004e0d58235034e04ca000c013000200d428a80f30051004e01a80010422088c0798263026a04f2000c28900020484064810101460124071815501d6004a024c00d01e600d428a84ef0a62095c1ca8c12806b048407881d28053095c1ca81ce8003070402981990aaa0f9417c800d000217140e2829f022a01e40a281470486012409681e10462050c3a08171006a331c02880cd190e)) (q (ReplayFast.packedGroup 5 0x7407a8013000200840f280c101860024264805d002e007c011801b002a02a42358745025e07aa011c01f00ba020c15a401f8022017400080310149006e08c80f10029004e01a800f80020334060856d0186004401c80bf099601142508007007e0c440264001802630bc000801d0022006c0228007004a00b40ef80c30182132c1618361060a003c1df401b802630bc008800101ce06b408684cf00d6001405e8185039a008c03040138186020c00e80250026000401680110036067418a89c70065006e06081d70036007a00ec01100e601e403a4013802202640a880ba800303040008011005a33942258013000a122c00e80790ac6030c038804f0036023a000c0010025021e0bd8b20808f011c5848af302e62bf2031c38b012101560c4805480af0bf402b404b8056018c3b8402b859200ac03a8011019a0dbc019402b80ea004400282c9009600240ab802b010a030c060804b0592002c02d40858592131c2648ac51556005c0bf817d000602c411b404b80ea0044002848d009600b4161404b80ea0044002848d0916007403c80c3033a041402a804b010a017404f408580d601e4029406380960152015c00100e9007e083802b011e007a02ac087010a015442c829b0452208202ac08b010e01541cb80630f52025c16a80a102521fca04bc097011607bc0438055072e018c3d4889b09c2079409484ef125a1fca04bc05501160e5c03980850146039a045c08500021daa043c085010e02b408040878f5204d443a405580aa021602e808510ea04bc09a876b0fe61ea423581990cde20e4448816b1085021603488a080ef0d4407b4075872e0042037c05d099d01960f28cdd031a057408e8bda80c700dc02e80e280b7016c1028aee80b7055c0bd8aec809b00941c2404783d2059c094879309ba1e5201ec03d171604745c7403d82ba055c5cc403380662ae40ab8ac0807300141cb403382ba047455b4031800a011c1184005800a1d3a011c06700a5002604581f0800b03040028009020e0ef401f84a113ea05e400dc04d12110026000805d001200940028079018601d405380a9033a026400280c3010a037403f807901ea066400082f900da033426484c7165a01bc00d808b0072008a004c0990002009400282f900f201b40358009069a030c1df8083010a03740278311019a131c02e80f5165a01bc00d80d7004701dc06381108037005c066800303e2283410e813b03ce067c233801b12ce134c26a85e703ca14dc2248ceb09d90016036818f01860314066803d000201740628087000e009403c806d098e2cb406781ef00b6001401180310066005c0f8821d00de) (q (ReplayFast.packedGroup 4 0x54002800b0192004a00ac00100e61dc2009c001000a01cc03381b90025001600280670005004e28080f900962bdc50a8c9100dd001e003801680230004397400f80021d92006c0010111002e000874e8013000c002c001025e1d92001c73d0003000c00e80110002040c01b802501860304041805f00f6014400c80770081000600180050002004406180c100be0144004818f05aa02e4634806d0702107c2098185030e0c9400c800b01ca057c278800d015e011a005c1f503fa0342004c0350007000c00080cc8007000c005807506aa00ac00784c9098e004c00080090182005c21f8057004e2eba009c003000a000400d80148007002c015800f0992131c002800117ae2f640098003003705fc052401380022e9c5b68005005e02cc0df8013168d002e007805d0992001400080090186030400b805f001602940bf801b0042007c41b402188d6124403e810901dd006e00280010022003c06180a502fe00842648017001201740348045091a305c0418c2100fe05dc06981ef0036067c21f810b0291008600080130009007e0cf801b800600560ab808680170004002800b002705f4052400b8002016c06080c30002001400580a502fe01540008009001e1324263800500060214049400f800200a2002c001002600a4008800f000a) (ReplayFast.packedGroup 3 0x100061d8c00580c900120014000800b0192003c082828901e623bc091809b0ee203ac3b2800d00a6012400880ed01b602dc3ab87610482198c3b7804303e61da425180068023000400580c902c9003e00080130ee9000e002800100060174005808d0026014c03581a300760eac01b8229012a03a4117400380020014007820d00061dc427b8135001a012400883970a02177c025822d172606ec574400d806e0032001c00100261dd4007800d000202043b78005000200dc01280490102003c10684dd04d60c4c09787610bf6000c065853900c603642858065090e080401e4013800a01640348052800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18844 : (runProg 6 (evenMask 217) (s18844,get4 s18844 0) p18844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h4 h8 h12 h16 h20 h60 h63 h64 h68 h80 h88 h100 h103 h104 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u11 := (R u16 (R u12 (R u4 Z570 4) 12) 16)
  have u10 := (R u16 (R u12 (R u4 Z576 4) 12) 16)
  have u28 := (R u16 (R u12 (R u4 Z582 4) 12) 16)
  have u44 := (R u16 (R u12 (R u4 Z583 4) 12) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s18844 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5313 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1349,Z6560,Z1349,Z1349⟩,⟨Z2467,(R Z7805 u104 104),Z2467,Z2467⟩,(R Z3979 u8 8)⟩,⟨⟨Z287,(R (R Z5746 u63 63) u127 127),Z287,Z287⟩,⟨(R u93 Z1580 93),(R Z7087 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2616 113),(R (R Z4282 u20 20) u103 103)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6154,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1940,(R (R (R Z7376 u11 11) u64 64) u104 104),Z1940,Z1940⟩,(R (R Z3048 u124 124) u127 127),Z4615⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z6402 u88 88),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2217,(R (R Z7686 u64 64) u88 88),Z2217,Z2217⟩,Z3575,Z5068⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1412,Z6596,Z1412,Z1412⟩,(R u113 Z2513 113),(R (R (R Z4046 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z323 u8 8),(R (R (R Z5837 u63 63) u103 103) u127 127),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7224 u10 10),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2734,Z4362⟩,⟨⟨(R Z772 u80 80),(R Z6200 u10 10),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1974 u104 104),Z7522,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3204,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z1111,Z6444,Z1111,Z1111⟩,⟨(R u45 Z2308 45),(R Z7724 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3675,Z5143⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u93 Z1488 93),(R Z6636 u44 44),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2530 49),Z4164⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z6056 u88 88),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R Z1760 u100 100),(R (R Z7266 u10 10) u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6260 u11 11),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7585 u28 28),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3352,(R (R Z4785 u8 8) u20 20)⟩,⟨⟨Z1158,(R Z6482 u88 88),Z1158,Z1158⟩,⟨Z2329,(R Z7746 u104 104),Z2329,Z2329⟩,Z3737,Z5209⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5652 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1509 29),Z6684,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2577 49),Z4219⟩,⟨⟨(R Z506 u76 76),(R Z6106 u11 11),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u4 Z1822 4),(R (R Z7334 u11 11) u88 88),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u60 Z2962 60),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z936,Z6364,Z936,Z936⟩,⟨Z2164,(R (R Z7640 u28 28) u88 88),Z2164,Z2164⟩,Z3496,(R (R (R Z4837 u8 8) u63 63) u127 127)⟩,⟨⟨(R u93 Z1281 93),(R Z6528 u28 28),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2362 109),(R Z7776 u44 44),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3811,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5318 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1355,(R Z6570 u104 104),Z1355,Z1355⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7813 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,(R Z3994 u8 8)⟩,⟨⟨Z291,(R Z5772 u100 100),Z291,Z291⟩,⟨(R u93 Z1591 93),(R (R Z7117 u64 64) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2651 u20 20) u56 56),Z4318⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6170 u10 10) u11 11),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1948,(R Z7385 u11 11),Z1948,Z1948⟩,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R Z4623 u103 103)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z6414,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z2223,(R (R Z7696 u28 28) u64 64),Z2223,Z2223⟩,Z3614,(R Z5074 u20 20)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5442 u63 63) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1450,(R (R Z6604 u44 44) u104 104),Z1450,Z1450⟩,(R u113 Z2517 113),(R Z4126 u20 20)⟩,⟨⟨Z332,(R (R Z5852 u63 63) u127 127),Z332,Z332⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7237 u10 10) u64 64) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2763 120),Z4402⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z6212 u10 10),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1984,(R (R Z7539 u44 44) u104 104),Z1984,Z1984⟩,(R u120 Z3304 120),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z1138,(R Z6456 u88 88),Z1138,Z1138⟩,⟨(R u109 Z2316 109),(R Z7734 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3690,(R (R (R Z5171 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5586 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1492 93),Z6656,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2550 113),Z4183⟩,⟨⟨(R u65 Z440 65),Z6068,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1765,(R (R Z7275 u10 10) u44 44),Z1765,Z1765⟩,(R u120 Z2877 120),(R Z4516 u100 100)⟩,⟨⟨(R Z905 u20 20),(R Z6272 u11 11),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u109 Z2110 109),(R Z7598 u44 44),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3363,(R (R (R Z4791 u8 8) u20 20) u103 103)⟩,⟨⟨Z1187,(R (R Z6492 u64 64) u88 88),Z1187,Z1187⟩,⟨(R u45 Z2334 45),(R (R Z7753 u44 44) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3759,Z5220⟩⟩,⟨⟨⟨Z247,(R (R (R Z5686 u63 63) u103 103) u127 127),Z247,Z247⟩,⟨(R u93 Z1529 93),(R Z6700 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2587 49),Z4236⟩,⟨⟨(R Z511 u76 76),(R Z6122 u88 88),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1830,(R (R Z7351 u11 11) u28 28),Z1830,Z1830⟩,Z2989,(R (R Z4560 u100 100) u103 103)⟩,⟨⟨Z968,(R Z6370 u104 104),Z968,Z968⟩,⟨Z2174,(R (R Z7644 u88 88) u104 104),Z2174,Z2174⟩,Z3505,(R (R (R Z4875 u8 8) u63 63) u127 127)⟩,⟨⟨(R u93 Z1293 93),Z6536,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2382,(R (R Z7781 u44 44) u64 64),Z2382,Z2382⟩,Z3830,(R (R (R Z5276 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5330 u20 20) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1389,Z6578,Z1389,Z1389⟩,⟨(R u49 Z2505 49),(R Z7828 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z4012 u8 8) u100 100)⟩,⟨⟨Z295,(R (R (R Z5795 u63 63) u103 103) u127 127),Z295,Z295⟩,⟨Z1639,(R Z7169 u64 64),Z1639,Z1639⟩,Z2681,Z4328⟩,⟨⟨(R Z718 u80 80),(R Z6182 u10 10),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1960,(R Z7493 u104 104),Z1960,Z1960⟩,(R u109 (R u93 Z3150 93) 109),Z4656⟩,⟨⟨(R u93 Z1077 93),(R Z6424 u44 44),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2237,(R Z7702 u28 28),Z2237,Z2237⟩,Z3639,(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z6612 u104 104),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,Z2522,Z4148⟩,⟨⟨(R Z349 u103 103),Z6030,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1723,(R (R Z7249 u10 10) u104 104),Z1723,Z1723⟩,(R u120 Z2773 120),Z4426⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R Z6228 u10 10),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1996,(R Z7543 u104 104),Z1996,Z1996⟩,(R (R Z3313 u124 124) u127 127),(R (R Z4768 u8 8) u20 20)⟩,⟨⟨(R Z1144 u88 88),(R (R Z6464 u88 88) u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2320 109),Z7738,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3712,(R (R Z5192 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5610 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1497 93),(R Z6670 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2554 113),(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z455,Z6080,Z455,Z455⟩,⟨Z1791,(R (R Z7286 u10 10) u64 64),Z1791,Z1791⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z4524 u103 103)⟩,⟨⟨Z920,(R (R Z6292 u11 11) u64 64),Z920,Z920⟩,⟨(R u109 Z2122 109),Z7628,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3385,(R Z4802 u8 8)⟩,⟨⟨(R Z1196 u88 88),(R (R Z6502 u28 28) u104 104),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2338 45),Z7761,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3765,Z5240⟩⟩,⟨⟨⟨Z275,Z5723,Z275,Z275⟩,⟨(R u93 Z1533 93),(R Z6948 u28 28),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2602 113),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z556,Z6132,Z556,Z556⟩,⟨(R u45 Z1873 45),(R Z7357 u11 11),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2996 u124 124),(R (R (R Z4586 u63 63) u100 100) u127 127)⟩,⟨⟨Z984,Z6382,Z984,Z984⟩,⟨Z2178,(R (R (R Z7660 u44 44) u88 88) u104 104),Z2178,Z2178⟩,Z3546,(R (R (R Z4893 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z1329 u28 28),(R Z6543 u44 44),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2393 45),Z7789,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3866,(R Z5286 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5364 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1406,Z6586,Z1406,Z1406⟩,⟨(R u113 Z2509 113),Z7844,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z4023 u8 8)⟩,⟨⟨Z299,(R (R Z5816 u63 63) u127 127),Z299,Z299⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7207 u10 10) u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2713 113),(R Z4338 u103 103)⟩,⟨⟨Z722,(R (R Z6192 u10 10) u28 28),Z722,Z722⟩,⟨Z1970,(R Z7506 u88 88),Z1970,Z1970⟩,(R Z3180 u64 64),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z1102,Z6432,Z1102,Z1102⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z7706 u28 28) u104 104),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3649,(R (R Z5137 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1484 93),(R Z6624 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2526 49),Z4156⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z6048,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1737,(R Z7259 u10 10),Z1737,Z1737⟩,Z2785,Z4442⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z6248 u11 11) u88 88),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z2032,(R Z7565 u64 64),Z2032,Z2032⟩,Z3333,(R (R Z4776 u8 8) u103 103)⟩,⟨⟨Z1149,(R Z6474 u88 88),Z1149,Z1149⟩,⟨(R u109 Z2324 109),(R Z7742 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3719,(R Z5197 u20 20)⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),(R (R (R Z5631 u63 63) u103 103) u127 127),(R (R (R u4 Z164 4) u8 8) u20 20),(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨(R u29 Z1502 29),Z6680,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2558 113),Z4196⟩,⟨⟨Z502,Z6088,Z502,Z502⟩,⟨(R Z1815 u100 100),(R (R Z7308 u11 11) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2942,Z4546⟩,⟨⟨Z930,(R Z6356 u88 88),Z930,Z930⟩,⟨(R (R Z2158 u10 10) u44 44),(R (R Z7634 u28 28) u88 88),(R (R Z2158 u10 10) u44 44),(R (R Z2158 u10 10) u44 44)⟩,Z3488,(R (R Z4818 u8 8) u103 103)⟩,⟨⟨Z1203,(R Z6518 u28 28),Z1203,Z1203⟩,⟨(R u109 Z2358 109),(R Z7772 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3793,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨Z282,Z5736,Z282,Z282⟩,⟨Z1553,(R Z6987 u28 28),Z1553,Z1553⟩,(R u113 Z2612 113),(R Z4258 u20 20)⟩,⟨⟨(R Z561 u76 76),(R Z6140 u104 104),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1924,(R (R Z7369 u11 11) u64 64),Z1924,Z1924⟩,Z3015,Z4595⟩,⟨⟨Z1017,Z6392,Z1017,Z1017⟩,⟨Z2187,(R Z7680 u88 88),Z2187,Z2187⟩,Z3564,Z5060⟩,⟨⟨Z1344,Z6550,Z1344,Z1344⟩,⟨(R u109 Z2412 109),(R (R Z7798 u44 44) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3875,Z5301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5314 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1350,Z6564,Z1350,Z1350⟩,⟨Z2473,(R Z7806 u104 104),Z2473,Z2473⟩,(R Z3982 u8 8)⟩,⟨⟨Z288,(R (R Z5752 u63 63) u127 127),Z288,Z288⟩,⟨(R u93 Z1581 93),Z7105,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2617 113),(R Z4294 u20 20)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6156,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1943,(R (R Z7381 u11 11) u44 44),Z1943,Z1943⟩,(R Z3049 u124 124),Z4616⟩,⟨⟨(R Z1037 u88 88),(R Z6408 u28 28),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2219,(R Z7688 u28 28),Z2219,Z2219⟩,Z3589,Z5071⟩⟩,⟨⟨⟨Z35,(R (R (R Z5411 u20 20) u63 63) u127 127),Z35,Z35⟩,⟨Z1440,(R Z6598 u64 64),Z1440,Z1440⟩,(R u113 Z2514 113),(R (R (R Z4047 u8 8) u63 63) u127 127)⟩,⟨⟨Z328,(R (R Z5842 u63 63) u127 127),Z328,Z328⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7227 u10 10) u28 28) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2754,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R Z773 u80 80),(R (R Z6202 u10 10) u104 104),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1975,(R Z7523 u104 104),Z1975,Z1975⟩,Z3207,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z1114,(R Z6448 u64 64),Z1114,Z1114⟩,⟨(R u45 Z2312 45),(R Z7725 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3682,(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u93 Z1489 93),(R Z6640 u44 44),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2531 49),Z4170⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z6058 u28 28),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R Z1761 u100 100),(R (R Z7267 u10 10) u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u120 Z2867 120),Z4494⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6262 u11 11) u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z2055 u8 8) u56 56),Z7588,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,Z3353,(R (R Z4786 u8 8) u20 20)⟩,⟨⟨Z1160,(R Z6484 u88 88),Z1160,Z1160⟩,⟨(R u45 Z2330 45),(R (R Z7747 u64 64) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3738,Z5211⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5662 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1510 29),Z6690,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2578 49),Z4220⟩,⟨⟨(R Z507 u76 76),Z6114,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1824,(R (R (R Z7335 u11 11) u88 88) u104 104),Z1824,Z1824⟩,Z2965,(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R Z959 u20 20),Z6366,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2165,(R (R Z7641 u28 28) u88 88),Z2165,Z2165⟩,Z3498,(R (R (R Z4848 u8 8) u63 63) u127 127)⟩,⟨⟨(R u93 Z1286 93),(R (R Z6530 u28 28) u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2363 109),(R Z7777 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3813,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5319 u20 20) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1358,(R Z6572 u104 104),Z1358,Z1358⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7816 u64 64) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,(R Z3998 u8 8)⟩,⟨⟨Z292,(R (R (R Z5778 u63 63) u100 100) u127 127),Z292,Z292⟩,⟨(R u93 Z1593 93),(R Z7150 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u120 Z2661 120),Z4322⟩,⟨⟨Z671,(R (R Z6172 u10 10) u11 11),Z671,Z671⟩,⟨Z1949,(R Z7390 u11 11),Z1949,Z1949⟩,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R Z4644 u103 103)⟩,⟨⟨(R u29 Z1044 29),Z6416,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2224,(R (R Z7697 u28 28) u104 104),Z2224,Z2224⟩,Z3615,(R Z5077 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5463 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1460 u76 76),(R Z6606 u104 104),(R Z1460 u76 76),(R Z1460 u76 76)⟩,(R u113 Z2518 113),Z4130⟩,⟨⟨Z334,(R (R Z5856 u63 63) u127 127),Z334,Z334⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7240 u10 10) u28 28) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2764 120),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R u16 Z780 16),(R Z6214 u10 10),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1987,(R Z7540 u104 104),Z1987,Z1987⟩,(R u120 Z3305 120),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z1140,(R Z6458 u88 88),Z1140,Z1140⟩,⟨(R u109 Z2317 109),Z7735,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3691,Z5176⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5601,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1493 93),Z6658,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2551 113),Z4184⟩,⟨⟨(R u65 Z441 65),(R Z6070 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1770,(R (R Z7282 u10 10) u64 64),Z1770,Z1770⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120),Z4518⟩,⟨⟨(R Z906 u20 20),(R Z6274 u11 11),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z2115 109),(R (R Z7605 u44 44) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3373,(R (R Z4792 u8 8) u20 20)⟩,⟨⟨Z1192,(R Z6496 u28 28),Z1192,Z1192⟩,⟨(R u45 Z2335 45),Z7754,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3760,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5701 u63 63) u127 127),Z267,Z267⟩,⟨(R u93 Z1530 93),Z6704,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2588 49),Z4246⟩,⟨⟨Z550,(R Z6124 u88 88),Z550,Z550⟩,⟨(R u4 Z1831 4),(R (R (R Z7352 u11 11) u28 28) u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2993 u124 124),(R Z4572 u100 100)⟩,⟨⟨Z969,(R Z6376 u44 44),Z969,Z969⟩,⟨Z2175,(R Z7649 u88 88),Z2175,Z2175⟩,Z3506,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127)⟩,⟨⟨(R u93 Z1299 93),(R Z6538 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2383 45),Z7782,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3854,Z5278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5332 u20 20) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1394,Z6580,Z1394,Z1394⟩,⟨(R u113 Z2506 113),(R (R Z7831 u44 44) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z4016 u8 8)⟩,⟨⟨Z296,(R (R Z5801 u63 63) u127 127),Z296,Z296⟩,⟨Z1645,(R (R (R Z7177 u10 10) u11 11) u28 28),Z1645,Z1645⟩,(R u49 Z2682 49),(R Z4332 u100 100)⟩,⟨⟨(R Z719 u80 80),(R Z6184 u10 10),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1967,(R Z7503 u88 88),Z1967,Z1967⟩,(R u109 (R u93 Z3151 93) 109),Z4666⟩,⟨⟨(R u93 Z1082 93),Z6426,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2269,(R Z7703 u28 28),Z2269,Z2269⟩,Z3641,Z5120⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5474,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z6614 u104 104),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u49 Z2523 49),(R Z4151 u100 100)⟩,⟨⟨(R Z350 u103 103),(R Z6034 u10 10),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1733,(R Z7251 u10 10),Z1733,Z1733⟩,(R u120 Z2774 120),Z4427⟩,⟨⟨(R u16 Z787 16),(R Z6238 u11 11),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1999,(R Z7544 u104 104),Z1999,Z1999⟩,Z3318,(R Z4769 u8 8)⟩,⟨⟨(R Z1145 u88 88),(R (R Z6468 u44 44) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2321 109),Z7739,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3713,(R Z5193 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5615 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1498 93),(R Z6672 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2555 113),(R Z4190 u20 20)⟩,⟨⟨Z491,Z6082,Z491,Z491⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z7289 u10 10) u64 64),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2893,Z4527⟩,⟨⟨Z921,Z6350,Z921,Z921⟩,⟨Z2133,(R Z7629 u64 64),Z2133,Z2133⟩,Z3451,(R (R Z4803 u8 8) u100 100)⟩,⟨⟨(R Z1197 u88 88),(R (R Z6504 u28 28) u104 104),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2339 45),(R (R Z7769 u44 44) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3767,Z5241⟩⟩,⟨⟨⟨Z276,(R (R Z5724 u63 63) u127 127),Z276,Z276⟩,⟨(R u93 Z1534 93),Z6954,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2603 113),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z557,Z6134,Z557,Z557⟩,⟨(R u109 Z1905 109),(R Z7359 u11 11),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2998 u124 124),(R (R (R Z4587 u63 63) u100 100) u127 127)⟩,⟨⟨Z985,Z6384,Z985,Z985⟩,⟨Z2182,(R (R Z7664 u88 88) u104 104),Z2182,Z2182⟩,Z3547,(R (R (R Z4897 u8 8) u63 63) u127 127)⟩,⟨⟨(R (R Z1330 u10 10) u28 28),(R Z6544 u44 44),(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨(R u45 Z2395 45),(R Z7795 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3868,(R (R (R Z5291 u63 63) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5373 u20 20) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1407,Z6588,Z1407,Z1407⟩,⟨(R u113 Z2510 113),Z7846,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z4030 u8 8)⟩,⟨⟨Z300,(R (R (R Z5822 u63 63) u103 103) u127 127),Z300,Z300⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7210 u10 10),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2714 113),(R Z4340 u103 103)⟩,⟨⟨(R Z750 u11 11),(R Z6194 u10 10),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R Z1971 u104 104),(R Z7509 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3181 u64 64),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z1106,Z6434,Z1106,Z1106⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z7710 u28 28) u104 104),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3651,Z5139⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5493 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1485 93),(R (R Z6628 u64 64) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2527 49),(R Z4159 u103 103)⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z6050,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1755,(R Z7260 u10 10),Z1755,Z1755⟩,Z2787,Z4450⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6254 u11 11),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2035,(R (R Z7567 u28 28) u88 88),Z2035,Z2035⟩,Z3335,(R Z4782 u8 8)⟩,⟨⟨Z1153,(R Z6476 u88 88),Z1153,Z1153⟩,⟨(R u109 Z2325 109),(R Z7743 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3721,(R (R Z5200 u20 20) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5633,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1504 29),Z6681,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2574,Z4202⟩,⟨⟨Z503,Z6092,Z503,Z503⟩,⟨(R Z1817 u103 103),(R (R Z7309 u11 11) u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2946,Z4547⟩,⟨⟨Z932,(R Z6358 u28 28),Z932,Z932⟩,⟨(R (R Z2159 u10 10) u44 44),(R (R (R Z7635 u28 28) u88 88) u104 104),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,Z3489,(R (R (R Z4825 u8 8) u63 63) u127 127)⟩,⟨⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z6520 u28 28),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2359 109),(R Z7773 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3794,Z5259⟩⟩,⟨⟨⟨Z284,(R (R Z5737 u63 63) u127 127),Z284,Z284⟩,⟨(R u29 Z1555 29),(R (R Z6991 u28 28) u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2613 113),(R Z4262 u20 20)⟩,⟨⟨(R Z562 u76 76),Z6146,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1930,(R (R Z7372 u11 11) u104 104),Z1930,Z1930⟩,Z3041,Z4596⟩,⟨⟨Z1019,Z6396,Z1019,Z1019⟩,⟨Z2189,(R (R Z7681 u64 64) u88 88),Z2189,Z2189⟩,Z3566,Z5062⟩,⟨⟨Z1345,Z6552,Z1345,Z1345⟩,⟨(R u109 Z2421 109),(R (R Z7799 u44 44) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3876,(R (R Z5302 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5316 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1353,(R Z6566 u64 64),Z1353,Z1353⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7810 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,(R Z3983 u8 8)⟩,⟨⟨Z289,(R (R (R Z5760 u63 63) u100 100) u127 127),Z289,Z289⟩,⟨(R u93 Z1582 93),(R Z7106 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2626,(R Z4306 u20 20)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6164,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1945,(R (R (R Z7382 u11 11) u44 44) u64 64),Z1945,Z1945⟩,(R (R Z3050 u124 124) u127 127),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z6410,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2220,(R (R Z7689 u28 28) u104 104),Z2220,Z2220⟩,Z3593,(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5417 u20 20) u63 63) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1441,(R Z6600 u64 64),Z1441,Z1441⟩,(R u113 Z2515 113),(R (R (R Z4048 u8 8) u63 63) u127 127)⟩,⟨⟨Z329,Z5845,Z329,Z329⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7233 u10 10) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2757 u56 56),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R Z774 u80 80),(R (R Z6204 u10 10) u104 104),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1976 u104 104),(R Z7531 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3208,(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z1119,(R (R Z6452 u28 28) u88 88),Z1119,Z1119⟩,⟨(R u109 Z2313 109),(R Z7727 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3684,(R (R (R Z5156 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5576 u63 63) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u93 Z1490 93),(R (R Z6652 u44 44) u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2532 49),Z4172⟩,⟨⟨Z406,Z6062,Z406,Z406⟩,⟨(R Z1762 u100 100),(R (R Z7268 u10 10) u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u120 Z2868 120),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6264 u11 11) u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7589 u104 104),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,Z3357,(R (R Z4788 u8 8) u20 20)⟩,⟨⟨Z1165,(R Z6488 u88 88),Z1165,Z1165⟩,⟨(R u45 Z2331 45),(R Z7748 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3756,Z5213⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1527 93),Z6692,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2579 49),(R Z4224 u103 103)⟩,⟨⟨(R Z508 u76 76),Z6116,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u4 Z1825 4),(R (R Z7339 u11 11) u88 88),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2978,(R Z4554 u100 100)⟩,⟨⟨(R Z960 u20 20),Z6368,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2166,(R (R (R Z7642 u28 28) u64 64) u88 88),Z2166,Z2166⟩,Z3500,(R (R (R Z4858 u8 8) u63 63) u127 127)⟩,⟨⟨(R u93 Z1287 93),(R (R Z6532 u28 28) u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2364 109),(R Z7778 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3816,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5321 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,(R Z6574 u44 44),Z1360,Z1360⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7818 u44 44),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,(R Z4006 u8 8)⟩,⟨⟨Z293,(R (R (R Z5782 u63 63) u100 100) u127 127),Z293,Z293⟩,⟨Z1606,Z7165,Z1606,Z1606⟩,(R u120 Z2667 120),Z4326⟩,⟨⟨(R Z696 u10 10),(R Z6178 u10 10),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1956,(R Z7395 u11 11),Z1956,Z1956⟩,(R u45 (R u29 Z3115 29) 45),(R (R (R Z4647 u63 63) u103 103) u127 127)⟩,⟨⟨(R u93 Z1070 93),(R Z6418 u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2225,(R (R Z7698 u28 28) u44 44),Z2225,Z2225⟩,Z3633,(R (R (R Z5087 u20 20) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5464 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6608 u104 104),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u113 Z2519 113),Z4132⟩,⟨⟨Z340,(R (R Z5862 u63 63) u127 127),Z340,Z340⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7243 u10 10) u28 28),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 Z2771 120),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u16 Z781 16),(R Z6218 u10 10),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1989,(R Z7541 u104 104),Z1989,Z1989⟩,Z3306,(R Z4753 u8 8)⟩,⟨⟨(R Z1142 u88 88),(R Z6460 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2318 109),Z7736,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3708,(R (R Z5182 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5606,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1495 93),Z6660,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2552 113),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u65 Z446 65),(R Z6072 u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1788,(R Z7284 u10 10),Z1788,Z1788⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120),Z4519⟩,⟨⟨(R Z907 u20 20),(R Z6280 u11 11),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z2116 109),(R Z7616 u44 44),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3375,(R (R Z4797 u8 8) u20 20)⟩,⟨⟨Z1193,(R Z6498 u28 28),Z1193,Z1193⟩,⟨(R u45 Z2336 45),Z7757,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3762,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5707 u63 63) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1531 93),(R Z6912 u10 10),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2590 49),Z4247⟩,⟨⟨Z551,(R Z6126 u28 28),Z551,Z551⟩,⟨(R u4 Z1834 4),(R Z7353 u11 11),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2994 u124 124),(R Z4582 u100 100)⟩,⟨⟨Z970,Z6378,Z970,Z970⟩,⟨Z2176,(R (R Z7652 u88 88) u104 104),Z2176,Z2176⟩,Z3527,(R Z4887 u8 8)⟩,⟨⟨Z1304,(R Z6540 u104 104),Z1304,Z1304⟩,⟨(R u45 Z2384 45),Z7784,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3860,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5334 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1395,Z6582,Z1395,Z1395⟩,⟨(R u113 Z2507 113),(R (R Z7832 u44 44) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z4020 u8 8) u103 103)⟩,⟨⟨Z297,(R (R Z5806 u63 63) u127 127),Z297,Z297⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7185 u10 10) u11 11),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2687 49),Z4334⟩,⟨⟨(R Z720 u80 80),(R (R Z6186 u10 10) u88 88),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1968,(R (R Z7504 u88 88) u104 104),Z1968,Z1968⟩,Z3158,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z1091,Z6428,Z1091,Z1091⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7704 u28 28) u64 64),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3642,Z5125⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5479,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1471 29),(R Z6616 u104 104),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2524 49),(R Z4152 u100 100)⟩,⟨⟨(R Z351 u103 103),(R Z6038 u11 11),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1735,(R (R Z7256 u10 10) u64 64),Z1735,Z1735⟩,(R u120 Z2775 120),(R Z4430 u100 100)⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z6240 u11 11),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z2001,(R (R Z7545 u64 64) u104 104),Z2001,Z2001⟩,Z3319,(R Z4773 u8 8)⟩,⟨⟨(R Z1147 u88 88),(R Z6470 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2322 109),(R Z7740 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3716,(R Z5194 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1499 93),Z6674,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2556 113),Z4194⟩,⟨⟨Z492,Z6084,Z492,Z492⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z7291 u10 10) u64 64),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u49 Z2895 49),Z4534⟩,⟨⟨Z923,Z6352,Z923,Z923⟩,⟨Z2136,(R Z7631 u64 64),Z2136,Z2136⟩,Z3456,(R Z4804 u8 8)⟩,⟨⟨(R Z1198 u88 88),(R (R Z6508 u28 28) u44 44),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2356 109),(R Z7770 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3769,Z5245⟩⟩,⟨⟨⟨Z277,(R (R (R Z5731 u63 63) u103 103) u127 127),Z277,Z277⟩,⟨(R u93 Z1535 93),Z6956,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2604 113),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R Z559 u76 76),Z6136,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u109 Z1906 109),(R (R Z7362 u11 11) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2999,(R (R (R Z4588 u63 63) u100 100) u127 127)⟩,⟨⟨Z986,Z6386,Z986,Z986⟩,⟨Z2184,(R (R (R Z7672 u44 44) u64 64) u88 88),Z2184,Z2184⟩,Z3550,(R (R (R Z4903 u8 8) u63 63) u127 127)⟩,⟨⟨Z1335,Z6546,Z1335,Z1335⟩,⟨(R u45 Z2397 45),(R Z7796 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3873,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5380 u20 20) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1408,Z6590,Z1408,Z1408⟩,⟨(R u113 Z2511 113),(R Z7848 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z4042 u8 8)⟩,⟨⟨Z314,(R (R (R Z5827 u63 63) u103 103) u127 127),Z314,Z314⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7212 u10 10),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2719 113),Z4350⟩,⟨⟨Z767,(R Z6196 u10 10),Z767,Z767⟩,⟨(R Z1972 u104 104),(R (R Z7514 u28 28) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z3182 u64 64),Z4702⟩,⟨⟨Z1107,Z6436,Z1107,Z1107⟩,⟨(R u45 Z2298 45),(R (R (R Z7711 u28 28) u64 64) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3672,Z5141⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5498 u63 63) u127 127),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u93 Z1486 93),(R Z6632 u44 44),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2528 49),(R Z4160 u103 103)⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z6052,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1756,(R Z7262 u10 10),Z1756,Z1756⟩,(R u120 Z2817 120),Z4462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6256 u11 11),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2041,(R Z7575 u88 88),Z2041,Z2041⟩,Z3337,(R (R (R Z4783 u8 8) u63 63) u127 127)⟩,⟨⟨Z1154,(R Z6478 u88 88),Z1154,Z1154⟩,⟨(R u109 Z2326 109),(R Z7744 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3733,(R Z5206 u20 20)⟩⟩,⟨⟨⟨Z218,Z5645,Z218,Z218⟩,⟨(R u29 Z1505 29),Z6682,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2575,Z4211⟩,⟨⟨Z504,Z6096,Z504,Z504⟩,⟨Z1819,(R (R Z7312 u11 11) u104 104),Z1819,Z1819⟩,(R u60 Z2958 60),Z4548⟩,⟨⟨Z933,(R Z6360 u28 28),Z933,Z933⟩,⟨(R (R Z2160 u10 10) u44 44),(R (R (R Z7636 u28 28) u44 44) u88 88),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,Z3491,(R Z4831 u8 8)⟩,⟨⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z6521 u28 28),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2360 109),(R Z7774 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3799,(R Z5260 u103 103)⟩⟩,⟨⟨⟨Z285,Z5738,Z285,Z285⟩,⟨(R u29 Z1564 29),Z7028,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2614 113),(R (R Z4274 u20 20) u100 100)⟩,⟨⟨(R Z563 u76 76),Z6148,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1936,(R (R Z7374 u11 11) u104 104),Z1936,Z1936⟩,(R (R Z3046 u124 124) u127 127),Z4602⟩,⟨⟨Z1024,(R Z6398 u64 64),Z1024,Z1024⟩,⟨(R (R Z2211 u11 11) u44 44),(R Z7683 u88 88),(R (R Z2211 u11 11) u44 44),(R (R Z2211 u11 11) u44 44)⟩,Z3569,Z5064⟩,⟨⟨Z1347,Z6554,Z1347,Z1347⟩,⟨Z2435,(R (R Z7801 u44 44) u104 104),Z2435,Z2435⟩,Z3878,(R (R Z5306 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5317 u20 20) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1354,(R Z6568 u64 64),Z1354,Z1354⟩,⟨(R Z2484 u80 80),(R (R Z7811 u64 64) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R Z3990 u8 8)⟩,⟨⟨Z290,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z290,Z290⟩,⟨(R u93 Z1590 93),(R Z7116 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2628,(R (R (R Z4310 u20 20) u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6166 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1946,(R Z7383 u11 11),Z1946,Z1946⟩,(R u60 Z3054 60),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z6412,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z2222,(R Z7694 u28 28),Z2222,Z2222⟩,Z3613,(R Z5073 u20 20)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5422,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1444,(R (R Z6602 u44 44) u104 104),Z1444,Z1444⟩,(R u113 Z2516 113),Z4124⟩,⟨⟨Z331,(R (R Z5846 u63 63) u127 127),Z331,Z331⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7235 u10 10) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2762 120),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z776,(R Z6210 u10 10),Z776,Z776⟩,⟨Z1983,(R Z7532 u44 44),Z1983,Z1983⟩,Z3209,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z1131,(R Z6454 u88 88),Z1131,Z1131⟩,⟨(R u109 Z2315 109),(R Z7733 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3689,(R (R Z5164 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5580 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1491 93),Z6654,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2549 113),Z4182⟩,⟨⟨(R u65 Z434 65),Z6066,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1763,(R (R (R Z7271 u10 10) u64 64) u104 104),Z1763,Z1763⟩,(R u120 Z2871 120),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z883,(R Z6270 u11 11),Z883,Z883⟩,⟨(R u45 Z2084 45),(R Z7597 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3359,(R (R Z4790 u8 8) u20 20)⟩,⟨⟨Z1167,(R (R Z6490 u64 64) u88 88),Z1167,Z1167⟩,⟨(R u45 Z2332 45),(R Z7752 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3758,Z5216⟩⟩,⟨⟨⟨Z244,(R (R Z5679 u63 63) u127 127),Z244,Z244⟩,⟨(R u93 Z1528 93),Z6696,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2586 49),Z4227⟩,⟨⟨(R Z509 u76 76),Z6118,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u4 Z1828 4),(R (R Z7348 u11 11) u28 28),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2982,(R Z4556 u100 100)⟩,⟨⟨Z967,(R Z6369 u104 104),Z967,Z967⟩,⟨Z2171,(R Z7643 u88 88),Z2171,Z2171⟩,Z3501,(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127)⟩,⟨⟨(R u93 Z1292 93),Z6534,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2365 109),(R Z7780 u44 44),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3817,(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1383 u11 11) u28 28),(R Z6576 u44 44),(R (R Z1383 u11 11) u28 28),(R (R Z1383 u11 11) u28 28)⟩,⟨(R u49 Z2490 49),(R Z7825 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z4007 u8 8)⟩,⟨⟨Z294,(R (R (R Z5788 u63 63) u100 100) u127 127),Z294,Z294⟩,⟨(R (R Z1628 u28 28) u64 64),Z7168,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R (R Z2678 u100 100) u124 124),Z4327⟩,⟨⟨Z714,(R Z6180 u10 10),Z714,Z714⟩,⟨Z1957,(R (R Z7397 u11 11) u64 64),Z1957,Z1957⟩,(R u109 (R u93 Z3141 93) 109),(R (R (R Z4648 u63 63) u103 103) u127 127)⟩,⟨⟨(R u93 Z1076 93),(R Z6420 u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2236,(R Z7699 u28 28),Z2236,Z2236⟩,Z3635,(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5465 u100 100) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z6610 u104 104),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u113 Z2521 113),Z4138⟩,⟨⟨Z343,(R (R Z5868 u63 63) u127 127),Z343,Z343⟩,⟨Z1712,(R Z7248 u10 10),Z1712,Z1712⟩,(R u120 Z2772 120),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z6220 u10 10),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1994,(R Z7542 u104 104),Z1994,Z1994⟩,(R u120 Z3310 120),(R (R (R Z4767 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z1143 u88 88),(R (R Z6462 u88 88) u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2319 109),Z7737,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3710,(R (R Z5186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5607 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1496 93),Z6668,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2553 113),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u65 Z447 65),Z6078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1789,(R Z7285 u10 10),Z1789,Z1789⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120),Z4520⟩,⟨⟨Z908,(R Z6288 u11 11),Z908,Z908⟩,⟨(R u109 Z2121 109),Z7625,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3382,(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127)⟩,⟨⟨(R Z1195 u88 88),(R Z6500 u28 28),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2337 45),(R Z7758 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3763,Z5236⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z5716 u63 63) u100 100) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1532 93),(R (R Z6916 u10 10) u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2591 49),Z4248⟩,⟨⟨Z555,Z6130,Z555,Z555⟩,⟨(R u4 Z1837 4),(R (R Z7354 u11 11) u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2995 u124 124),(R Z4584 u100 100)⟩,⟨⟨Z972,Z6380,Z972,Z972⟩,⟨Z2177,(R (R Z7653 u44 44) u88 88),Z2177,Z2177⟩,Z3545,(R (R (R Z4888 u8 8) u63 63) u127 127)⟩,⟨⟨Z1307,(R Z6541 u44 44),Z1307,Z1307⟩,⟨(R u45 Z2386 45),Z7785,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3861,(R (R Z5284 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5342 u20 20) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1396,Z6584,Z1396,Z1396⟩,⟨(R u113 Z2508 113),Z7835,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z4022 u8 8)⟩,⟨⟨Z298,(R (R Z5810 u63 63) u127 127),Z298,Z298⟩,⟨(R Z1655 u80 80),(R (R Z7204 u10 10) u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2688 49),Z4336⟩,⟨⟨(R Z721 u80 80),(R (R Z6188 u10 10) u88 88),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1969,(R (R Z7505 u44 44) u88 88),Z1969,Z1969⟩,(R Z3179 u64 64),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z1095,Z6430,Z1095,Z1095⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z7705 u28 28) u44 44) u104 104),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3645,(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5480 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1483 29),(R Z6620 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2525 49),Z4155⟩,⟨⟨(R Z352 u103 103),Z6046,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1736,(R (R Z7257 u10 10) u104 104),Z1736,Z1736⟩,(R u120 Z2776 120),Z4434⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z6244 u11 11),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z2031,Z7559,Z2031,Z2031⟩,Z3328,(R Z4775 u8 8)⟩,⟨⟨Z1148,(R Z6472 u88 88),Z1148,Z1148⟩,⟨(R u109 Z2323 109),(R (R Z7741 u44 44) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3718,(R Z5195 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5624 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1500,Z6676,Z1500,Z1500⟩,(R u113 Z2557 113),Z4195⟩,⟨⟨Z495,Z6086,Z495,Z495⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7292 u10 10) u64 64),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u113 Z2933 113),Z4536⟩,⟨⟨Z927,(R Z6354 u88 88),Z927,Z927⟩,⟨(R Z2157 u44 44),(R (R Z7633 u28 28) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3460,(R (R (R Z4812 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z1199 u88 88),(R Z6512 u28 28),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2357 109),(R Z7771 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3773,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨Z281,Z5733,Z281,Z281⟩,⟨(R u93 Z1536 93),(R Z6979 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2605 113),(R Z4254 u20 20)⟩,⟨⟨(R Z560 u76 76),(R Z6138 u104 104),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1920 u103 103),(R Z7368 u11 11),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z3009 60),(R Z4592 u103 103)⟩,⟨⟨Z988,Z6388,Z988,Z988⟩,⟨Z2185,(R Z7679 u88 88),Z2185,Z2185⟩,Z3563,(R Z5057 u20 20)⟩,⟨⟨Z1336,Z6548,Z1336,Z1336⟩,⟨(R u109 Z2409 109),(R (R Z7797 u44 44) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3874,(R (R Z5297 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1409,Z6592,Z1409,Z1409⟩,⟨(R u113 Z2512 113),(R Z7850 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z4043 u8 8)⟩,⟨⟨Z320,(R (R (R Z5831 u63 63) u103 103) u127 127),Z320,Z320⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7214 u10 10) u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2720 113),Z4352⟩,⟨⟨(R Z771 u80 80),(R Z6198 u10 10),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1973 u104 104),(R Z7517 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3183,Z4704⟩,⟨⟨Z1108,Z6440,Z1108,Z1108⟩,⟨(R u45 Z2307 45),(R (R (R Z7717 u28 28) u44 44) u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3674,Z5142⟩⟩,⟨⟨⟨Z88,(R (R Z5502 u63 63) u127 127),Z88,Z88⟩,⟨(R u93 Z1487 93),(R Z6634 u44 44),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2529 49),Z4163⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z6054 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1759 u100 100),(R (R Z7264 u10 10) u64 64),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u120 Z2820 120),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6258 u11 11),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z2052 u8 8),(R (R Z7577 u64 64) u88 88),(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3351,(R (R Z4784 u8 8) u20 20)⟩,⟨⟨Z1155,(R Z6480 u88 88),Z1155,Z1155⟩,⟨(R u109 Z2328 109),(R Z7745 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3735,(R (R (R Z5207 u20 20) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5646 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1507 29),Z6683,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2576 49),Z4212⟩,⟨⟨Z505,(R Z6102 u10 10),Z505,Z505⟩,⟨Z1821,(R (R (R Z7332 u11 11) u28 28) u88 88),Z1821,Z1821⟩,(R u60 Z2959 60),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z934,Z6362,Z934,Z934⟩,⟨(R (R Z2162 u10 10) u44 44),(R (R Z7638 u28 28) u88 88),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,Z3495,(R Z4836 u8 8)⟩,⟨⟨(R u29 Z1255 29),(R Z6524 u28 28),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2361 109),(R (R Z7775 u64 64) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3800,Z5261⟩⟩,⟨⟨⟨Z286,(R (R Z5742 u63 63) u127 127),Z286,Z286⟩,⟨(R u29 Z1565 29),Z7029,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2615 113),(R Z4278 u20 20)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6150,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1937,(R (R Z7375 u11 11) u104 104),Z1937,Z1937⟩,(R (R Z3047 u124 124) u127 127),Z4604⟩,⟨⟨Z1030,(R Z6400 u64 64),Z1030,Z1030⟩,⟨(R (R Z2212 u11 11) u44 44),(R (R Z7684 u64 64) u88 88),(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,Z3572,Z5067⟩,⟨⟨Z1348,Z6556,Z1348,Z1348⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7803 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3881,(R (R Z5312 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18844 ok18844)
