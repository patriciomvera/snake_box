import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s37928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 57349) (lf 57349)) (node (lf 2326548) (lf 5829855753602429288464) (lf 2326548) (lf 2326548)) (node (lf 4228309023) (lf 891820488761327684) (lf 4228309023) (lf 4228309023)) (node (lf 53332287234073) (lf 828759099465728036) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1122313) (lf 3539277) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440740) (lf 810731499300388888) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 127008023044231) (lf 7674674271766769500168) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 1153030368606601272) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 684626312694005776) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702673) (lf 7527172388865490616350) (lf 11879702673) (lf 11879702673)) (node (lf 1679437) (lf 118757188632596) (lf 1679437) (lf 1679437)) (lf 7315742797)) (node (node (lf 30238650327059) (lf 123151745310760) (lf 30238650327059) (lf 30238650327059)) (node (lf 100617327796375) (lf 7896107282434980642868) (lf 100617327796375) (lf 100617327796375)) (node (lf 12470512451469747699730) (lf 15973351534) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 7852597305))) (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 7526983229984559317008) (lf 319523) (lf 319523)) (node (lf 21475369022) (lf 1153002877594271752) (lf 21475369022) (lf 21475369022)) (node (lf 778315) (lf 1062946280223637542) (lf 778315) (lf 778315))) (node (node (lf 110511187370119) (lf 3391835) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906250923) (lf 7379508360984463310872) (lf 15906250923) (lf 15906250923)) (node (lf 57729259986953) (lf 8560226073697495678984) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 8560262135479863541828) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361882121) (lf 1008885487811190800) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 963869282075574312) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960662733) (lf 114359276273686) (lf 130306960662733) (lf 130306960662733)) (lf 7449976937)) (node (node (lf 100615985488019) (lf 1008913530592428078) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558569) (lf 7896107289032050409536) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564237461) (lf 118760409858116) (lf 14564237461) (lf 14564237461)) (lf 17181884654))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 7895990169053459496976) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 118756383326216) (lf 1597507) (lf 1597507)) (node (lf 778327) (lf 1153049059096592422) (lf 778327) (lf 778327))) (node (node (lf 13624254603) (lf 3309923) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280492531852) (lf 8265060162915189489688) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 119310502125765) (lf 17181016076) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 8707908156658962727000) (lf 16577798375) (lf 16577798375))) (node (node (lf 7674638247921714299016) (lf 918817891967852568) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702859493557) (lf 1008923970718318632) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322920488879407054918) (lf 1153035863883120662) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577880275)) (node (node (lf 48929945346069) (lf 900819985864507427) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719541) (lf 1044920334828765192) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254295) (lf 127557308317776) (lf 65426915254295) (lf 65426915254295)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 127005875298439) (lf 8265006115321614434320) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 6789149491433807593480) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589652176) (lf 1107999869354557520) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13758505101) (lf 3424633) (lf 13758505101) (lf 13758505101)) (node (lf 131403519221931) (lf 8264925058224903012382) (lf 131403519221931) (lf 131403519221931)) (node (lf 119311039013001) (lf 792724803412082702) (lf 119311039013001) (lf 119311039013001)) (lf 128108541542600)) (node (node (lf 3556974613) (lf 918821190502735902) (lf 3556974613) (lf 3556974613)) (node (lf 65424633159703) (lf 7527172397661583638574) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223437) (lf 107763280150566) (lf 6510223437) (lf 6510223437)) (lf 7986667575)) (node (node (lf 101715094462601) (lf 1008913531800387648) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548443) (lf 15570526312) (lf 1548443) (lf 1548443)) (node (lf 135804116164807) (lf 17181769832) (lf 135804116164807) (lf 135804116164807)) (lf 3408145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288081172555022350) (lf 6715299469142098378768) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575583) (lf 972886381565771846) (lf 12953575583) (lf 12953575583)) (node (lf 15101272279) (lf 1098975077108449316) (lf 15101272279) (lf 15101272279))) (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 918817891967893528) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 7305793433487435923464) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 1153035866164822072) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 783715955024183312) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 8265060166213724373022) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 17181081620) (lf 59928551661581) (lf 59928551661581)) (lf 15906726093)) (node (node (lf 47832447049751) (lf 819750800632234030) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 8265105214304626065460) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 107764488110136) (lf 16309215443) (lf 16309215443)) (lf 1693418338862825528))) (node (node (node (lf 1089541) (lf 3424553) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 810727101253877776) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 7231799291609604079624) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810635) (lf 7231952430489609371686) (lf 1810635) (lf 1810635))) (node (node (lf 110511187435657) (lf 3539291) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685025445) (lf 7084369463003828371480) (lf 12685025445) (lf 12685025445)) (node (lf 57730333745221) (lf 9076842994153359736840) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 8560226107782356140102) (lf 16443547813) (lf 16443547813))) (node (node (lf 79724190736521) (lf 783709901133471768) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363446580124630417428) (lf 918834384642424872) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 130306960629901) (lf 130851950936086) (lf 130306960629901) (lf 130306960629901)) (lf 1657385143260479568)) (node (node (lf 118208171532423) (lf 900818886352863267) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655849) (lf 8265105220901695832128) (lf 3825655849) (lf 3825655849)) (node (lf 16443482261) (lf 134153572876356) (lf 16443482261) (lf 16443482261)) (lf 16510730430))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 30239321546759) (lf 7379508356586416799760) (lf 30239321546759) (lf 30239321546759)) (node (lf 680003) (lf 134149546344456) (lf 680003) (lf 680003)) (node (lf 1585320401457315920) (lf 140749837828152) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 819741997224230942) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 90169483231246) (lf 128107132035271) (lf 128107132035271)) (lf 16040911047)) (node (node (lf 1543675923) (lf 1008889885857701912) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 7527082325669036064814) (lf 134702322458773) (lf 134702322458773)) (node (lf 12322920488879407022094) (lf 101166076067876) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 2007157)) (node (node (lf 31337759285257) (lf 1008913531129298998) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897460) (lf 10403037198) (lf 105565532897460) (lf 105565532897460)) (node (lf 103367511432038939215151174) (lf 135253889826896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 7896125277042280857616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15369609413) (lf 9076545756577952743432) (lf 15369609413) (lf 15369609413)) (node (lf 1892581) (lf 140751985311832) (lf 1892581) (lf 1892581))) (node (node (lf 17043571204103) (lf 3187075) (lf 17043571204103) (lf 17043571204103)) (node (lf 105015240155279) (lf 7527082316872943042590) (lf 105015240155279) (lf 105015240155279)) (node (lf 7969930299079227113608) (lf 7674737325460087685134) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638249672)) (node (node (lf 10268876947) (lf 1008895937332641822) (lf 10268876947) (lf 10268876947)) (node (lf 93696104703966975552176150) (lf 8265060175009817395246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5436416017) (lf 127554489745446) (lf 5436416017) (lf 5436416017)) (lf 16577781975)) (node (node (lf 119307280490633) (lf 963880284506996808) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 16510050422) (lf 1466539) (lf 1466539)) (node (lf 972895731106496662) (lf 134156391448686) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1335429) (lf 1335429)) (node (lf 105014031999119) (lf 7895891089861657165840) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564855) (lf 1044953871208480856) (lf 1564855) (lf 1564855)) (node (lf 123709622509721) (lf 8560262117887677497380) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433771) (lf 6715398552731947221016) (lf 1433771) (lf 1433771)) (node (lf 48933166964805) (lf 9076680864566774104072) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 1153049060304551992) (lf 7315693605) (lf 7315693605))) (node (node (lf 783705509597364358) (lf 864770297789153296) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282405043) (lf 864786790262095912) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323595) (lf 9002839851673342902292) (lf 130306155323595) (lf 130306155323595)) (lf 909419)) (node (node (lf 100615582834835) (lf 918829986595848227) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564352149) (lf 127555697705016) (lf 14564352149) (lf 14564352149)) (lf 25502318700))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 10773132748219717271556) (lf 918813493921382416) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 141300197728433) (lf 1153003977105915912) (lf 141300197728433) (lf 141300197728433)) (node (lf 1663131) (lf 9002839861568947552294) (lf 1663131) (lf 1663131))) (node (node (lf 900803497552822404) (lf 3440993) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906349233) (lf 8264961083723387158552) (lf 15906349233) (lf 15906349233)) (node (lf 48933703852041) (lf 101164465455116) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 8707836089169320017990) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697059465) (lf 819744752580083736) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973740197) (lf 918839882200645672) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 8560027923010472411158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 202317388120144)) (node (node (lf 7895918115861830975622) (lf 918833285130903604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 10402988040) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269854691476) (lf 118760544075846) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 7084369458605781860368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 792723703497785352) (lf 1728707) (lf 1728707)) (node (lf 193520556769360) (lf 972886382975057990) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 5167521805) (lf 3506545) (lf 5167521805) (lf 5167521805)) (node (lf 11142112669538808283150) (lf 963857187447570462) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 107761669537806) (lf 128106595147913) (lf 128106595147913)) (lf 15503777959)) (node (node (lf 12013707411) (lf 783715955963707422) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 7379517380278345973806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 663629) (lf 118758262374436) (lf 663629) (lf 663629)) (lf 958517)) (node (node (lf 10330428896601853558792) (lf 900827140743299136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105565532881048) (lf 11007123492) (lf 105565532881048) (lf 105565532881048)) (node (lf 103367511432038939215052822) (lf 130856380121176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260681))) (node (node (node (lf 13355786375) (lf 3375433) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 6420178589958019465240) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 891809492369981448) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1071986465498316908) (lf 1876131) (lf 1876131))) (node (node (lf 25840603750411) (lf 3416479) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384938639) (lf 7379517371482252951582) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 82473304375316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091)) (node (node (lf 12147957909) (lf 98966985670696) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957911) (lf 7527091336166825705524) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556881) (lf 17181229094) (lf 123709085556881) (lf 123709085556881)) (lf 1112522164304265398)) (node (node (lf 972878684850667668) (lf 963882476215304227) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 1044925283906158628) (lf 12953559221) (lf 12953559221)) (node (lf 1777753) (lf 17181868148) (lf 1777753) (lf 1777753)) (lf 3162391)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 104464276209806) (lf 6641539514444890226704) (lf 104464276209806) (lf 104464276209806)) (node (lf 1581121) (lf 78074452492296) (lf 1581121) (lf 1581121)) (node (lf 14564270233) (lf 828759099599945766) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760605869320014209030) (lf 3490135) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772016811) (lf 7895990173451506008088) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 8560181037701221892104) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 8707755023276515573828) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 918841536031588368) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 1008901980485435432) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 91269531746326) (lf 130305886871693) (lf 130305886871693)) (lf 909359)) (node (node (lf 118208171548823) (lf 963865988708352046) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 7896125297933001785398) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832836805) (lf 135252279214136) (lf 14832836805) (lf 14832836805)) (lf 25502318700))) (node (node (node (lf 2483200005) (lf 3457327) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 6715398548333900709904) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231151800) (lf 101164197019656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810637) (lf 1153035864956862502) (lf 1810637) (lf 1810637))) (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 15906152589) (lf 8265006119719660945432) (lf 15906152589) (lf 15906152589)) (node (lf 99135164195684672269221896) (lf 127552744914956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798663) (lf 1153049061244076102) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559501) (lf 900803493189935128) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573477) (lf 963880277192015912) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436399631) (lf 7674674279463350894614) (lf 5436399631) (lf 5436399631)) (lf 13651122103080490516530)) (node (node (lf 7896026205551422750854) (lf 1008905279020490804) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953443865) (lf 828747552714588168) (lf 35737953443865) (lf 35737953443865)) (node (lf 1761367) (lf 134153707094086) (lf 1761367) (lf 1761367)) (lf 3260675))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 8264961079325340647440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 8560027915313891016712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141302345441489) (lf 1044949474571255888) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594819598) (lf 7084333437505344225310) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906181) (lf 127552879132686) (lf 128107668906181) (lf 128107668906181)) (lf 860233)) (node (node (lf 1220629) (lf 864777994168983582) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 7379562416274619760686) (lf 31339772698647) (lf 31339772698647)) (node (lf 794705) (lf 135250937036836) (lf 794705) (lf 794705)) (lf 134706416615604)) (node (node (lf 10330573028832560971784) (lf 963875879145463872) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 172627486720042) (lf 13154607172) (lf 172627486720042) (lf 172627486720042)) (node (lf 119311441748119) (lf 129757942218856) (lf 119311441748119) (lf 119311441748119)) (lf 3195149))) (node (node (node (lf 11208417415) (lf 3375437) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 7526983234382605828120) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 1071953477465128968) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 140753998577782) (lf 1892515) (lf 1892515))) (node (node (lf 2080497671) (lf 3539325) (lf 2080497671) (lf 2080497671)) (node (lf 8781505959783715651726) (lf 7379562407478526738462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 101165002326036) (lf 15772262603) (lf 15772262603)) (lf 15772246187)) (node (node (lf 30238650343447) (lf 109955995164712) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505339063) (lf 7527136372163099492404) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159329734800) (lf 13960085584) (lf 123159329734800) (lf 123159329734800)) (lf 7986815065)) (node (node (lf 1302683) (lf 1008918473160097859) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 118759068229720) (lf 4362592311) (lf 4362592311)) (node (lf 5973401673) (lf 7305658340891777351716) (lf 5973401673) (lf 5973401673)) (lf 3408153))))) (node (node (node (node (node (lf 90119) (lf 3473693) (lf 90119) (lf 90119)) (node (lf 2326540) (lf 684626310882066448) (lf 2326540) (lf 2326540)) (node (lf 4228243487) (lf 936856485035114564) (lf 4228243487) (lf 4228243487)) (node (lf 6510288921) (lf 972874287541846052) (lf 6510288921) (lf 6510288921))) (node (node (lf 13745036271623) (lf 3359055) (lf 13745036271623) (lf 13745036271623)) (node (lf 89464347826474012186542088) (lf 819738698689347608) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1035945575462789314) (lf 7969822176946659196936) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 8560226100085774745656) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365063) (lf 734173610343907344) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751783057) (lf 7896107270340352737310) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928820162629) (lf 127553281785876) (lf 59928820162629) (lf 59928820162629)) (lf 893029)) (node (node (lf 47830836371475) (lf 123158389325864) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968418983) (lf 8265042163909842763828) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761491) (lf 16376004724) (lf 1761491) (lf 1761491)) (lf 7852466233))) (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 7895918111459421437968) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 82472499068936) (lf 175926223028280) (lf 175926223028280)) (node (lf 680011) (lf 1071953479478394918) (lf 680011) (lf 680011))) (node (node (lf 84122371432581) (lf 3440987) (lf 84122371432581) (lf 84122371432581)) (node (lf 11476967565) (lf 7527082313574408159256) (lf 11476967565) (lf 11476967565)) (node (lf 48933703852101) (lf 8560262102494514708488) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 1153040265016705092) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023080250851340) (lf 1008913528579162128) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864357) (lf 1008905279020367912) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629957) (lf 118757322850326) (lf 130306960629957) (lf 130306960629957)) (lf 7449976913)) (node (node (lf 118208171532435) (lf 819754099167117364) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558553) (lf 8265042170506912530496) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443449493) (lf 127556503011396) (lf 16443449493) (lf 16443449493)) (lf 140753999085758))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 8264925050528321617936) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 127552476479496) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 936849889374634040) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877965000844) (lf 8265105198911463276568) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 128106595147973) (lf 8560226075896518934540) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1153049062452035672) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256140) (lf 918817891968114712) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973625493) (lf 6715425586424339398702) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322848423588385046542) (lf 1153040261929697302) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16577880243)) (node (node (lf 31337759301641) (lf 900819985864613942) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974297) (lf 140747891343368) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426781003847) (lf 129756331606096) (lf 65426781003847) (lf 65426781003847)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 819750800901554310) (lf 7527172381168909221904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15369576645) (lf 7305658325498614562824) (lf 15369576645) (lf 15369576645)) (node (lf 140752589619408) (lf 1044953872617767000) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 13758472325) (lf 3449251) (lf 13758472325) (lf 13758472325)) (node (lf 105015240155303) (lf 6715425577628246376478) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 1044931880103510030) (lf 128107132035209) (lf 128107132035209)) (lf 15638249700)) (node (node (lf 3556941829) (lf 918821190502998046) (lf 3556941829) (lf 3556941829)) (node (lf 93694038668630720082395158) (lf 7896107279136445759534) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395921) (lf 108862791794726) (lf 53331750395921) (lf 53331750395921)) (lf 13798700558169410289718)) (node (node (lf 119307280507017) (lf 918844280247222339) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564851) (lf 15838961772) (lf 1564851) (lf 1564851)) (node (lf 135804116164759) (lf 130857722298476) (lf 135804116164759) (lf 135804116164759)) (lf 3457297)))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1106053) (lf 1106053)) (node (lf 1288081174635470870) (lf 7084234350616960499728) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581247) (lf 1044943975603830854) (lf 1581247) (lf 1581247)) (node (lf 14564384969) (lf 140749300858916) (lf 14564384969) (lf 14564384969))) (node (node (lf 40133852274697) (lf 3490127) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154468875) (lf 963853888912687128) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575395639430) (lf 7674728314962298044424) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 8560262128882793775160) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 810737552788455440) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691421747) (lf 8265105202209998159902) (lf 3691421747) (lf 3691421747)) (node (lf 12249124497688531386436) (lf 7674674278363839266836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 15906676941)) (node (node (lf 84023517438318590189256710) (lf 864786790262095907) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 7379562420672666271798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 108863999754296) (lf 14430134419) (lf 14430134419)) (lf 1693418338862694456))) (node (node (node (lf 872488965) (lf 3457321) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 819734300642836496) (lf 1400995) (lf 1400995)) (node (lf 141300197744817) (lf 7674521149379438624776) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810587) (lf 7969822193439333613606) (lf 1810587) (lf 1810587))) (node (node (lf 684626317392527492) (lf 3318163) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879620749) (lf 7379517368183718068248) (lf 11879620749) (lf 11879620749)) (node (lf 48933166948361) (lf 1153049057083326472) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 8707800060372300988486) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015053) (lf 810731499300347928) (lf 97316511015053) (lf 97316511015053)) (node (lf 11363716797751741530148) (lf 963870381587218472) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8707854109071898132676) (lf 135249997512726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 202317522370664)) (node (node (lf 118209782210711) (lf 900818892459933748) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655833) (lf 7896125307828606435400) (lf 3825655833) (lf 3825655833)) (node (lf 16443285653) (lf 135253084520516) (lf 16443285653) (lf 16443285653)) (lf 17248821441))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199943) (lf 7527082309176361648144) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 135249057988616) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 972885283463430212) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 864777994169024542) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 91268994875406) (lf 114912455614601) (lf 114912455614601)) (lf 16040911015)) (node (node (lf 5570207763) (lf 1008913529116033048) (lf 5570207763) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 7896017207143898185774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 107763145932836) (lf 1712209) (lf 1712209)) (lf 958579)) (node (node (lf 48929945329673) (lf 900825483422728227) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845495992472) (lf 140747891392526) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 103366625961301253300994070) (lf 17181573200) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 3260743) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 8265060158517142978576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931077) (lf 1153012773199069192) (lf 13758931077) (lf 13758931077)) (node (lf 1925349) (lf 1062977067220303976) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221903) (lf 7896017198347805163550) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560226109437932765320) (lf 7969885230639977381902) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638233288)) (node (node (lf 12147925139) (lf 1008893184392585246) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407757334) (lf 8265105211006091182126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223377) (lf 129753513033766) (lf 6510223377) (lf 6510223377)) (lf 16577781943)) (node (node (lf 119309428007049) (lf 1008916274136809507) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466523) (lf 2097307) (lf 1466523) (lf 1466523)) (node (lf 1108004270019068054) (lf 135255903092846) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195157)))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1597573) (lf 1597573)) (node (lf 855771350710796430) (lf 8264825971336519286800) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 1099005862830047336) (lf 12819226783) (lf 12819226783)) (node (lf 119311441666201) (lf 1153040262869221412) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 79791760533807327459983364) (lf 3408215) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400971) (lf 7084333434206809341976) (lf 1400971) (lf 1400971)) (node (lf 57729259987013) (lf 1153029265873731592) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 7674737355146901635140) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206245908618) (lf 900799095143424016) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12148170899) (lf 900815587817930792) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082829) (lf 9076626827968315326484) (lf 114912724082829) (lf 114912724082829)) (lf 7449960495)) (node (node (lf 118207768879251) (lf 918829986596020270) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 7527172402059630149686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443400389) (lf 129754720993336) (lf 16443400389) (lf 16443400389)) (lf 25502318700))) (node (node (node (lf 1409392645) (lf 3309867) (lf 1409392645) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 963849490866176016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197695665) (lf 90169080578056) (lf 141300197695665) (lf 141300197695665)) (node (lf 120960373571738) (lf 9076626837863919976486) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 900803498022609030) (lf 3473761) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15906250893) (lf 7379562404179991855128) (lf 15906250893) (lf 15906250893)) (node (lf 57729796874249) (lf 107761535320076) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 8781623065464292442182) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559503) (lf 819738699561877528) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973740181) (lf 963875879145439272) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854107422429315212) (lf 8560036930209727168534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1990771)) (node (node (lf 7896026205551489900690) (lf 963869287243235380) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339638497305) (lf 738675560167014408) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098997070428668052) (lf 127556637229126) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952419553314) (lf 7379517363785671557136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 6789140484234552836104) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 1044943977013116998) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5167489029) (lf 3539313) (lf 5167489029) (lf 5167489029)) (node (lf 11142328850567594852390) (lf 1008893184392364062) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013061) (lf 108861181181966) (lf 119311039013061) (lf 119311039013061)) (lf 1908841)) (node (node (lf 12013723795) (lf 810737553727979550) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 7527091332868290822190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 127554355527716) (lf 6510223433) (lf 6510223433)) (lf 7852564533)) (node (node (lf 10330573028832560988180) (lf 918839882200645667) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516147) (lf 11141341222) (lf 516147) (lf 516147)) (node (lf 103367511432038389123694614) (lf 134154915053656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 6641539518842936737816) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839069255) (lf 936845488643768328) (lf 5839069255) (lf 5839069255)) (node (lf 1925351) (lf 140753327489132) (lf 1925351) (lf 1925351))) (node (node (lf 2080497675) (lf 3441021) (lf 2080497675) (lf 2080497675)) (node (lf 7010555477762724118670) (lf 7527091324072197799966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 7674521155976508391444) (lf 1663051) (lf 1663051)) (lf 15906726059)) (node (node (lf 12147925125) (lf 98960543219752) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669491) (lf 7896026217641687826484) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085524113) (lf 12349472824) (lf 123709085524113) (lf 123709085524113)) (lf 7986913385)) (node (node (lf 7969822186296669536392) (lf 963882476215304259) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581245) (lf 96768164585510) (lf 1581245) (lf 1581245)) (node (lf 53332287348809) (lf 17181884534) (lf 53332287348809) (lf 53332287348809)) (lf 3211543)))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 1597575) (lf 1597575)) (node (lf 855771350710796430) (lf 6715326490739862650896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223028280) (lf 792711608869699592) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709622395033) (lf 936845490657034278) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 79791760605869320014209028) (lf 3211609) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15771984011) (lf 8264925054926368129048) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453641) (lf 8707754990291166740488) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 1153030369411907652) (lf 16443580645) (lf 16443580645))) (node (node (lf 9346855575561) (lf 963849490866135056) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 864790088797028392) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510062301381) (lf 11812388886) (lf 121510062301381) (lf 121510062301381)) (lf 16040943791)) (node (node (lf 100615582834823) (lf 1008901980485435427) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813353) (lf 8265060179407863906358) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443482329) (lf 17181376568) (lf 16443482329) (lf 16443482329)) (lf 17249001711))) (node (node (node (lf 4630683653) (lf 3506479) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 7084333429808762830864) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231151792) (lf 107761266884616) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510338135) (lf 8560262118987189125158) (lf 6510338135) (lf 6510338135))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 15906349197) (lf 7896107267041817853976) (lf 15906349197) (lf 15906349197)) (node (lf 99135754527527676485877768) (lf 129751768203276) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986798631) (lf 8560262142076933308496) (lf 7986798631) (lf 7986798631))) (node (node (lf 114910844559497) (lf 900809545872900120) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702322573461) (lf 1008916274136809512) (lf 134702322573461) (lf 134702322573461)) (node (lf 7449747471) (lf 1153022669743390742) (lf 7449747471) (lf 7449747471)) (lf 16577896691)) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 891797947497889800) (lf 4362543145) (lf 4362543145)) (node (lf 48934106587207) (lf 135253218738246) (lf 48934106587207) (lf 48934106587207)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 7379562399781945344016) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512599404548) (lf 9076536749378697986056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214430691536) (lf 1062963873080770640) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 13758472331) (lf 3277175) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 7379481342685233922078) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119310502109321) (lf 130851414065166) (lf 119310502109321) (lf 119310502109321)) (lf 860201)) (node (node (lf 1677893651) (lf 864780749256523806) (lf 1677893651) (lf 1677893651)) (node (lf 65424767508519) (lf 7527136368864564609070) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223377) (lf 17181212708) (lf 6510223377) (lf 6510223377)) (lf 2023543)) (node (node (lf 84122774184073) (lf 1008911876090232867) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 13288824902) (lf 1564861) (lf 1564861)) (node (lf 135804250415303) (lf 130857453863016) (lf 135804250415303) (lf 135804250415303)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3391821) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 7895918115857467949080) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023060679) (lf 1098975075229401096) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 7674728341350577111096) (lf 1990891) (lf 1990891))) (node (node (lf 3154370575) (lf 3383707) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 7527136360068471586846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 107762072190996) (lf 13758980235) (lf 13758980235)) (lf 1071986469458493610)) (node (node (lf 47830836387863) (lf 112155286634531) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 7896071253637961613364) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159329702032) (lf 14496956504) (lf 123159329702032) (lf 123159329702032)) (lf 7986815033)) (node (node (lf 1269907) (lf 1008918479804039244) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 127555161251944) (lf 4362592303) (lf 4362592303)) (node (lf 48934106505241) (lf 7969741127546529169444) (lf 48934106505241) (lf 48934106505241)) (lf 3424537))))) (node (node (node (node (node (lf 286727) (lf 3490077) (lf 286727) (lf 286727)) (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 1044942876092203076) (lf 12953575607) (lf 12953575607)) (node (lf 5973286937) (lf 1044931881579905060) (lf 5973286937) (lf 5973286937))) (node (node (lf 22541129293831) (lf 3408207) (lf 22541129293831) (lf 22541129293831)) (node (lf 10920940896786378440712) (lf 864774695634141208) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 963880284776317062) (lf 8560117987306438590472) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 8707800052675719594040) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387271) (lf 711647910458277904) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953460881) (lf 8265042151815214858270) (lf 12953460881) (lf 12953460881)) (node (lf 44535388872717) (lf 129752305074196) (lf 44535388872717) (lf 44535388872717)) (lf 7315693645)) (node (node (lf 30238650327047) (lf 810743593928343587) (lf 30238650327047) (lf 30238650327047)) (node (lf 105015642742935) (lf 7896125296833490157620) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990867) (lf 16510222454) (lf 1990867) (lf 1990867)) (lf 7047159865))) (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 8264852992934283558928) (lf 417827) (lf 417827)) (node (lf 21475369016) (lf 6051207670890045292552) (lf 21475369016) (lf 21475369016)) (node (lf 190221820510282) (lf 1098975077242667046) (lf 190221820510282) (lf 190221820510282))) (node (node (lf 110510650499205) (lf 3473755) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906201765) (lf 7896017195049270280216) (lf 15906201765) (lf 15906201765)) (node (lf 57729796874309) (lf 1153040260990173192) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 1153049061109858372) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225023080250851336) (lf 734173610880778264) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64325255864341) (lf 864791188308672552) (lf 64325255864341) (lf 64325255864341)) (node (lf 121509793800333) (lf 127553416003606) (lf 121509793800333) (lf 121509793800333)) (lf 7449944145)) (node (node (lf 118209782145171) (lf 864790088797028387) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 7896125303430559924288) (lf 4362543159) (lf 4362543159)) (node (lf 16443482309) (lf 129755526299716) (lf 16443482309) (lf 16443482309)) (lf 17181884606))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 25841275035655) (lf 6715425569931664982032) (lf 25841275035655) (lf 25841275035655)) (node (lf 581699) (lf 129751499767816) (lf 581699) (lf 581699)) (node (lf 778271) (lf 1044936280431722552) (lf 778271) (lf 778271))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877562298508) (lf 783713199668396062) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 110514274869385) (lf 81373390077966) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1153052362060709992) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489248256136) (lf 918841536568459288) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702591025317) (lf 7084360467899201519662) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920481182422974478) (lf 91270471270436) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 16309182643)) (node (node (lf 48929945346057) (lf 918834384642531382) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719513) (lf 10403020812) (lf 106115288719513) (lf 106115288719513)) (node (lf 47834326425623) (lf 130855843250256) (lf 47834326425623) (lf 47834326425623)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652258) (lf 7896107262643771342864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490495621) (lf 7969741112153366380552) (lf 13490495621) (lf 13490495621)) (node (lf 843843) (lf 1062968271127281752) (lf 843843) (lf 843843))) (node (node (lf 918813498284261508) (lf 3506553) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524477583) (lf 7084360459103108497438) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906121) (lf 140749300678670) (lf 128107668906121) (lf 128107668906121)) (lf 128108541542600)) (node (node (lf 10182836929063844724740) (lf 918841536971112478) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 8265042160611307880494) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5436448785) (lf 114360350015526) (lf 5436448785) (lf 5436448785)) (lf 16577880279)) (node (node (lf 119309428007063) (lf 918844288233209928) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564843) (lf 15973179502) (lf 1564843) (lf 1564843)) (node (lf 135804116066455) (lf 135255768875116) (lf 135804116066455) (lf 135804116066455)) (lf 3490065)))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1138821) (lf 1138821)) (node (lf 1288081174635470862) (lf 7379382255796850196496) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819292335) (lf 972891879123910736) (lf 12819292335) (lf 12819292335)) (node (lf 14564384921) (lf 8560118002699601379364) (lf 14564384921) (lf 14564384921))) (node (node (lf 40134926016521) (lf 3539279) (lf 40134926016521) (lf 40134926016521)) (node (lf 7181033515) (lf 1008889885857480728) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 7969876220142187741192) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1153040264211398712) (lf 7852630117) (lf 7852630117))) (node (node (lf 6420178585566483398790) (lf 819744752043212816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691405331) (lf 810743593928343592) (lf 3691405331) (lf 3691405331)) (node (lf 12249124497688531386380) (lf 8560117993903508357140) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 130307833233612)) (node (node (lf 84023517546404981246148614) (lf 864786796906020910) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 7527136373262611120182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564352197) (lf 114361557975096) (lf 14564352197) (lf 14564352197)) (lf 1693418338057388088))) (node (node (node (lf 1409359877) (lf 3522857) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 864770297587630096) (lf 1466531) (lf 1466531)) (node (lf 106115557171377) (lf 7969669054559328321544) (lf 106115557171377) (lf 106115557171377)) (node (lf 1728715) (lf 8560118003799113007142) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906250917) (lf 7527091320773662916632) (lf 15906250917) (lf 15906250917)) (node (lf 57729259970569) (lf 78074720927756) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 8781587036667273412678) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059469) (lf 810737553325326360) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363716797751741530132) (lf 1008906378532012072) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8117504253868195217548) (lf 17181098006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 202317522370640)) (node (node (lf 118209782145159) (lf 918833285130780707) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542185) (lf 8265105225299742343240) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269854691524) (lf 17181474884) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 17248813248))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 7896017190651223769104) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 17180983304) (lf 1630403) (lf 1630403)) (node (lf 193520556818520) (lf 1044942877501489220) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1140957195) (lf 3457393) (lf 1140957195) (lf 1140957195)) (node (lf 61026049810471) (lf 900806791724859422) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906183) (lf 11812323342) (lf 128107668906183) (lf 128107668906183)) (lf 16577781959)) (node (node (lf 5570224147) (lf 89620801191966) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759972) (lf 8264952088618760306734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 108862657576996) (lf 5436448841) (lf 5436448841)) (lf 7852679221)) (node (node (lf 48932092846101) (lf 900825489529700416) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717040857240) (lf 10403086356) (lf 101717040857240) (lf 101717040857240)) (node (lf 103367511432038939215151126) (lf 127557845188696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 8265105194513416765456) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369543813) (lf 828759097586679816) (lf 15369543813) (lf 15369543813)) (node (lf 1990885) (lf 1071984266475061352) (lf 1990885) (lf 1990885))) (node (node (lf 2080514063) (lf 3375485) (lf 2080514063) (lf 2080514063)) (node (lf 96218744414351) (lf 8264952079822667284510) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 1153035863346249742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976939)) (node (node (lf 99516071190661) (lf 95668450738216) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730988573316399126) (lf 7084369478396991160372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085556937) (lf 130853024677926) (lf 123709085556937) (lf 123709085556937)) (lf 16577650871)) (node (node (lf 828746454143238280) (lf 1008916274136809539) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 747687708499165220) (lf 1400987) (lf 1400987)) (node (lf 1108004270018969750) (lf 17181818990) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3277077)))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 87421510402190) (lf 711647908646338576) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564847) (lf 140753058881640) (lf 1564847) (lf 1564847)) (node (lf 15101272265) (lf 9076843009546522525732) (lf 15101272265) (lf 15101272265))) (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1925291) (lf 7379481339386699038744) (lf 1925291) (lf 1925291)) (node (lf 40136939708425) (lf 7674737322161552801800) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 7969885260326791331908) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206245908614) (lf 900827137522073616) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308936883) (lf 918829986595848232) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 1153022669609173012) (lf 130305886871749) (lf 130305886871749)) (lf 909415)) (node (node (lf 87421443301511) (lf 918841538044854318) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 7896107283534492270646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14161584277) (lf 130854232637496) (lf 14161584277) (lf 14161584277)) (lf 3113076))) (node (node (node (lf 2483134469) (lf 3359023) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 1008885487810969616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305118384) (lf 91268592222216) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843421) (lf 1153022670817132582) (lf 1843421) (lf 1843421))) (node (node (lf 900803498022609028) (lf 3490145) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12684927117) (lf 7527136356769936703512) (lf 12684927117) (lf 12684927117)) (node (lf 57730333745161) (lf 108861046964236) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 9076770970644182138950) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316510998665) (lf 864780748853870616) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025331) (lf 1008911876090232872) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898083468) (lf 828759098526203926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986913395)) (node (node (lf 7896026202252887867526) (lf 1008905279020367907) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639465) (lf 747682759421771784) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269451923604) (lf 129755660517446) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3506497) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 7527091316375616405520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512800755778) (lf 7305649318299359805448) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 141302345474265) (lf 140750777352262) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9887797105876965343236) (lf 3359091) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11142328842320922066958) (lf 6641611579735509680158) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035269) (lf 114358739402766) (lf 128107132035269) (lf 128107132035269)) (lf 860263)) (node (node (lf 14161207443) (lf 819744752982736926) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 7896026214343152943150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 663625) (lf 129753378816036) (lf 663625) (lf 663625)) (lf 16443662517)) (node (node (lf 84628054252196339615170568) (lf 918839888039215168) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516139) (lf 1441947) (lf 516139) (lf 516139)) (node (lf 119311441748167) (lf 135254426697816) (lf 119311441748167) (lf 119311441748167)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 7084261376612771282968) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912925767) (lf 972874285662797832) (lf 6912925767) (lf 6912925767)) (node (lf 1990887) (lf 1108016362028974190) (lf 1990887) (lf 1990887))) (node (node (lf 3154239499) (lf 3473789) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959783715651750) (lf 7896026205547059920926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 630859) (lf 1153003977911222292) (lf 630859) (lf 630859)) (lf 16040943819)) (node (node (lf 810731505810817156) (lf 105564055535656) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 8264961099116549947444) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734856) (lf 13154779204) (lf 123159329734856) (lf 123159329734856)) (lf 7986913369)) (node (node (lf 972878684850667656) (lf 963882483530252364) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548469) (lf 828753601303609382) (lf 1548469) (lf 1548469)) (node (lf 6510288983) (lf 792724804888477732) (lf 6510288983) (lf 6510288983)) (lf 3277079)))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 7084261372214724771856) (lf 1335331) (lf 1335331)) (node (lf 175926223028280) (lf 81372987424776) (lf 175926223028280) (lf 175926223028280)) (node (lf 1008925627905540248) (lf 972874287676063782) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 84122371432583) (lf 3277145) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879669925) (lf 6715425574329711493144) (lf 11879669925) (lf 11879669925)) (node (lf 57730333745223) (lf 1153030365385375752) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 7969930296323065118788) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898509) (lf 963849490866397200) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 900818886352863272) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 101165136543766) (lf 130306155323589) (lf 130306155323589)) (lf 16040911023)) (node (node (lf 118207768879239) (lf 1008901984982138926) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 8265105215404137693238) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832836757) (lf 108864805060676) (lf 14832836757) (lf 14832836757)) (lf 17249001663))) (node (node (node (lf 4630814725) (lf 3522863) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 7379481334988652527632) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231119024) (lf 108860778528776) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 794719) (lf 9076770953051996094502) (lf 794719) (lf 794719))) (node (node (lf 5033271307) (lf 3195235) (lf 5033271307) (lf 5033271307)) (node (lf 846773498378748044) (lf 8265042148516679974936) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 99135754527527676485861384) (lf 130851279847436) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 8707908152260916215888) (lf 6912794663) (lf 6912794663))) (node (node (lf 792713258540826760) (lf 900803493190197272) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103916265447589) (lf 963882476215304232) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449698375) (lf 8560181045397803286550) (lf 7449698375) (lf 7449698375)) (lf 16443662547)) (node (node (lf 13745439023113) (lf 864791194952532022) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 936833943771676680) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254343) (lf 17181491270) (lf 65426915254343) (lf 65426915254343)) (lf 3326211))) (node (node (node (lf 4764803079) (lf 3195205) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 7527136352371890192400) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758963909) (lf 1153011673687425032) (lf 13758963909) (lf 13758963909)) (node (lf 123709823844560) (lf 1071971072335528016) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9731940485) (lf 3375481) (lf 9731940485) (lf 9731940485)) (node (lf 97318524510375) (lf 7527055295275178770462) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595131529) (lf 135249460641806) (lf 128106595131529) (lf 128106595131529)) (lf 7047028777)) (node (node (lf 3556941843) (lf 864777994370547742) (lf 3556941843) (lf 3556941843)) (node (lf 65424767508503) (lf 7896071250339426730030) (lf 65424767508503) (lf 65424767508503)) (node (lf 663569) (lf 11812519974) (lf 663569) (lf 663569)) (lf 7986896983)) (node (node (lf 101715094462613) (lf 1008911880586788928) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 13959913552) (lf 1548467) (lf 1548467)) (node (lf 119311441649815) (lf 134155988795496) (lf 119311441649815) (lf 119311441649815)) (lf 3293453))) (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 8264852997332330070040) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 140749300629512) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 8560172056890246201400) (lf 1925315) (lf 1925315))) (node (node (lf 81604190059559036492267526) (lf 98966985793588) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 7896071241543333707806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772246155) (lf 108861583835156) (lf 15772246155) (lf 15772246155)) (lf 1941613)) (node (node (lf 47830433718279) (lf 112155286855720) (lf 47830433718279) (lf 47830433718279)) (node (lf 135802102669479) (lf 8265006135112823734324) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 15570698344) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986683961)) (node (node (lf 1269899) (lf 1008923970718318659) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 17181311131) (lf 4362592287) (lf 4362592287)) (node (lf 5973401625) (lf 8560036937906308562980) (lf 5973401625) (lf 5973401625)) (lf 3375389))))) (node (node (node (node (node (lf 548871) (lf 3522845) (lf 548871) (lf 548871)) (node (lf 1288063580368977934) (lf 6641512492847125954576) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575599) (lf 936857584546742342) (lf 12953575599) (lf 12953575599)) (node (lf 12691792317210438467608) (lf 1071953479344177188) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 40133315338247) (lf 3440975) (lf 40133315338247) (lf 40133315338247)) (node (lf 10920940896786378424328) (lf 900803493189976088) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1035937878814244998) (lf 1153022668803866632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 8781587028970692018232) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938927759) (lf 89619861667856) (lf 96217938927759) (lf 96217938927759)) (node (lf 105564995960976) (lf 7896125284738862252062) (lf 105564995960976) (lf 105564995960976)) (node (lf 59928820162573) (lf 135249863294996) (lf 59928820162573) (lf 59928820162573)) (lf 893005)) (node (node (lf 47830836371463) (lf 810743601377476654) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802505322663) (lf 8265060178308352278580) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728659) (lf 2097328) (lf 1728659) (lf 1728659)) (lf 1693418338862825560))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 783705503087001616) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 6124994647185017716744) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810643) (lf 140749300875302) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370117) (lf 3490139) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906201741) (lf 8264952076524132401176) (lf 15906201741) (lf 15906201741)) (node (lf 44535120437257) (lf 8707908112678497615880) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 7969930297422576746566) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023080250834952) (lf 711652308504789016) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 900819985864507432) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 129752439291926) (lf 130305886822541) (lf 130305886822541)) (lf 7315726417)) (node (node (lf 100615985488007) (lf 864790095440904244) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772715033) (lf 8265060184905422045248) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832672917) (lf 130855037943876) (lf 14832672917) (lf 14832672917)) (lf 17181819070))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 7084360451406527102992) (lf 56628003282983) (lf 56628003282983)) (node (lf 614467) (lf 130851011411976) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1098979475960266808) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3375473) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877964951692) (lf 810734797835272222) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 119311039013063) (lf 82472901722126) (lf 119311039013063) (lf 119311039013063)) (lf 16577847527)) (node (node (lf 936845489248239752) (lf 963853888912908312) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702591025301) (lf 7379508373079091216430) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879407054862) (lf 11812503588) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1108019665060905138)) (node (node (lf 48932092846103) (lf 1008906378532118582) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703129) (lf 140747891376140) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426780905495) (lf 134154378182736) (lf 65426780905495) (lf 65426780905495)) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 8265042144118633463824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907571875973) (lf 8560036922513145774088) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 1071975470382039128) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 7379508364282998194206) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443769540) (lf 8560117990604973473806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108541542600)) (node (node (lf 99516071190675) (lf 963857187447791646) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 7896125293534955274286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223433) (lf 118758396592166) (lf 6510223433) (lf 6510223433)) (lf 16577880247)) (node (node (lf 101715094446217) (lf 963880277192015939) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564827) (lf 16375832692) (lf 1564827) (lf 1564827)) (node (lf 1108004270019068102) (lf 17181802604) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3522833)))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777367054) (lf 7526956208386795044880) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819292319) (lf 1044949473161969744) (lf 12819292319) (lf 12819292319)) (node (lf 123709622509769) (lf 8560181053094384680996) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 40134926082057) (lf 3342675) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 6641611576436974796824) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120453701) (lf 8560172030501967134728) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 8781695115361749106744) (lf 7315693637) (lf 7315693637))) (node (node (lf 711647915559436422) (lf 864780748316999696) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7717937171) (lf 819750793317302312) (lf 7717937171) (lf 7717937171)) (node (lf 114912724082885) (lf 8781478922788425629716) (lf 114912724082885) (lf 114912724082885)) (lf 1957999)) (node (node (lf 87421443301523) (lf 900815587817930787) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 7896071254737473241142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443449555) (lf 118759604551736) (lf 16443449555) (lf 16443449555)) (lf 1693417238545760312))) (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 900799095143464976) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 8559964864919107715080) (lf 141300197728441) (lf 141300197728441)) (node (lf 1728667) (lf 8707691956389057855526) (lf 1728667) (lf 1728667))) (node (node (lf 900799099506311300) (lf 3408225) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12685025421) (lf 7896026202248525037592) (lf 12685025421) (lf 12685025421)) (node (lf 57730333810761) (lf 11812306956) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 8560262136579375169606) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015049) (lf 819738698689306648) (lf 97316511015049) (lf 97316511015049)) (node (lf 11363716797751741415444) (lf 900825483422728232) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8707800064226900869260) (lf 6125057705276382412822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 202317522337872)) (node (node (lf 6715326495144419672198) (lf 918833290969448500) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 8265105227498765598796) (lf 35737953542169) (lf 35737953542169)) (node (lf 990910679371776148) (lf 114362497499206) (lf 990910679371776148) (lf 990910679371776148)) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 56628003266567) (lf 8264952072126085890064) (lf 56628003266567) (lf 56628003266567)) (node (lf 1663171) (lf 6125057697579801018376) (lf 1663171) (lf 1663171)) (node (lf 193520556818512) (lf 140750643134532) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1140957189) (lf 3482023) (lf 1140957189) (lf 1140957189)) (node (lf 61026049777679) (lf 918821190502776862) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 101164599672846) (lf 119310502125705) (lf 119310502125705)) (lf 16577781927)) (node (node (lf 10134659219) (lf 86865915215902) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 7084369475098456277038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223437) (lf 114360215797796) (lf 6510223437) (lf 6510223437)) (lf 958565)) (node (node (lf 48932092846089) (lf 900825483422752832) (lf 48932092846089) (lf 48932092846089)) (node (lf 105565532897432) (lf 10403102742) (lf 105565532897432) (lf 105565532897432)) (node (lf 103367511405016791359471638) (lf 129756868477016) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211529))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 711652306692849688) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 882802293115224072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 140753059053672) (lf 1876163) (lf 1876163))) (node (node (lf 3154255887) (lf 3391869) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 7084369466302363254814) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769480) (lf 1153040261392826382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040960235)) (node (node (lf 10268876933) (lf 98959536488483) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 7379517383576880857140) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 135251071254566) (lf 114912724066449) (lf 114912724066449)) (lf 135805189939383)) (node (node (lf 972861642219094152) (lf 1008916280780783688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855787295240175770) (lf 828752501791981604) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1108003719927611542) (lf 135256305746036) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 104464276209814) (lf 6420178585559972954128) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564831) (lf 76974940848136) (lf 1564831) (lf 1564831)) (node (lf 15101272217) (lf 1153049058962374692) (lf 15101272217) (lf 15101272217))) (node (node (lf 79791760605869319544422404) (lf 3473751) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 7527055291976643887128) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 7969885227341442498568) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 8560181070686570725444) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 918813493921603600) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 963865983540641832) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 9002893894868871446548) (lf 112713566560397) (lf 112713566560397)) (lf 7449927727)) (node (node (lf 100615985504407) (lf 963865983540641827) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 8265042165009354391606) (lf 1515577) (lf 1515577)) (node (lf 16443400341) (lf 134152767569976) (lf 16443400341) (lf 16443400341)) (lf 3113068))) (node (node (node (lf 4630618117) (lf 3408175) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 6641611572038928285712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595545776) (lf 11812274184) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305037) (lf 8560181054193896308774) (lf 15101305037) (lf 15101305037))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 15906349221) (lf 7896071238244798824472) (lf 15906349221) (lf 15906349221)) (node (lf 99135754527527676485877828) (lf 114358605185036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 8707908146763358076998) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697043081) (lf 864774695835664408) (lf 114908697043081) (lf 114908697043081)) (node (lf 99517816152213) (lf 918844280247222312) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449747527) (lf 140749300744214) (lf 7449747527) (lf 7449747527)) (lf 7852679251)) (node (node (lf 7896026205551489900678) (lf 1008905283517022260) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 96767426232328) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854576788) (lf 130855172161606) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 7896026197850478526480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 7969732104954111623176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474257) (lf 972891880533196880) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9731940491) (lf 3506547) (lf 9731940491) (lf 9731940491)) (node (lf 11142328850567594852366) (lf 6715398556030482104350) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455598217) (lf 118756785979406) (lf 114912455598217) (lf 114912455598217)) (lf 860261)) (node (node (lf 7748434236364146507923) (lf 819741998096760862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8264961095818015064110) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 130852890460196) (lf 5436416017) (lf 5436416017)) (lf 16443547829)) (node (node (lf 10330573028832560988168) (lf 918839882200670272) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 417835) (lf 12349300792) (lf 417835) (lf 417835)) (node (lf 135804250415315) (lf 17181638744) (lf 135804250415315) (lf 135804250415315)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3539273) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 7379409281792660979736) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839052807) (lf 1044931879700856840) (lf 5839052807) (lf 5839052807)) (node (lf 1892547) (lf 140753461706862) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750407) (lf 3506557) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781442908838841073806) (lf 8264961087021922041886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 876619) (lf 11812372500) (lf 876619) (lf 876619)) (lf 16040943787)) (node (node (lf 1237015) (lf 109962102112296) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 7379562419573154644020) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912656949392) (lf 13288996934) (lf 114912656949392) (lf 114912656949392)) (lf 7986913337)) (node (node (lf 972878684850651272) (lf 1008918477656555596) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 1044926383417786406) (lf 1564735) (lf 1564735)) (node (lf 53332287348761) (lf 6789149506826970382372) (lf 53332287348761) (lf 53332287348761)) (lf 3293463)))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 7379409277394614468624) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 7674512142180183867400) (lf 175926223028280) (lf 175926223028280)) (node (lf 778323) (lf 1044931881714122790) (lf 778323) (lf 778323))) (node (node (lf 110510650499207) (lf 3359067) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879669901) (lf 7084360455804573614104) (lf 11879669901) (lf 11879669901)) (node (lf 48933166964745) (lf 7969930263337716285448) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 8560226106682844512324) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 1008895936393117712) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412501) (lf 918833285130780712) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724033677) (lf 108861718052886) (lf 114912724033677) (lf 114912724033677)) (lf 131407344877742)) (node (node (lf 118209782161559) (lf 1008901980485607470) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 7527172407557188288576) (lf 3825655861) (lf 3825655861)) (node (lf 16443449541) (lf 114362363281476) (lf 16443449541) (lf 16443449541)) (lf 17248936127))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682161262724) (lf 7527055287578597376016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620096901296) (lf 114358336749576) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510338079) (lf 9076843010646034153510) (lf 6510338079) (lf 6510338079))) (node (node (lf 9597722763) (lf 3260771) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877965000868) (lf 7896125281440327368728) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912455614661) (lf 135249326424076) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 1153051260938453072) (lf 16040927463) (lf 16040927463))) (node (node (lf 936828446616682632) (lf 900827138058944536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916265447573) (lf 1008918473160097832) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449665551) (lf 7969930271034297679894) (lf 7449665551) (lf 7449665551)) (lf 16443662515)) (node (node (lf 31337759301653) (lf 864791188510081078) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825541145) (lf 972862740790706184) (lf 3825541145) (lf 3825541145)) (node (lf 48934106488855) (lf 118761215164496) (lf 48934106488855) (lf 48934106488855)) (lf 3350935))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1543626759) (lf 1543626759)) (node (lf 127005338427527) (lf 7896071233846752313360) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840344261) (lf 792724803009429512) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589652184) (lf 1098992670099800144) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 112709673787525) (lf 3408249) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524510351) (lf 7895990176750040891422) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668971721) (lf 17181032462) (lf 128107668971721) (lf 128107668971721)) (lf 7047028777)) (node (node (lf 1677893637) (lf 900827138461597726) (lf 1677893637) (lf 1677893637)) (node (lf 30239992635415) (lf 8265006131814288850990) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436448841) (lf 101166210285606) (lf 5436448841) (lf 5436448841)) (lf 7986798679)) (node (node (lf 119307280507029) (lf 1008911876090257472) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548459) (lf 14496784472) (lf 1548459) (lf 1548459)) (node (lf 135804250415255) (lf 135255500439656) (lf 135804250415255) (lf 135804250415255)) (lf 3162383))) (node (node (node (lf 7305658333200028598407) (lf 3490125) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 783709901133512728) (lf 57728185999369) (lf 57728185999369)) (node (lf 127007083520135) (lf 7231952413996934955016) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925283) (lf 1153029269094957112) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 112163272884259) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953460911) (lf 8265006123018195828766) (lf 12953460911) (lf 12953460911)) (node (lf 1053954476615417994) (lf 114359142055956) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 893035)) (node (node (lf 47832447000599) (lf 112163272884264) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 7527172400960118521908) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 15839133804) (lf 1728595) (lf 1728595)) (lf 7852597337)) (node (node (lf 19059081228) (lf 1008923977362178134) (lf 19059081228) (lf 19059081228)) (node (lf 4228309039) (lf 1044936279022436408) (lf 4228309039) (lf 4228309039)) (node (lf 6510288969) (lf 1153012775078117412) (lf 6510288969) (lf 6510288969)) (lf 3391773))))))
set_option maxRecDepth 524288 in
private def p37928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x245440282911e861f941dd87cb14a627044e18b6f0db60fd4212884f10a2214c3e087c30f8a1ffc4778829119a080c3ca87970e5e032c3a5874f0dfa1bb438a8667058a22f411787b5050e0a04411808504b11f2e1dd83f9083e213c3e088ef0f961d6c3d4871d0dd23bd43ca4f0b8db61cba77ac7750ee637323e5c3f907763d0c20f88530f8a1f8c42787c111de21343e5884105223d247a781771e1624fc10b830906ca090477a82fd0f361c746cc86e90662377c7a8c2711ab13bd60bb80e71e963d441e78d8f1872071477a8a769ea307bc19981f49e9701ac057800d021d3c2e1dd8f4905220fac5ef8bd717d23d2c1e7879b1ea21b3c3748f0b17c13d460fe81f917a60bf4073810f00d604940f7826f06862f427a7c29106ce0dac1848241127e3d3c5e74f4987921b6c6c88f491b313d3e0fc81fd17d21e6c17e8f4d80e6043a7a5ca490db624fc5f08be91e931b043744f478f9621041b34f4587f23c927a1c3b1084a213c7a0c7c111de3cc279cc3f91e191f9631b856d1e721bf43f28b269e732c7414883f5164e0fe41d2841d109e1f043ff88ef04061e5406582c504763ce4375862f127e0cc46c7877f1b213cf63e287e302453cb6427882f91e21ffa3f2c3f9074a3cda3e3c7c70fc91ec63d8882f051d3c263ad870f0f513c1e1e58d728433042c10c49d182aa085a4e6c44f08a218ca402c91514b6201407380ed1dde2be2402cb8b1e0e2be40fc82190212085c039817713a227342a58f090f96224444f8f2d11de23dc3e087c711922014100820302b2032c79e802702aa18cc28785ae9e7b11ac2d7857f0c5a160c2998ba10dfa1d8432085d30c4a14f43964f2d852227444e687970f2a1bf43a88b7707ea24fc18980271e47038c11c82c49e1327444e687fd11da08043ca81590e9216c42db858708d6009a783c64508020834404880b0f961f044768f071e622dda783c8ed0ffa3c1c5ef829107ea24fc3cb82030dfa032c1628331165e0ea46c74f0791da1ff414883f50f2e1e5410186fd0f061dfc06582c504763ce4375862f1b2224ee198893e922b152c48a893b15f23c1c7918f091e4e2dda784ca5b15f203b43228f089e47296c57c80ed03fa18bc5e4810f1e7a01dc0398ba117b616fc5e74f098ea21e5447688ef11ee1f2c3e087c710121f844028209040205dc0ac8161156607bc04081249e0f296c076864517be3c9c5bb87510f2a23b447788f70f961f043e3880911be2014104820102ee05640b08ab303e20e5c783878e92773c3c55981f9042e06ac5d085fd1e4e2ddc1db8f22922b152c49d89151e123cb2799c42107fa287a796cf3307623c9c7968a489e573ba43984f098c5e2f7c7848bd71e560f0c7a08a769e131df43c2878317d22f847848be69e830ff4210884f1e7f1f0479cc7ff11de08043ca81590e9216c248ac54b12763ce43178bdf0bfa245479e8ef716053cf63b68f3b8bce1ea42f5844d1e75245648a8a650eda179c3d485eb1e771b2403d84869e730ef47994f37883e3cd678e87969e673c9c795cf2b084a213c3e088ef1e5a3cc63a887949e5f03b47724f2d9dee2b9a795ca1f14923ca61fe87511e4b107c78e8794927707e410b8f0f02ee06ac49d8a0d14ca0ef42fe8d8f06e224fc524875102c21e540e988ef11e21fe249dc1f91e1e3c9449d8f1b1e4f0c4449fc29107ea0fba49dc1f90432042410b807303423c3c49d893f004e109442787c10ffe23bc23582010f2a05643a485b69e4b07e410c80e7077a109442788530f821f143ff87e3024a3c8c0e582009e4707e410c82171af6363c1758f2186fe1ea278fc7931e3b3b9c4274f1b877a0ec45504f1981f6287a78bc3f51e2b0c1c1614f1387f60fe45a84f1184863572786c30b06cd3c060b881f69dfb3bf4780870f0e321ea45ac875b1e0607e410b821902ee01cc08880c50c6615fc2f18b630c823c345a883f9084221343e58891113e174c29e86249e1b07e410b837f1e1e2a541de85fd1b1d3c0e77b8ada9e033c045ac8f030f363c34210842507fa0fe41de8adb16a22a54787c1f9032e085a786c84f10a61f043e288ef119a1cbc3ca877f0ee63752785c77f0f293c263b58f049e033c04781c3071b013c0677e879b1e063c04783872f11921f0447787950eea0c1c6bd4f078db62cba782c69b0dc13c0e1fd842101de214c3e287e3119a048c765872d01961bf478087790ee62f7c6e98cd70226085c0398111018a18cc2c985329e030c1c6c24eff902a208647488209dfb296c51e83fb0e32108442788530f821f1447788cd1d961e543bf87731ba21e6c6ea4ef38ae215b47798417082a1e7c50f8113147a3bee07d8efa9de73bcc20b84150f3e044c77b8adb01de3bee38c8cda9df30c1c6664ef781da3bd63228ee49de71eac20b84150f3e2be45ac80ed0e32336c089c113002a045242bc7c910ad20f63e4883c91771ec445d86669073233c41c483591f620d2778c14f004d3bbe0fc82189ddb160c2d84eeb8e5a1e5c774c8c91dcf23c44774ee587fa1084771c20d1dc3213476fc8fb1011204645b88109dbb032c1614edb87e210d276cc3f5057d3b5e3e388049dab048c3ff88f10fc13b4e2ac8ed18c7a193a767c67b0ce607e410b8199032e1dc2766c63f07fa082a765c7190e5d3b2627c852a9d8f0e8c211c3f90845) (ReplayFast.packedGroup 6 0x4052815d0251659409e8138ff90e561b6c36c8b26a04f409c1d490298db63642813d0150db22cec812c5591dd540563958ff9a02a23227f8c4731d511f061d587c0800b1eb430a80051b6637046d18d91091e408c7fc40058f5a185430486db0db21b5c7fc9023000a3fc2811c3ab077a2e2a002c223196235246c48cf9006602ec11b8443000a056c80dc009102a23a43d74ff98f5a185430486171556406c55d8761074a36627f8cff117422e2c3b083ab1b313fc61de8f13084a0f644268cf791f6211a22bc6a10e1a14a47fe82bb0a021d2437e870f1ff20f7c1f48291054a1c7c33a86bf0eb2168c18e834b1fe235e467b8d751a8e35f40af84430d12129422b901f843e3d7c11b47c18be21e4447787c1115e237c3c5878f0db61b647698b2d16761d843058b40a0331b646be4ff19fe20e5c2f890190f2223bc3e0884f11be1e3c36c901f14fd408630a87aca03f3bac807901b0f5640762ac8a8ca0371eb430a8ab2a0331b6c3c7901791be40563e088ef0f21404e47787c1202322bc326500f87f6107a806c8f30f16402e3e188e0a013090c70f50078886115a802c8e910cd400e6a38d7d04e235727fec62b0c6214b27fcc5290f3e1e6c15d8ffd1ff1400600180d49fff087c1194ffd8d420adc1f7873f06721d627fcc2bd07ea0fcc3d686170c2a3d4c7fc40b3801602cc0294ffb80da02b27fcc3d11ae636143bd8d7c9fef280c1de8a2c8a530aec350870d056614642948bd50b1f163c3194ff5942228240c48a009fe71afc3704ff18c2e0f1c3d64feb86c22a0a15dc6a10e1a1e6c3cf82bb0c5618c432e852d0f5a0acc7f88feb0eb13fc61f084350c5e18ac7f7c3470b5d3fae33a86e31fcf2fa45ef877917c10aee3cf86a10e1a3f9c15985190a520a9c15d865d0c660fbc3d6873d086a0cd43ac4fe78f3e1a843868fe70cea1cfc31c8fea9fdb110c34484a508ad3fae3cf865d0f5a0fcc7f4c71f05220fba7f3c6a10eb218e41fa865d0a5a1eb431685af068e0cec21a82a107dd3f9628a85230b2618ca7f1c3210d1600e411a4fe18522030c0864fdf882e085a10dc19904353f7620b87a69e1f103c7874fcf9f9e19327edc63908ba14b27ecc76d0f493f5e200817904153f5620180fb04193f4e1fd84209fa3193c7e7c4211f9b22d445b8854842f07e410b4fcb85220bfc17c4fc98e0e3baa7d8c7ab1ec3102c3d347b5800e203221fc22700861aa41a2823e887b10fc1ed843c816b02d400580b28f671f3c00487b50f6538ce37a84fe891701ec2454d1985fe27023fdc8e30ff5122e22685e50d9a122a242c4150f51045634f86e4810b016402d805d00ae01540428cd31a3e35dc6b182e504523f0c6d981150d9e36ec3bd8d8b06f6098a08acfc31b6608a47da826b1b160e243bd8dba810f1a2c11940858232016402d805700aa02145e78cc71a32346c17281151eea103c10b40858242016c02b8055010a35e466a8d6505ca1b447e18f751f6a37041c48d8d0ef63722042c0850106021c08c805b00ae01547d884850da23d847da8e331f963f0c7e48cd89c671b447da8f6105ca38cc7e4ccd70f0a333a7dac2291f913d862268f609f6311346ae86d11f6138ce11486d105ca33642648fb51c653f2e7ba86d1089a04540d5848a9f930dec1344fb59f6a09a27e3c4110f453f1626486e88b4b164c2d286329f8708a436282669f831a6c3714fbf86320fba7dec6390a6138ce22684c90d861222715ce2b0ef238ca71ec7850ef638f27ddc31107193ee600e81b09f6f053c0da4fb5833e2a1a242c055090a3ed46b34485889a12127dac0551f3e35a42268fb709161b347da4fb780aa3e7c6b485e51f6b1de46b74fb3897e3e627d8cf9f1f32122c6be84c70bca35ec3bc8d849f5f112c1138051004d3eb628e85789f57160c3194fa989863e727d3c51d0aed1fae47587ea9f4b1aac028846e90c722ac4314fa391d6205a7d0c73b0ee112162ee84c709093e7e2648f9d8d863e627b0c5dd098e122240fc15107dd1efe3df881e8fdf1efc3f740c983fa032216ec2e305ba0fba44ec8c5113920267b088089f3711342424f99889a121a7cbc6d105e93e362268f8c8f93204c32787c911713e067c088089f2b150c7c9c7c5101d3e467b688ec9f1f09ac36586cf0f513e3636884869f171b3c1344f89845209aa7c3c153035d3e160a781ae9f0715fc2d7488391063e0647d88ac9eff05a40b780269efb18e42d74f7b889a122a7bccf630c9d3dde22686d109153dd611486d104d53dce31b856d0a593dc62c185b48fb723643ed4f6f8d121a3c3984f6d91f6220a7b5c16510c21fb646287ec9ed318dc2964f6791d621727b2c6d104d1224647d8890911320bc45747c58f8a22227b1cee7115d3d8647d88ec913322dc44c40078f862252002c007000a000434b8457046a3d7e43188ab10393d761f987e491372174475889a9eb707e40fe810e9eb320fc47188f29eaf0a4417a4f558d821b827a9c69b0eb219d437046eb8dd61dfc3c08d8e8dd736443c18dcc8dd31ba433486ea9e9f365c6e987851bb93d2615e83ef045e0c241954efd9dae23da779c0cb0dfa1f924e1c089186d23363e288cc93830fcc21a4915878e3b6a402c3e905f91ffe115822d07dd1f9614882c28f9713ec31947159de615c42b686590c6e152c3d58efd0592)) (q (ReplayFast.packedGroup 6 0x22ac3ee487d919e21f243ac8cf10e920ae467882a8fc7233c3f1487391c621ca41fc8e3107d20a64718828906323c441843d991e20f6243dc8f110f5229647d88a4909323ec424484191f62102453c8c511b51ee646c87b88fb323ac3ec47af91d21eba39cc8d70e71229646a87388ccf230c33348a19182199a44fc8bf0ccd18964548624911f22943124849913e1892419c8a70c4920c645086248b03223c2c043d990920f62147c833051d1ee6418828e80131ee400447b78f6e00223d7c7af00111eee3dd80088f7b1ef4004511b8d92120a846c60920911a46034908c86ab11341aa426b845209aa119c6910465086e0fc821a9c67113c7194fd58c8a3f527f1c27b1fc534662038d189f6b01e47da415783f6055a133c22904cd0996114826489ff113c27f423f844e08fa131c22904c512262268488863708b418d421583f20852109c1f9042511be225846e9f1701e47c550e38d9a438a845c079211542c603a90b09fb310447ec4f7580fa3dd27d2c44b1f49446628f846ea22f160c2f35115831e009a163c0ff004d0b0616083df058d444e2628f98a22304bc055510f80e23dea87bc4a921ed44360979084a21700ec87b510980e2441e3648f988a4f1a8c2935105927e0c1a793c40d1e4d440e037909e904f212c413510189f614c287fc36f07dd217602284db20e1116601d8445104623ac42e8458a1fb02ac87dc00d02213e2e11483891f1543e6114837d0d9e0992134c22904d2099c1b782dca13f08a484f45db8d9a176a87bc4430d121162827cf2d0835228e22288a29eef01f47bb45a78b4e413a87ac44308b1095e1108256a1e70dec1e750f182360252822c07904520e248224f6584523d92877c02d0396025a451c5bf08f12256312889511c6228a7b2c37b1ec943b603b8f7aa13f1b3c84f50eb8de218ca874c6ef0e19439e7f28096831b05240e0818ca1b3079c86c506d80f641b22c8c5910c65439636186e0a1c7113403d85e50911438631c85b0a1bf1b0c243c44d00e2121a3efc8e90fbd42de0f290b6a1bb007408b50db83d2436602080b0a1af123437050d5891a1ba2423c8fb108e0f6222bc69d08ad434e157813ea1a30fd41a950cf88660c1a850c6c12141433627286e8a19719ec38f50c986b24232863c1e9008202b2862c44d0d86134424350c384523d922dbc1db016116ce2d986270b6d43061f982bca17f1b8c85ec66b0e3d42868508770a1771b047e0506189ba418285cc03b029211640c6885b0fe323a43f845278896012c29350b78bbe0dfc0d950b582920632836c6c3089a133483650b38b0e18ca858c2e51f8542be33b8679004d42b61b883eea0ff0b24088486da0fe21b2293c52708dd42ae29285170c6542a62f08632870f0e0c1c383ee917b23ac45e8666a14f1b0c2619060a14b136437450a3817e04ac08850a18cda1b8a819c6990dc5026e110805b0d7640ca04cc41507dd000604c80010135427e1be8268a13b110c0188458a1371bbc38f4fb783ba3eda84cc6c10dc5425e34c908ea12b20bc4054fe59fca2172849c03120f9424634d908f8d8a1b8a846c2210d7a095a845c6c51f6942261148268a10f105c3d2508583d602d2157c2af053e0fba841cf6710d142063b886c71f6141fe45588248bb31764319507d88861a4c22c4f8d80fa3e3283dc60d20f3160c2f550778e761a9c34250758d72171c23c5073812e1f4e45587d2a0e3078c1c9c06d01610e461c883e307253f8e10f8fe2a0df102c48a506d8bba1222835c00f001606ba834c00b0361120e22684828feb23143fa435580ee121a1a8c35507ba0d427b2c07d1ec9419e0cc85ea8bb7176c24150658ada414a831c4d520c31a74370505f88221e920dbc1b719f2072c6c741b78392073c68041b3836e005c0d9505d875a415a82dd05b20ba354c13c8d90a0bb09f413f8d48a0b7310c61c827b186541661fe863f1f9d415e1df83bb153d071e0e38d011b1e06fc69141c7a0ae33e40e38cf0a0af07340e08d1ca0ab053c0ba50538c6a185432e50518ada18dc29a504f8b2a18ca477c2d711de23c441b504d8e761d62825c73b0d4e1d62824c6350cb90de61bc837307dd09ae207841304d5411e206838a9d0f053c0d84e859d063a1c3908e848467087c01a82329cbb02fc0864e5b9cb639743908e5899ef0f6467b88ec93a307e44e88632a08b1b3c13550438f56198a7e5c4071f9541060888293017e0b1281fc3f3081610ea75fc7071d7d210e4718842a07b02fc072503b8b0a1d1a81cc0bf021d1f0e3e18e58a06f0ccc0ba503584560a4c013503386b6095a818c407086940be00c8684a05b11140348478a0570c441f7502786a60f4280ec2290d961a1280ac8210f993fe60358fe0902f025440b8fe591d61f3a72fc58d0c65219e43388e90f99312600b801d021d238614882f2919731243b98c4a8f87397c3b98e608f831a143a086328a53191c3d640058d421c34002879b1fca14a4369859f1fcd14a635082bb17c1115e26c86e085771afc37140058d421c3428087490dfa1c3c15d879b0f3e14a47fe845705620ab415087ff07de0c2439f87590b36168c18e833506222734342871d0d7e1b2400287ab204e186430585f1202a1f0c36d8ff90e5a1f0480e47c38e56232c3e188e10f1e1e1c1d583a90ec22a2a80ad02b0db6) (q (ReplayFast.packedGroup 6 0x14c2949c70709ea4a463cb884b9096142a947c4f50a154a3636d878ca5171c1c285528982ee07ba943c30b24d94a16200864303121d8410783672507210c40652818d4e11ba93fc6cb04c949f62b8865ca4f7161c0ab527984de387a93bc25b020a0bca93ac85711cd49ce32280fb041d49c615e926f8d4a08fa936c32d107e23cc3ca526b8db61cc2934cf2b0f21499e37e8796a4cb2334397526387e60bfc91452618b0617a292fc749069d49761218364a4b7184432f525989ea151a92bc171069d495636d8788a4a701d401351fd87de0c6c33691fca4a315dc331524f87e648ca926c06b022d492e0898ce4a49323dc4458648a48f3e4c2a3522188264882922c5f50ca1490e3668482a4830fcc1829232a47f1bf4161521ba436151a91ec161040148ee8359070a4730d4c91bc3e9057d48d61f282bea467102c3d5843aa463114c0ac85aea45f3ec431a921d08161e94865d0810d8e432a916c40b087148ae1819229880e10ea75ac5f91d69489e23985d0a44b05fc1b352238616211a910c1071ddd487e30b86350cbd4876304865ea4373e4c10752198d8a099290bc83d1119485680588f2a427010c05852118d9a121a425c84b11ed483e479900b0f1d483627f8632a41723d4904c87d0a19481e3519205857a480e14a870ca403013c47851ff8d421d648fec67b0e193b6e20283c11db547ee3e28542a3f301ec7cd51f78fc6203a8fac05b093e1af404b886708f13a1e0ed8e86a3e7281407d8a0091b3134446c4ef180e63bc28f8c6bd04a9455e03a9156a1bb01cc86e81b8a3df00bc3e78fa3010d000604b8085000147b603b9106a3d71afc08a50e78062073c873907ca1ef00b48778fe521ed238e03a88e2a3d319d486545258096149423751e7805a12ac87a457d89a615f28e1c04d2385479634b915ca3c7002c11f51e18e7e0c6a8efc69f057545e6355805122f147761338f272111476e44985c8a3b3030471951d78062025a878c02b00ae43c28eac04d069246428e9c345047d47462ea8632a39f143c319481b903608d28e6c2e521451f463f687d0a3970b3c8ad51c9897e23128e3c69d09aa23128e2c05122f5231602588c4a34f1a748d351c38d3e47061a1823ea37b0c8c8de51bf8d2e401a8d5c6c3235546be35b802b023646ba8dec6950469417634b905ca3771a7c37151b989f21bea8dbc311071d46d603990409037206c0b251b38d6e09528d8c39106b22c9a8d7c2cf012a405412a51ad89be1ba28d5c4c906a91b9e36184cd0dcd46a6099811084d30aa41348669047e0cc414e82dd07de0dd413151a7898611ba8d2c6d104cd468e14e83ee85d30aa414e833107de0ba42138306a3431a7c847519f90ce024a8cec7af23371f5c06a41e383c63fea8ccc043015d465e01d832104694656032835904ad464e32c857aa3231aa411f518f87ea1f928c6c0e10a5d462e0c98156a313064481a518780da07840585185808601bc8bd5183807a1a5c87a8321230321943df8234a2ff01b4055517d8d2e3ffc7af90f4a2f71b1434f9179a112099c793823ea2ef1aac11f517587e610d48b9c3e5058545c627186e4a2df011426b80aea2db01b40f080aaa2d70114057516980e21344057516780e243128b2c5010aed206e3f6881aa2c7011426e80ae8afb147c2be516185d604428afc2eb2145457601e90f4a2b71acc13b8254a2b31f3c7d18ffe8a6b016c13b90ee8a5f14bc3148534a26b208483f8691003a44d283fc6bd00d2208483f8254a2af0bc43658f88858f053c1638e8691c70bc447145918b3a1642451c067114545561e28434a2a7101421b515186220d2a8a7c6cf04cd453618c903aa2970a6434251498ce61c32715c6bf2135354634c82ba9a9b33246a785391c5635442688d4c9aa3354429c8d4e9fdb140c7f64d519c5635442678d4c9aa335446a78d530ef235646ad879b0e4a355a8a3c41107dd451679383cea28720bc100514186e206d289fc3470b5944f63648f7aa27718d42d75139882e3bba89bc6370a5544d61ab81b4a26705ac0ab48fb806e23ea898d131160605e45ca513182fe05ec578512f82fe11e2896c3db072944ae02291298d3a11ba893c3110699449603780b0a247102410951218d3a3fca88fc06f015d380618b815691d723ac7005083a10611e288ec639223316bc888c62d0a59442e03788e89c5733248648e2b1a9d43260388f9a91b301c446c50b98aa628d283bc4fb019141d63dd8824a0bb14148035037909a107a7c7c0c10a2e38ca7a7c5f50c062aea79cc86d0d2138f634c86e09c5714e46a648fb8a0a3fb2478c6a308dd23ae70282751be923a617388e38d96099a004c7ed0011236e368848891b31b0c24448d7838242e2002c6ef0009235671e8e2a919f08a47c746eb8dd63d3a462c44b2231230e03591109183112c83b48bf888a41d245bc069219122d620c905c9157054481b4087843e021a11bc21f046d08c610f8230846b087c11a44558886115222dc44308b522a61cc8f3884b3088412c42518442094223cc44508f10956110825484a7088412942198826086242cc4a92215211642c8844905b2164416481390b2204a403c859100d1f9e42c87e6906722dc419488b916e22d243fc8b71115212e45b887e8f7b212c3de47d590961f523ddc8ab0f751fde45587f68fbb) (ReplayFast.packedGroup 6 0xd482e517d807a45f28a0c15322813d3e2ff8f4e8b0311242c0428f84460a3a3d8c2230f611ee611187b8a39b01d48e6533d82664cf28dfc03d237d47c603491f0a6d312ac849507d807641f2743c06d1d0d176e22685da86771024777421983f208620a8c33b02a144ae26e912a91b701f446d536788124b929b2c5610c9d4d8e301864d111248f29b0cfa50a4e0af292fc82f1dce080492f879483ff14ac297862d019616d40ac81fea6bf1eb47ee535d8c7619329adc3bd08494d661d08424a3ef08348fb8124801302e40198008a6af190c0bd820aa6ab0c1421d5353832e103c1c5525385ea0be405f9252a46f0fd491b834ca6a31d44195533f81a2080a291c5150a4618ca1b5c0310d120dac841d33f012d0dae35880310d1217f484190f486d30dac1e9836884d709ac10b52e9a5d2172a8f0c32702c905460a891e0a2b7016c8ad534f9ece479286fc4dd21bd3386036814f03b606d2436c8a310da465260dcc1b19c609dc670534d8c0a180c2fe8baca66707ec0fe9332a68301dc9a04bc5978a046c5e44235864e08d28cfc073022d46065ec8bdf09222f6a603c697233d300e34b803d230130066008c070926300a78ccf191479467e01e919ea30341f41939180a69700f434b8ffea1af1b1486b534780ee3d6a817c01b205d467e8038f5f1ffd465e26a919ea1af1a6486b5073a32e0724839881ca32f1a5c8cb5333844e0124013532d8d12401a98dc4bf233d3de67bc8796980b1b2438f4bef97aa4c6c5f14bed80ea30125dacbef17822ed413a8bb897672fb45d98bb504da2ee298dc02907ce0ab45fb93098d32354484fd0990f512fc65f8909f1781409e3b6839497ef2fdc5d84bff8d960b9c84d4bf597ae09fc5f04befa04e2ffa5f6cbef04f209cc5f64bef97ea09bc5f74bf797a209f45f04bf1a6122fdc1378bf0a61309dc13e8bec97ff2ffc13b8bf4a13f2ed41388bb2a04f09fc1398bf687d70fac6074c0583fa07e4172810c97cf076c0554029980a00a484b8bd2805300a45eb826d17cd3f9e7f3827b04ea2fb27f3cbef04e22fd2602c02917ae2f8413d8be7a68e2f42014c02903d62f9c602909f212e3f9a602cbe70052301437480a7215e40ca5f3c029014201bc5f38c0597aa4d241568bd097cf1a646a88f5507ce1ea21f5cc05181500a698d8029008a010c01f804117aa0fac33586730e122f145e88bd90d2e409c5ee850517ce08dc40e8863237e23ec24686e517c12f9e5e6831d064e47fc5f350278276409c05a50e58d3243921f5d31b07d602d40058041008a4c2426784e117b63d6c5ee85391791409e270930887d74c6c01f8bd5008a18c4315813b060a14b498d804100860f841f5870d0d42409a98dd34717aa4c6c05590af265a0c0437190af04ce4d2a996c1fb03fa4cb298dd31b00de4d1c9a58d5117ba01c4999534b97a24d265e9827117c14d1e1568bd4a68b1b1c38f534389ba1ba298dd31b02762f5298dd3150c5618bc05a84e1263543be7f290eea68304cc7ad51d38d52474a99fc7cf1ece43d240dc695064e206a77fceff1ffd205e34b803d102e3ffa99ec2eb02251f7e13780948ccb01e41bd826281fb08843ef882104aa094407e866503021eba99dc00b022d4ce603a8116a66f3f5499acee1083d4cce5ed853717c9469603e91a497e72fcc13b8bfa801300240b253318d92426a997c1c50b7e47d2996c66f0ce2009a98ac6a3008a135c98a530ba6162f62995c4e30dd1300624c84a518014ca63628e3ca64f07ec0fe844b008a009a602c48f18094c9636087a8a6473bfc12a532180261a127cbc3ed07ce07f40fc81171f2e0d5298fc05d08f14c76377901ca63716bc0fd862b0c5e44fc0ba519f8d464c5245fd19f117d4c6611c82bca62f1a8c26993158a3a11ba989c273039e025a857c1fb03fa42ba983d30704654c462639106a61f01640de8090a61b011402085aea6172f6c2498be0a61318ac31785aea60f20743e98000a60b18fc96d50b58b720d5c02c81bd21694c0e1fe841ea60305ec10451798da201f48bc52ff88a211342f452fd8d461a842d652fb8dea18ca97cc22b04520bca97bc1a30352009a97ac5830bdd4bce2c1860b0b5d4bc6225844f0a554bbe20781ab042d4bb627884e90d863dea975c40f032e084a974c54325cf1f1444b52e58332085a971c40f034e084a970cf810ca14b7e3f388b8a5bb18b42f552db841a4b667c0864ca5af3a7c65084951d510bee37884fe85ef0bec1f282f6a5334a643cb52c58eda4b1296ac3b1074a2dba969c19d03e94b4620a87a6a50b03b494252cf8c221972966c40b0f564b22965c6cf04c94b261f883c708714b1e03a8262a58b067c1c752c391ea1b6c4668730a437100c38c864509ea03ec90d52c185ae485c2a3525f82b2497a95fd00d0f294af63878fb0a5771eac33052b981f64a12408c81105ad20ee03c82629023204441d4f599eb20caa90ec63524394ade185839f0655143627a850ca56b096c82352b38f762282958c7070f2d3a3e36d8e8ea2ab10148aa52af8ea24a1a747c35704860ea4716927f1d1d4ab644588e4a55707c401f92a980da02ba953c571254b18dc32e529f81ba4a7a951c2910602105417c52a1875a107294fc0d7004d4a760659208a5370c441a75299906623da454c76111514a5e2d892958c5a)))) (q (q (ReplayFast.packedGroup 6 0x8b49fa5469a5622cfaa33d35f05d63bbaa2dc7971dfa080aa20d44128a2516aa32cee7105e080c3cb80cb0dfa463aa2dc7ad28b5086e20a87ad25a2421c38e82eb04361dc2a31cee7105e0fd492f82030f2e0fa40658f14a8c30a541f7435f9dbe20d41af88468f8f1f1c092545f832a4452a2ec06b015d516ea128d9aa883516c08c9441062250641fa842124be213a78ac6fd1e29516e08c87ad060e50947245459909e1082a2bc41701ce3bbaa2ac3f507de0d2c11c9034a8830fd418894409e7b3cf44075453831e49eaa26c55708e6150aa1ac841106a090c1d09434a55307dc95481f0a7e3023436f82869c73032c7de41ff980e4fc471c81fea7ef100c1064e399c722bfc9fb944d28a33c9c3d68beaa89b0c449628ba90c862d7c0758403041a202c18883f524bd4fde71c8aff172210049fb870f166a1914076855d041a203c4668f0aa7ef4fdca26544f83f60c4c49f544d972238e457f944916bd512ea1d820086db0b441eb836ca89303ac20087191faa203c41c82d904862cd271ccf0f0aba38e49af8e8f0e3a27744f081f9082e24fc18a871b0d0a08ec1fa879b1a830a445c887710436066417882eb1a820afc3858578a7ff042c9ff5447847205b41a84e399c723a3e3d690869c732d7c38c935f268a1b1c3358b9116be2cd43718e8e9a8338e46a083591d1151161d58ccea88703ac201938aa81f4d4c0cb940f04cd510620881f926a6065c1f78215052601d4088543f908a23e2a1ecccf258e357aa1dcefd0f2950e608993c9199d50de0738214a86b49741eb82d0a8671d249f654319dde02fc9dd542f80f2099aa16c3f528574f041f753e795ee191457b93e7041950a63228fd6a84f0ef41d28ab0a84b0eec1d28b2ca8473cb421053b58c724ed2a10cee10841507e1fe83bd266a4d5aa0ec84f0849506e1dd83bd1519301e6039412a8330fec1fe8ae0a82f4bdc10b54158dde0afaa09c7ad2709504627d93baa81f01d410a540d919e01d4777540b8cd242f2a04c17f03a5501e1f782950e3d50162ae8124a8072b0c0c48a7ca8030fa41ef834ca7ff042401349d1842e27440da53fd95622e740bd8af6980f07fc9f88c06a7f70c543a353f9919a214a603cc0727ef1eb496853f58626009a603c7ad180d4ea69328852980f4ea414883f527ea1c2c11d82bf05ce117c280848d1b3635c46ad8dad04da301a9fac71b0e3a10545f58f2727e627249fa8982a7531eb49d453f58742366a9f9c3f5127e1ffc18a8684a7e30ccc0ff53738c7211749b985ac90233f54201881086bf0b441af8206a7df1d241a953ed82e24eaa75fc76b1d7d1f1e3e38854a7d70bd49f182f89993332c664827119b1452e3ff914b07dd4fa618483e906ca090417e53e781da2bda9f2c3fd07f22bda9edc3fb27b54f8e03a9088a7c33cb421253df999a2cd45af8b91258e3c429eec28905894f6e1fc8b56a7b3048465753d787de0cc415e53d5862a0fba356c7570d594f4e33686690ee14f469a08352a79f044c9e48cdea79b2c647ea8ad2a36b085c8da8eeea7970fbc3ff82950d094e961fa93a4a79303bc0768ae0a78f4cfc59f53c5a66a3f5a9e0c2932777085c77780730221468e1fa833123453f1e00e81b486670ccc9dd87ad27824ea43858b5f166a0c1c36d8e6f1aa21b8c84c86c51f8e389c1218b90a7874d1484353c197d627744f08415127e0c549d487090e161a1438e92d0a77f15e46e553bd80d608529ddc3330f5a4e145f583f5082a0a4449f83310aba0b1459a80cb0db6080c40187e3119a048c39780ed0e1e3f7457f53b9986e4e5c6ae510f89e2443c273539780de098a199c3330dfa0e5c9cb493b85220fd45ea893b05790b4e1eb82d2a76f05dc1b343338f5a0cca9dac45d0a554ece076864504190cce1999384a763421c9a28fdca75f36b46038d5aa75b182c9304bfd84720b02199cbeb228a10541488bfd27522fac882833506664eae22e86190b654ea62bc93a78aba372a5fec3f517fa4e9615f93a386620fba9cfc4170f514e661a182c0a7271c74342539186620b120ffc1ff0dfa2df49d093989d7f1d9c34241ffa7261eb45be81ff169a3f4c427882f1dce4e949588b8708ba4e420ffcb7d0aba3afc9cf86d303fe23d447c88cd10ae1cbc210870f07fa3f7457641ff8da61e543a4863903fe200c46693a325a14e965be8aa7077a366a9d1c70f0e5d4e7e9cf93a187762c8a9cfce910db62c8a75fcb870af23afa9cec0ef199946e614a91b8a737215c20f539996fa4e5e79a8424a72b3b9c3cb539396fa0e5c212884f1dce4ac45c38b7d072e10944278ee708ba20bc1e893918c324e3e100879502b24e363a485b2a717190c106538987fa08329c3c55d0e594e161838d86a70705e410353818e3646e29bfc85708414df620783eea6f70a5437d537983124dde321820aa6eb1c1c2b28f2b25614dce316852a83ff117410081ff02b2137c2d953718db637829b7c45f0d594db61dc8424a6830fa41625313866e0b12983c2c1058a0a44183436b89260daa8f0c03923c121b635e886c9f2f4d047cb51af80b64c4a01ac035260d43de25490f6980301848d7469588124d5211ac69504690fae60083eaa58b1044962536b8a9e1432980c64326014c3e016930e800300ac0004535896a14d28b0c13322c1472e02d91caa0bb) (q (ReplayFast.packedGroup 6 0xcc415e81192861410601f80aa9f0f4eb43b84d0980da06ba663c2bb213d317612183a91c312fd61f482bc906f086c0ca883707ea10d45af89e102322cd46b98bd517ea0c441f78c5d071e1b3c133807525c633340758afe98bb35cc5fa831100f2099c3628d7d04f609fc6a38c37047246249c24bf5848209949dc86c504fe35f241bc3f5086a20dc5af4bed807e02b241bc3f5086a278408c8b351e2235cc5ea8d5d172209cc188838b186e01b49c2819128a906560ca8837298a43e41e0843324fe1e8a5e3cc5d18d520de41b819502320c1c2198beb086635c48d18bc39ab609c41378de1189a1ba427193a6906f065410d83f502322cd42198beb23464f3c168ceef210e0b44039821685a33f743639040859b2f2c5e1811b178d0656a628195059a0b44188822907ea10e441b838f0d9e1e6c133801b00de2fb41a6909120b52fb618883f504760a741568ebf29360fba41bc079071223a43d445a997ea2ec21aec6cf00ea099a168c31102322c641ae947f15a6100c12083f517da0fbc14482d124be20da1aec2171dde0e24471939e859b065412092cb258e098c03c82cd06ba099436293971a124f2460c827f19b10d76a3f8b2d287a331c1ae8cdc859b50340cad4c507ea04640ca82cd1f0e10e4188838b071a1e6c3b591b5033606442d4899d1342515436d81fd17c2009c371869b288d46d6188838d0eda1dac1c59385236a52ec5d945a986220e2c1fa819b0322530ca2a83ef139a0a74a0085a90695530e0fe8bd317ca04341678bc89f0f0b34188838b02ee06541fa8b1928fe2b4c201820724be202a166c195059a530c08c8f8716ae2bdc55880eb01120efc6678c39296b01aca6680aa9f0f04641d494b51abe090c54d808902f230e468e806d1f0e4e12a63c6e305761b043d154c3859a0654a6394c302ee1b6c57b8b5701d604640b881ed299e02045ce94c92885533e0f894cf0c2653463748cd8a99f07c40f6861300d602bca66c00d0219530e57b8b5701d60464a618af716ae100c0758207299209cc68454c9901e1f8ca0254c787523422a5ace6715c10b360ca83f5023251fc5968ad3059a2a340bc83ab1a3a333c0398f8729690b360ca8ad3165a51fc58c82cd1abe531c0bb8189168205c430681f0a98f0ffc103880b101e2034773883910860db43bb8794859b2cb458c83ff279a0fd4405880f105e3b9c46693c724be1e5410083090e9205641ec93ab059a2cec2b486d90e5d45fe835917ea8d351a413c82731a8951a661a826d18654f069e0827504e6310a9e0cd6904fe30d20cad4c5023207e40ca831107164d4c0d59385236b0fd41889461071a10e43b5879b0ffe0fbc14e82a106960d342d191b51f82416a8daca8d13062d0475f85fd0d36373e6e78dd10e4237320cad4c507ea0464a349367032a4f045ab8b9d042e3bbc36d817701ce531c6c887191b2a354415d823b2369531e38c855d0c823c2c46388c91eda224477385470f2a188c3c187770b994f069b38e6716d60ea436d87611b3242846c843398f021cba0cad4c5163251a496493c126ce2d045968b1913064b240fc83f502321d8410b8195031e515418a87190aba3bac37e91b504760ce4a6387a91bde0aec3c08ddea98f1e6c3b88de90d821e046ed5469823251a454d8b1916ae02241d394c7187151a6a6494691cce2ac404483bf1871399e1218e66a8d353141fa8439151a2cb41d593c183f20fd408c93c10e3215741f78d951dd61e6c37e8d99236a08ec19c82bb1b2e1dcc6c853c7a78e3bf4a3454cb86260fba820d09b2081532608c94c7a98e01b4055800d2775531e10990fd80d643f2a62c119060d530e0898ccaa70b0fd403693850155530613d8d44a97f3b5c101538584724e125f6cbed17915126a248b90a97b01b40da47e7824a1cbc3f388d2a9772ed411d86e2a9732f5479354b780f223a2a2ac3f507de51540b69034a96b2f5c66783ef00e63f8291bc23b246d52ce17c82f30d9652c603790889ccf0ea46af4e659cce398c3908e648437106410d5497882a525aa57c413127d52b69658f7504c601e42f64c5d98ba09c465554ab8aae0492a54c1791a354fbe100879502b24fba94bc639252d529e16883d706c54e16020834a84374e14a28821aa9471eb46c3421b84360f3c9c294510436528aa52c0891871528ea1394a18f5a366a9c2c7ad02324e12a4fc0b5189952763b687a8a79f04649e7542b8622103ca15549b8c621bea9a0c3f526820d2aa4cc71d0909525e38e871b27e552562b28baea9271b643c75491a8464cfaa47d095267d52363218ee4a91710441e1940f8622065c9a9838f0d9e503a9dbc309276d522620a871d05ea521e367939ea90b10544e6868527fe1c7417e54838aba3632a40c0cb0589510636d8d7ca873105ca064713851a1c4c16b53e78aba048a991c3e50589342608c9438980f1c3c3ad939e84370464a20831d180e1eb46c383f5060e0a441648397084a21344208edf17d61ba41e18171082a0fbc8d18309066a0c5410d93e527ce34246f08d5b1be21dcc01c868b06ca0d9c11b86b304e20194991547f963203ac569547d80d601cc0f7547b83ca085aa3cc3fd276551de2109475909a3b7c9d947318db21cc2a39c19d08fa17b2a38c853083551be313862d0a65514e0b8831328a551b61dd8424a8d7) (ReplayFast.packedGroup 6 0x23b40b08841151a0d9c9b3876116813d260ca8b231e1e547a3c9cf49058620fc37e88f30f2554be31c86330a2e16d2a96c6fd0581488e1ff9222a81317f4a04552b8e7e1d62a94c76d20f5549e779884e8e8b1d142c5831aa6fb549c9be8b7caa4f0ec41cf8b90aa4b15ec6e5523f851248faa91c3af209e48f29cdd4f7273554864e083c52a3f535c546551d807e0392a8dc317071d0ca61948200aa3354546c35075888a41d2a8bc0ed15fd4c060769300aa2b3f74a89c2eb22715276208949caa231c642a3537d874a2dd281ec40f207941d6034907523e120069be8800aa1f3d04427950d8762107aa85c5870b0a0c6aa84cfdd210e3b3c9a24f479e8e23b29e6c19516463cc44768edf2799541e35282d8aa0b0a443f282bf2a0701241eac69f047d0b66021823e85ab0b641ea82d4aa031a6c37186750eb153fe34f82c0a9fb1bf429754fb91ce18b47ed54f99e82202aa6bd4d71e6153de4178ee704020c943ca54f58fba0a3aa79c69d0b6553c636293e2a9df0c9c3ca54ed965a53ae77994e99016506a779c82f1dce3bcaa73c04102e90ca64008807107e23e41948797045e1bf415f54e5a67e538e77e92b0a6f310049bc54e18cd21d62779c2031de61e5aa6fd2cb24fe1ea2a6ec18f0635536e0289176a507062432183672506082aa6cc69b0eb10e6e1cd8b75075a2e421cdc39b07422df221bc40705fe10daa6bc8f71dae48f2a6ac00f002e02aa630cc610405534e16182bf00924642a67c4cb0bd131466288d90a99b114422585aca7271c6c9c954c985f20bd403a9038a8ff44e4209947f087553160458124a98711ac0b98f7ca97f0dfc9cf54bb8c0a12f2a54c6390a6618b42da547f85d63f729e0d46923764f02a33c48d237d519633a86e298d709d4635545582fe05e458554518cf619cc3b854498c16160c473c45d1ef9211642288e6a87b08f41a85437845608a417a542d8b06182c31c845d0b593cf6076855d1e7a506a0d3c1a70342009aa13d40d00f20bcaa0dc4012765503617c82f30d964222a02c1211b9530d631c8faa9867310c61a8271186550060058110a7bf05dca1b53bda77a02b2912c76124494f262c58632a6fb1fec0e949f793ee27ec01352b386961aa41a7438d881e0e32126c31126f9092e126824b25654c9603981aea56b19047b688910a8e188c2e652799e3a10828eec503237d14ae31c852aa3130efc0eb503d8356084a408c71910213fe618892c48f671ecc04b4fe188122452633c27b1c3d31864039188989f3184627827b18cd3d6e9e08c391abe09dc6c84f11877a252a72ec6bf2649381607781229beb3974005903c8f6f1edc702927918ed1ede3db827704fa37d2744c40123ed3506a138333166931461388d5e93bb066c95a493ba8362cd41df8ab88f730fd41988fe08f6f31441388c5e86670ea41df8ab084bf03ac12183a92879086e121943c832b065420a821b032a102c5af841715fe1044a2441ff8f721eda0cac1ff032a52e412f821b032a0ccc0ff91dd15fe3fe45c843338436097c4f081950522046449d81ff1eae0bcc4ee83331eb62e8c2bd856927922f74a4b49dd832a0a440ff82f31eae24ec10d825f13ba27841fa811903f2042c2ae94890666525ca2793a51f322e8c2bd823b0d321a8c9ff82bd007e4b5c36e8b3483ff097c0ca821b063a2cd46a08aff03fe51445c884011d124eca6a0c25f28ce065249dc25f032a086c49d9451172124ee12f821b1a822bfc59a831d080224ea744c80f0fc620da6a0cf11032a07e49ef8f27032a07e410d825f166a27841fa831d02322e44843871d292e07fc336823b0aba35041d486db190e3a2474884e301694f7e7ee8f1184be1eb249dd3b3101e1f8c0ff883781da50120ffc119011a02245d181ff1571097e9ef8f11106e065417f811928021b2c12f8fcb207224eaa00c19505fe046478883c1106e0a4484493eb00364f245ea9496a7bf065441b82ff23bb07e414894891e4e47749f180790429427e2498c94906f3c441e08837032a0bfc0ca829105e63d5c1fa81190e361c747ad801b213e4f7c11d900320660afa9efcbd527e54f26005801507ea08ec15f82bd0e16039284fcad3165a3fe620093b328ca202a7adc29107ea043c7ad903900420af411d9496906f3c440ca829105fe07e47ab9489127e4e941989033200620da788cd190329270e188838a906f0a441fa8983292e4f1c11d870b057d065610d8195106e3c447fc909f13853fe612083c707824e5c13192c700f25034a1693b9199a51fc075808914f9270e5af8b3515fe03ac1fa811927be2f54666831107860fbc55c8ff913853c460ca8f111b0d4ef603693bc9e233c443d653ad819652fa9d3c5fd0f1d462647c87989fc30a941f74f11906e065484f8fe107820f1c8c494a9274e01ac666947f01d63c4457b518980da01cc9e44fe187ea0f041e38119280246249d682bd05823f84a2a94a996ae2a6ca548ae0a8ab46d46668d51200651fa9d6c1191cba41049d6942d96322d5c54d8ae1011205e46115189878e0f04a008119047202ac8c493a7a74e2a3459694a915a5500608c906b035e02ac00e810d279346249d6d3a728fe33329d3cf1113862ac29c2c21700e63bba8dacd5d199a0b3c6c051899632270c54d509f8232427c0fc942ca13f065441b83f507d2))) (q (ReplayFast.packedGroup 6 0x508c10055a18c6a16b2acfc62d0c5216b2acec6390b59407e80f845aab3701bc133559981c20c1416055978c061942a0bc409282d56560bc84011c213bb631a86091dd9564e04784bca7230fd41f49390a9fb19247b18794a5fb22bc4178ee704061e5c06594fca1d74bf4875870ca12b080484a820aab231b6c1d4878ea4af0c441e19256ab1f104c89c8217031e4ffaac6c8cd1165562e20f8fcd0ca11e8e20a87a29133226447255898dd23702923c0fb248d561e31d85f50c99204607d8810a86f01d47e151e384ca098c33491e2a703215c212436b80ba0daa7cbd1ed1f2d0a6614c9380846b00e411a469587e61a528acc03922b147be13b91eea26b01cc89a5253a86e494a07ec05f01f90b1e03982c691af110c46b5585915e4d7291bc69b246d32b62ee8cac991b32342528ca2983308e460c504fa09e080a8c5c1672315553e075954ea6af0ff49ab4edda4be080c1f48edc8e8f0c543aa8746aac7558c50b53f781d64fda656c07b09111bee656864e85370a6c37d556daad63234ab68ca2aacf559c2da55838c5a18a42d855819f9a1092abfc509196d55f612182daaaf71864277503187e240c2abcc0c307dd44ce2c39132aaef022c0eb5575986e35f413b8d5caa9b0c54aa64e9d895a3a72126c1f9049955ce0718e1d0a5d55c60e78a86aadf497c457556baad63a8424a8eaeaadb124c64b556b894212b474a518b8b16462a4e1c19f1385557634d869f06993876028955c9c07380c70e826f18e955a60bb8e1084d71b3c822826aaacf3e941a840df81be009aab2c411071544ce1899132a3170c4c8c552d98c7e4b64104556394724de4520459b9f4a166a91cd0f924720f3aaacc3432ab155866e08dc70f023632aa6c755207531466288d488b3716bc1a485ac821b0034005810c8b1f166c2c750e3a73e105c8718216a7970fd49e553a39d4e3aec2508c9ea47310443d4514787ea48e2771d54d07760e945644c1982da014a60bcc19182e32dc08d8c3e982f047408f8c169c7701c48cc4cad9f02082a60cccd5195a048460c4e118c7e4b641054e0d87fa3b8a6fecebf0f5137ee19e93a298cb0c448a34c5983de0d0c0fa4c5395060e945424c4f98b23194629827104fa313a632cc5904fe09d46274c5398a609dc6fb4c5998b231941368279189d3196716826f190931667068dfd04e6316262bce1118ae09c413e8c6498af315c13b8dfa9c233844651826f1c75557e30185ff150d55761fa804b009e4f429eccdcd1b7e1c946e843df87d20f7c1a94c6d9af24f6461b4c5f98da386470f827f18bd31b6aae8c7704ea31b2aaec27704e63912aadc1990c2617a2aaccfa5068a16ca9fac7ff27ea0fbaaabc6df0975555658886df16b13c7678e8424a4f349e43ca55538c7e0ff4aa8c64f1f020832aa7c4032609553656583a915dd4b6e31f83fd25b555261dc83a3145554b64458650aa2f180c3c65515874a28223e3c7c7084952f61d58a509f8f00547e354558d0219dc3b854038abe1cc29aac40b26a950062019356a6ab0fcc9aa53fd80f217a29e7c82f1dce080c3cb80cb2a5949b63a8926c865b1d2419653c78336096c1c853c1877639221c1c3ef06de0bca16ec38305b932be65793fca3bb1c743b85073a2b6405429a46a98d521d62830c03120e540be9e3902f0d0937c603981b0999b4f049924cafa8aa500a168c2d11b0d2f0e6578c370236333239fc00d28010e6e0f08216821f0034005810e86e75354a5e4329808602aa168c11905a20e6c19483072a2a06541e48357082a0a44164839717d60dcc3d18df30e1e1c7417382eb0e3635c466f86bb2a2e018412c84251046214c7b388cd1786356c15482ab07de330439f811d1be21dcc3974bc384de09c46268de10e5e1cac830856923ba36b21b9c37d06e635c41f782a917850b46168829d05fe0fccaa493cf081606545f583ef0e860c6c007823f0cd6552e9a287a6aa930b4414e839b05fe0fcc2058beb07de0dcc9e7d087279d4f0600e801702191f064e687c085a30b4417f93cea17b1afc85e42d185fe0fcc205811905a10e6e194954905520a749168119060e10540ca8beb07de366c1cd87a50ed60e0c9e08d71008609d411f869f1bc1552619481192a8e0c1c6cd8d5b04f209ec1368c4d1bc235c4374909705ce138c6f38ded0e46372a990c26d1a9d40be817802102191cfe113873f23a61aa4990554787e648b2a74c74306354a0e7a094e8a4bb100494142d384860ea4169925caa8b1ba46f05543811a0a1aaa0d50b11cd54fe63a8c77093a31c2a9ed4110a6154ee27090c6865b056419655399dce4ac2194c329166a06547a18b22aa6f0ebc9f0923ca91f523c9d95535818a1e4aa77d4ef040154ce1d88424aa6313e49a247938c7214cc3c98530aa430af437786a50e19547e6bf8d810e4235f29a8c22f26a153b636c8dc0a79b036c16253c7803e006408651158e2e1b543974f49803a005c088479388ba15ea194cf4905fe0fcc1948ad329da3d240ca8b2305fe102ca9043299e920bfc148840b07e606540fc87ff1646260c1948b2d0ea20e7c9e387931a32086410b80e301b644541e64329832a2c8c20583f31e920a440fc83ef06120bfc78789c1151a0e5c0b083289e934f3458c8f49165a0ffc0ca8b23165a0c2c205821702ee1d441cf8f3124da) (q (ReplayFast.packedGroup 6 0x123c6de4677891a19dc33786e0923312b484f48ff8cde1a043ac844f0896114431c85b50a66056437e884b9dfa08021ecc223044a0f62220c4032b690746466872882fb4bf45ee8da51b9502f64af80bd0c2a27a205ec0bd12be05f430c894b29ae56840e880250036004c010884b11ee3b5c10180cb11fe27dc284844117de260a220c95f017a05f430c894b29ae568442588f71dae080c06588ff0402056430585f1089e27342c7844091ff113c22586390ade14b2425c0bd12be05f430c894b29ae5684227844b0f2e1bf4425856f0a55212e05e80250036004c01092b113ed11060e88013004a008400d80bd13ee1104427884b29c6074400980250042006c05e89f708822324427894b29ae26ec4e482030a1226844f0840b0f521c3c39486db1305212e4a5875b28aa212c4dd8751076e4afa425c31107ea26841a783c113c105f600980250042006c05e817d13ee19f433b866f0e1a1c1c4c186e30db637620bec44b08a23df45f1884a817b2724768817d017a112c457882f1dce080410187950f2e056406587492bf105f60e8817d115e11064178ee7040614243cb417d93923b4205ec9c912be25940e889c912be112c45688af11623db44178ee70ff6402c10082030f2e00ecadf89e510b6217c2f886190c161f6c4a289f50c7605f406a80b9017a25fc2a1854710920efc39085c30f1905f6100815b040623fc22080cd0f5e02140be918912fd212e31c94cc83a327242258d9f1392248c0e8895f2be627ec48c856f0f5a212c4e4895f12ca22bc45988cd2bd626544bf89ff8e323c2a4fdc9c912460744101882f115e3b4248cc9c9124607444ff80cb13f6345c48c884bab6e4ac438386211095345e227879293f703444fd49ff93921bf43cb88f711163b424fdc9c9124607444fd86391392248c0e8895f0896259445789e509c218644a2897f011230ea4b2c44d08a2194432792450c0618fc4fa89452ab625924fdc9fb02b208044178807115e23e432887950be21d24a6649fb889611444fd88f7111619442f885ae93f7112c22895fb0f29248e4ff95f30896195c5ec89cc83a327ec4e4895f089a112c4918f1109d2139c4f2808101521b4c3fc88df129607444c149238cde1a0422589232b420654798875911ee16cc76b8c6182b208024fdc9c912be19bc34089fb18c23c4449195a1032a1d443ac8619004a004c225894b02c205d468b4f11804a006c00980210ade4a4c4fb4c61939227fe2258d9e93f7112cafe8d9e9393257c63089ff0ab227242a589fa9b4b19544e649c98a024ac447b8ed70406141c33e866f08961c346d249a18c563c44ad6841f13920fec79389a0a5e30fc421d4c6192be152caff89ff0ab227ea4ffc61518c127ee4fd863925e1076631e864c83a30efcaf8815903a207640bb85fd25fe27faaf8c44d089611442d987490f121e3c3ad85fd0bce27faad0c923032a26ea9c7c5071b493186226854b0896139c4f7c6770cde1b8a4f2c82f1dce4e3a4afd5a113de257caf888af0c7a193c2a58c610a9e2792affc5050a06516a77ecefd0f2d56864af89e98896114431a89e90b5e2f8e3a48159289527a622584512b41257e2f8895f13ca27a433e866f0e1a1c1cadb8be313de273432a8de6abf71d242da49e98c8227a430495faa5fb19645f5960092bf4bf4aff864512be07e4b0095faabff4bc431b95fb8c7a27ba97ed2fd0a9657fcb0095fb13dd580632989ccabff152c31595ff13de19645f555ff8896114432694fd115e1d24417820102b216d297ec44b25e218dc4f792fd0c9957f632c95f2abf7112c32894fd115e1d244178ee70402080c3cb8159019657e637e94a8a5e3113c22592f10a5a57de37e95f58196516aaf9c44b1b593186227844b08a218e42d6852b0a5a1d2437e80cb18c157c6773882f08964e3aaf7c62d0a5543fe1ba90feabdb01bc86c55c980ae047c2598094a02b016480a512f904240148978256a02b00bc0e18279012d026e016827301364054ae448bf80b222faaf5c2ff2b6157a6350904cab7f1a3cadf55e3abc637346df84991b61579eaf38d1f0b8236eaaf3c5bf0b7a34aa940c5af250216c280dc149203557966bd8d7d0f0a35caaf1d5e31b8212746d755e3895e125c6d94e439cb209ec721512189ba4482af0c88b0c99577e36d86d9167557764578ed2abb71c5432f55d981c2050aaebc4c5219157568e090e0aba707ac0584be780da2f9aae8c2c922b5573e265813b1c75573605c80d4ab930174ae455bf806e56fa670c3570b723382ae5c05d005a57260e48096a38301348e055c7827602d204dc273013541d61109074ab8b01640e191d69fdb00c47f6509d8d1212b484e55c3a0462aac1d28ab29e733ce481641df829e077c0da55c18056048404a55bf8a12401a8ebc4ad23ad56f62ee91f8a33301bc8cc55bb8ca64742adcc6a71dd956de2b087071ef1444631c91110b693516619827d04ee3512adac56b01d65542ad9c3fd0c7e3f42aa8c63f2aa156c61f98ef29bfb10346fe55af81da156caa955ad874a108aad5c409042d43d6018868f21e9407e34b901e90db09b4436540787ea24fca0345b780da01042db5001a0020242ad4c06b01591f7e01787de912b22542e9502d8d7a40b235ac6b51175569e6a48d5f04de30e2ad2c03d046d568e910871ea847) (ReplayFast.packedGroup 6 0x23546658f0102e20d148704ccb8d56332c8538db111aa30f478c8fa50a2e32d42878daf024212c45438a0d2baa051c09f90b11ac53c660e581cf19fa47046c54ccb91aa3e9427d850f0a2e18c402894db0d56332c8e0817102d63ebc9ec8db1187a578c78c95711b154f667d2850f2092145c318917900ee3d6c09f8c17140628bc51a8601217236fa665c01311aa3e94287904909f2145c318862d00a2536c355822721c20d143aa8f010d0a332c8bc86c91eb64f64aaf8b3b0c0a2a32665cc3d2bc63c640db8a8691ab004c7d284fb0c5a536c02886ab044e1ba466580b1004e44cc8c581e123f223546c54ccbac2a01c446acdb10f0a36ca465cfa509f6143c28a862d29b6232c42e91331f5e01c46d78db50e4636dc37488d49197004c2cf8fa509f213ec28785150a2e18c431694db00a21aac11386e91e32176c8bc95bd27f644cc3428faf0d9201dc66588cb1885332e66582771bb637643918dc0999735b46b2853b19953c666d78cb5187a36cc13f812104ee12cc6bb8d8b1ac609a48d1807500f20b8c10a8cd3027e3c62aeac2411f4a13ec287862d00a2536c35596172c3257548538c3d04e6362c8e191d321c15866113961900e201ac6d78db319a63fcc29d8db6ac33004c05880272266462c8fc86e91b65585e009824109f618b411386d304ea5754b0a80b1004e44cc8c581e123f2362aaeacf5b23a65752b0ac0711b16407621f95d491ab23547d284fb0a2a145ca6d885d0b4244cc7d7805500e201ac80e96139b5e36cc3938db4a03b088428084450db6349466c8d031b8232e40a48033017204748ce48d59f4a13ec28a94db11aa21748998faf00de35946b587271ad123567d284f929b61aac46a85ab23821baa46ac013044e438421f87550d0a407436388d51ad15846098945ca22701c4889517b809a45ea877d0ef23cd583eb078c3d092230eab07c4ab093e3672b06c1430159453e8a7838f04c5582e0178059012d582690885e8ac0f412c2d7560580de436ab01c6c52961580682e8fe52b811f7e02d87deabff09c4afec02f010d57ee09a9084abe71b446564ed18ab63b42af8c5830c1216b2af5c56b1fa1574e20587a8a2ef01448c7917681bf004c06c80deab6b347461c81bd19f12a06ada8a8507622a02adac3b7077a2c6aad3c0130d4a4c72834c00f20d156862e38db0a5d7041c975557f877a5604acb556b8ad61942a71c29106020be2a66c3af083d418613c9060a8d3022409254558c06553a70cc4051c314e661e08fba91a3180c468530b880e0bfc7ab52ff9ade37ac1678cdca5fb22bcacb4e19878246da633cbc704de09f472046fb8df6356a475c8eb1c3209b463352499e6217d492452938a72336a92ec6030c9934f6617849b1a79386670c82711c89482e1e28d1893770fc44dd48d191a248f264ecc932416327265dc5050a0632ea905c493195546063d68dcaa2eb0fcc17f9232a2a7367cabf8dc2889b0bfc226509f815215d280fc3fd08413f369ab8ee126053dae0bd8d209ebb12846454ce981da33a2788c3a31a393bf695a88ad0c913a5e065936a9baf220c3244da99f9a107a6d2c6491a2f3d044574cfb84de353a4fdc6390b6927de2088217210e0dfc21e49f5878210e24f7c40b07dd27a62a884f5241527963a88d8293c34e648ba450d8aa214324e6c5791b8d272620c87ac93770f048a949a187e2248a4cac71f273d260e20b92e492ff362c61c84a11b21259624a8c4292bf0c2c1cf876124b91aee35d82589297105c9dd4945aa7222ba491c31107820d3a47fc3f911c31c1c79b438b86220f04202838a91a32224328487f8db6545a37dcc4d04de35c2340d4692b4d19f617f8f5c8cef21fc468466f8ae6139a32ac7ab0cbd1146af38d22889f0f1c818444d880e2382225c129058107a6ab5849f096a12ac74b41e389221274647417d807a407a05ec4a9193100866d08db1092a310200dc63f08021bea009c44d089602f4009801b004246045ed848f02f90086010844f08a2078c0f486550c6507a622686772bc5078e2278451004b195c3194021803611346de8945092205f46eb401b924611342258dad1b3a2f6424b8da51b41004e05e848d089a112c4af8677004236746d184a1093a30ec6d080250ca222bc7738795002607ac3c08d888027006c00980b0804b0084225844d1b3a02f44af86771b46128461d8d9f004a568409d8d74804b0084225844d1b3a02f433b8da3093a36842508c3b063a009467d816103c6252c0f58d88804b009400981e902e9078e18e866f0d02112c19287591b51008605e895f0cee123400d8965092a12442498dc11b9a310c4bf8d910042032c09b8203218e20bc4038d03115e23e43288795064a5682010c0bd12ca124c4af8677091a12446e68495188625fc6c880250036004c0108cb9006e19f44ca90c703c602b46818d25037605244c188af0ca256844fb831d11fd260ea7b8f6b1305265605e895f0cee259424984951886370409d8d7c93073b9c3ca869308b519f633e866f0a0214243868dd892ff006c00995d292cb02f433b848d089a006c0098db3095a12a461e8db112ca574c6c54965817a113433b8db3095236c4225930b089e163c05e844d0cee36cc3c08db892bf02f44f7844d0896257c6ce84991b45257e24784a51b652516226844b1b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f2a0ffc243049207fa19fc3af0c1212241d786710022008c3418955069612241d786710022008c3418955075e0cfc3ad86350b06445c8248fb31fde57c219fc489075e19c400880230d0625541d789bd07ee24d419f8be90ffd26f61cb841f1e4a213c3a4882f137a08024d5c749137924d624483af0ce200440118683126a25563ac81751dd924d61cb822d044e1db419f893512aa107c792884f0e9220bc4b8cc6106a50cfe19f83411dd912261d78489072e25c41e189ab2c421d2479249ab87ee4b944aa49718ce21a0c3ac86110c6a57c477681dd24c23ecc8244489875e122430886710d061d6433c86e30dd524961d883a51345122611483af2c8e0f6c4e192e512aa089c1a6c421069a49e21d7c3af124a19e4338822b0032089c4b88f25209e3cdc20f87490ea2032c37e8707109e2154162882f11160fd410089b32c6e056431a86172c5612244d586e10bf21b644d7c4731d5d25c649283fd12e22554212884f1dce593c3ca497187f60fe41fb86790ce21a0c11681f91e1e44e48f7877113121d64b1e939f05d6360a492c39707760ec41a58970875f0ebc49a8925135e0ec41fa892c935f24941d78935135e0fd4ab249af9e3a1e52492c3af082e24d433f86790ce200440118683077a535c1fa875902ea26cc492890b2442592cad18217130e1dc41bf87191b2924962fe863529ae539421289af10a6215443a888b2c5626ac2ae86d908e6022c25d43af804600640d8841921a224941cb8d39075d249649288f90f2a58e4ab283fd1f9a548c4d9492590ae201c9818201124a05844a950d1a7c208040ac90d10e921e5447c88572ca210929f0d3e12ca30e5c1a5c3f506954346116822721a1450e38c92c0869b1d24427914306a10d2e1168227069a2f8c1a55647845a089cb23564f8e92089c787963902e20f0c1a8564d87ea0b12b25c67f0cf248844ca56498c7e4cd2b23c17106953ca61d88f28ac8b3d8cac356438c7e3f5ab20c5fd0ec21e2a49ac1f91269409e2078229045a06ac813495587fa0fe44aa525d8c7e497293acf31136526f60ac8eec926b105c3ff4931883e49d43c643af926a268c4de83af126158fe31f93f6ac7b1d444d1563b8b1a42aab1cc75112a558de3a889ae9c4b15cc8294e0989ae13842d94c7b9c1238941378c7aac6b19e43388229044e1b8c8015633845608b4b07c3f32c4945c63a8890a871b08a400c8023045a06c41c681b48043583c0104d458cf219c411480110032089c05786e5186735146198d6904de354a191c6790ce208a41138d5b1ae209c41378de122e23132190cd5b1b360c8419154ef905e3b9ca7b94ef1a9158c6910871f1fb94f9e07693e69f6719e400c8fb286470c8ca25562f8ada196a49ad62f073a0e6449a562f925a0e8c4d3562d81de03b44a8562b88ba4bcc2d989b30c2a561c4db55658ea224b281dc11b1899383670684249a7308a4116956499f733ec6b24d0b8aa24962679c76d20763ebc2424cd39efe44e2615c6c321d9307e60f8c2b1a7207246794c1f99a6307c0e18d0a99a706fc0de8c8085f30be466982f2ac530394a0652df824a4b7c3275627832a299ab12cbd507dd32260f18c8881cb005400580e4900320041004f0d83120e7c3b084011e194cd699a820aac4718d422e8f730c2a18b42d7560b802a002cb05562182e23bb2b0fc31107860d3ab0ec0d1209d3ad62398eb4ac3736646c787791b21586632085572c2f11cc2a4561582f617dc70856138826041c1094ee19dc23f52b05d03502060852aead2df0249569e2fb864cab1f03fc00955718ed21d94342555fab564fd419d4f359e6a1082a38c29128e1525e14894e3060251c617987e52b4e0af2a35c7ab08161e928a1c1592285517e76f8fd4a48f491c7ea4eff805e09bc02d8eff04ad505e15282b707dd4ffe05380a1004d4fd605f8047002545760de960a9fcb1a5cb058fe522b94fce03b8f9aa7b31bbc3648684823f372466e811f18954f2e47688f71dbe3b5c10693938402002410153338c6e15c4330531d8d960b9c87f8264a61f31943b852f78de2030427f4ef18a2218ca009c0131de137f60098dfca53f004cac752538026505a8f7c0132795452e009946aa173004c9fa41a78026069a81ac01328bd3ebe00993929eff004c9ff4f198026525a75fc01327e536e6009914a9ac7004c75f4d1f8026494a67ec0132665334e009931c9997004c97b4cb580263dfa4a7c013253d0b1e00982c691ab004c81a468580261a12013c013004d024602c81c301211ad622286b491973e6433984fe917f00c424a88be8fa347bc3ef42cb87f620e4a3840fd9f4a13ec28785170a02536c46a85a111961f4442e91331f5e0154037807100d6358c6d78cb519fa347c10a8cd3044200cc0a480b9023a03543eb80fd0f5e0b2c408894e8fa323544658fa50a1e145437487d12c26004c2cf8fa509f213ec28785170c5a536c35582270bb656f49fd91330d0a3ebc2408077042a04fc60b8a03145e2854519817b1a42308c2598d248fa32354374859f0fa256f40f28db31b721e046c547d1a9b623542cf83f524ae183430b81bb119616847d284fb0a1e145c18e91331f5e1f4403b8215027e305c5178a15146628ac85c81891a411f466d78cb5187a33f468f802b024205240b287d1261d23563168fa529b6) (q (ReplayFast.packedGroup 6 0x361485280b719ba1a7407e8c4b21be13747f989769037337486f8dbb0d3a137440d40fd816e03f4292ccdd0d3a149426a8ff3214e25de6f5853f1b75149666e8dc90a72149207ec0b719ba03f4695807b1b76219e174869d09aa206e7f987cd8a7e37aa07ecd071baa072c05b808102ee07bc0408dd501fa35643738d6f00fe09bc36184c3150e418c2588dc88dcf3374362807d20c6141e6dd82e98a72372207ec00b0102375466e82ab197e046c07e807f0bda579c3628a1120c604fa07ec2ab055a11c436184c3234e418c07e8fbc816f341c05b800b00e601ac03b80751a56312c6dd8d6f037a00b43738d591b0a0f548528dd52796127c1748867205902de05b90a51ba902de5f4881b1ab23ea46dd91c51ade01446839343189600b40e5849f1b0a0ab415583d51bca32fc154829d05d21f3c3e687d9200a40b4af389771b92048429b85071bd6035417580b7022e084485c497789aa1ba2174c05b17d246bc0498d9902320ba240dcd07103635bc40cd0b11b0908c61188819103a1f6c3e990009037206c6dd84c323da46ac6f58dc90e4643946f2481b9b0a458c625826f00721a745f485171b9204cc8e384d5197e206c4bb849f1baa3e9c6f28233102a20848f882c90222003497c4fa789aa04cc7d3497784de016c04b80350f9a379483f800d232d206e0e587d1a35a375228bcd8522c6312c13785170936046409587df0a6e32fc3e78deb1f460bac71582331bc91b9e6c29163189609bc017807300ee34ac6dd932f1baa16842cf8d071bde06f40a4881a8a4b3ea46dd45178fa2377c28b84c31b761f446ef869d0a6e0aec6f545178fa2377c6c29163189609bc373869d17d228bc4bb8121197e012c05f852508de009c28b90b2a2d7167c68382351bdd1b9e34e849b096236ec3738dd4a2c701ac09791628fa336143e88cbf05661c9c6f247d1a2d6312c25981210fa145ae6c2806b025e1c946f582eb22d6136c6ea8d850f0a36648678df2ac0b167c3c08deeabe337248138deaab8b429c6dd55a5903a218c8f24ce18d7a01a49a7882310d2095c670902cab471c846f2558f8f0a3752ab4c7850efe36646f7843f2acb45f46ac55538f0a3662a94d60120c232fca57d3f51a0d4f2e03980772bcd40363a8900d1e614be6237851b8a36143c72f50838062420a873c4ab21cd25ce007800b036925be32c84df0c390926910840d06020924a7194b9295e25bc5638f3129ae1d441d888f311ee29bc792883f11160f4c195822f058235447698ad30c2e0c843cd961a92df103418092f905220bcc12d897d04922f541f783f329720ff4794896f12e64f2c3d68b231fb250847668ed30ab2554c590805f115e58540c1882f27254f2e322897312de0ff4a9488ed11ee23e476f8ed710ae08341058201083e03e40a481bf279554a69588797163e1bf42b882c129b614baa57c40d06024be414882f304b625f41248bd507de0fcca5c8acb16363cc447b94d711162a147698b350c2e0c04a578b310ae2050aa57c75109ea154432287071e624a44476944b08a621240ac94978afe44ea124c40d06024be414882f304b625f44a781fb07de0fcc06e80d701c2032ca5c8249290a069c10a4249a92e0ff4a2d870704922c7c59f9523151205a430b819103e1525e4f48b30a90b2b3c4f4c70713d21e5a721ce431a9d25f620683dd062e0c644a79496849350d4544897b12fa0ff431f8f292842521458f820d1d9a0e940b883f500be2ca4b0f87490f2a0924a255485a606513642a888b1da550d61fe863f0c06193470888af105e27bc0df8200a8473b9c3ca540987fe50d29f4c1f9295d4f8601d845a83c7127c0f1539984fe571248cc4a512314d4e0cf952897cf01045f352f78c12445a21bc3f3086d49d62029398a46f18d4af8522589ca58128dcc6972b49434634d904c9f2f01dc7cb45198a324bda823c7092371409e26591089fdf07e4a42424b8442092a1afc3ff06bd27469c289d0870710341c142d387fe0b4a7d9c3e327d10db61ff836c9ea30eac9124e0d87565022702c641289937b634c92369b5355c43d24d8381162ec269cc7ad1fb1318e10b958f227131862c385ae93df36a432649c3862e064482349bd845608b44f74999a79e213a4c4c2c90cfe19e438f87191bd9261e1158beb045a0fbc11383f12c66261c21683208047105420b8411131a262401195ad10aa222c90e8ed31339008e4c489510032008c0dc8999136f062469649b3988e09bc4ba49a78ae6186c32e49a38cfe19e4b18495597d61ffa4a9cf511add24d67ea8968859f2f4c5e482cf17c924b62ad8e04924b117488748fd83ca0f3a395cc6304e23262244c8cd0db61caa193d423064e49e2004c009134d0ebe2198d7086970f1cb23421d8be64d72004c33f136e106433886830eb2087449289a300120fe4ad6884f10aa508c773888b02b2561c93a83c9069624b4301863d1f9d0d2e33c81990c1a07cc2d9911324c1087619f89b7069608741d79027136617d4ac0935c875f08a41168397077a4d4cab2421d867e26dc1a5963907fa00241cb87832ad234e2004c33f136e0d2cb1c863f07fa23f410e9649209e508c82c8e0d0292180c02f8008869723f410e944b0f2a23b447b88f91dbe222c42b95872b5a26cc4d1902712a60ff431f925d041a3b3402f82498292) (ReplayFast.packedGroup 6 0x7240de8d99211634aa03ec0391b5600d4683803b17d246146ac807d197e206466e80b926563724282811d1b0a442c6f580d50fb6217c391905d21ae379203ec0391b562fa48c28d590d2e01bc7e186c5296210341ab80351a0e00fc03e90b111c60bb40948d1f22d2447c0558dbb091a13940c88dd51a56019c0c6407d99ba01bc03e90c51b750636af388d680fb361429f910b1bd500d6362822900fa16e401a8c4b244a01bca58804111b237547e1840d2bce076c5f38e87058e3bba01ac0351b9200e46d58be9010200c425382371a5601640c68d59238645ec8ea8d9900ea37bc0e1811f0d26024c3e78f67066f401c28185051bca0ae465f418d846e34ac01a8dc901021b145f483371b323614858818d04ca0dd41b78df321a6433a19bc0391b56129c0e182791fc908de03e85b90d8a01e411b8f7b1b7508de5f4807922f635648458d990d8a50bc19b80391b5600d46e484a700620204114805d2a52047c04a80fda69e1f3a01ac07d0d8a00e46d58517189600d426f84c91baa36ecaf3805d211650bc6cc833721ce3f046f740358fa2145c62580391b5601f42dc88db1b7612543628e3d1bca08a45f495e7211601e4a178d9922f603f419b81cf1ab2337401a82368a2f01f42dc922509c623646ea85b72bcd01f603e82e90a2e312c27195ec8a2f00e46d5908b1a560e3c430889d235a375425581c50c0e191c6c28df308661eb21c7c0391b5646b48488dd526d237ba174cdc905d250dc8d2838e85d337246c2818d85ce37ac391851680fb01f437440fd8a4a03f203ec18d189636645f4848d05d236ec266807d234a37548bd83371ab2206401c8dab0d2e312c0e78cdd00ae420a174c18d1896366436284710afa50dc7e1942f04ca337469592e303860ba426f81f50bda2a6407d8a7a8afb20642928cdc866f2fa413c8d591b0a01341ea82e3066e24fa292c53f1bd60b9c6c2418d845201bc0208fc3031a16dc0a78be709c6134401381011b920e3e8898dba831b01bc7e186c5296210341c7818d09c613446e48dbb0a72206466e4517a12e37920c6c041045201bc36294b1062e009c7e1911f020225f201cc18d1bbe00e46258d8522c6206a01cc039031a377c2d085171ab2470c6ea8d990b561e0c6f74517831a377cae2818d1bbe145c13785248a2f06346ef85170a4b35bc40c886719b9145e01c852517d2145c6e4853b8a1e169a28bc02f007206346ef85a10a2e3752292c02f007206346ef85a11baa1a7402791a708de36ec26a8dc90a4a35bc1378517a65e34ac29c8cdd00e6145a292c18d1bbe361485886e70a4908de9fa8cbe831b00e42d58def031a087e3bf8dd4831b168401c40b78d56470202ad5bd1a5500e60c680391b3202dcb028dde8073361405b8ddf00721ac43578dba807336145f482371ade00e46ac8051055245e41348dbb00ea0a7466e931d0f9900e60c682371ade361402a8c4b016e377c10f88e91bd600e426988268073361411b8d6f031a0154625821f11d237ac05b8ddf04fa00e465f85272b45087e05b8ddf04fa341c0c6807d00f236ec69584a122ba1f3c7d1886a80ab011426d81eb224900e601c80551bdd00e66c282371ade063405b8ddf1a0e08d440a87f1007214ec24684a11b763d9486188db216a34aa01ccd07046a20743e9821f046e35bc6c28039189645740008df31a5606ec21990f2846f088411b8d59016e377c138879f0072312c0c6857d197e1fd402d80b71bbe09c4683818d046a20743e987df2b8204646e484d3232637ca2bec221046e356405b8ddf04e21e7c01c8c4b031a361468380551bde08d440e87d30fbe04646f982b31bca1c9c6e486590af901562cf818c8073341c01c818d1b0a011426d859f221a07ac42e80b12bf625e46f78cdd1a56015465f82350172406a3cfc2371ab206346c280b71bbe1e7c29dcc4b008a14ea3cfc48d016e377c1388241031a361402d84a1096636ec6e4879f001a002c9888fa9102a208412a82c923524bfa7d4d16b031921ae11a87f58b3e37ba3cfd31b1bca02dc6ef82711a0e00e40c68be9010e2054410825505921e7c3908dea8f3f1b2438f866b25f114ee24681eb0162571c0388dc9093236ea11bcd8500a21aac5f4823f23460ab46f280b7046e377a29ac7271b9108de6f987210f3e37aa0c6c0b71bbe37543fa8d990a7602dc6ef8dd5031a312c683868b04fa08dc6b791590a6908de05b8ddf031a312c13e8d85046e36ec3fa8d991a0e37540e584b51eca01f40f788e9150e37ac25f88278e4a3722357c6b30d5e35bc6f5807d11d11fd605b958f1bbd08de6ea80b71bbe554c05b8ddf1a0e37540c68c4b046e14ee6ac805123a63ea211bc05d039612d4016868b04fa456404b418d9baa361405b8ddf1a0e40046ac868b21ca14ec6dd87851b3237cc8e2843310d221ac4378fa30fea209c0c68d2b03c243cc1e78d6f06ae09c4348418d8072019c2df818d06ae0f2418e8236a38b02dc6ef86b1008a36144518d2b230e45b426b812f232f3724889c53919b9437e7c68d6e8a77361402284c521be372403880af222604bc3648cdd0a7637aa872c0451b0a02dc6ef848d093a12bc6dd8dc921bf01c409d80aea00302dc8008ddea0ff04441089578a0033754aa9843f1f531dfc6f74fa7800a37ca4bbc4bf06a903f67c68dba816f))) (q (ReplayFast.packedGroup 6 0xd46ef86b321bd00ee01a8ddf007236ac01d8c4b007a01f67b3909c80c300d46ef80391b560ab46ac827d269500f601d8c4b006a377c5f488231b0a00f413f827704fa36646b78d591f1a36ec03e8deb00c2021e93f82a9053a43fa03ecbe90a7e14dc66e8dc905ca04cc03a90fb04d100f66c288230f9e00ec62580391b5600d46ef8689007a37541b5877f0f0a36ec6f78d991be61abc219806f23ae43bc0dd81c51a0e34ac1a38f65079635bc1ab825680df016c02c8d6f1eca34aa01ec7cf007236ac01d8c4b006237cc01e81bb012e016c02c805d1ade34acaf98dba80c300d46ef82c905ce456c6b7403d8f9e00e46d5803b189600c401a8ddf0daa00f46dd80611bd61c946e486590c3a1774695805900fa0252030c0391b5600ec6258031006a377c8f68cdd00ae572404a80931b9100f643487cf007236ac01d8c4b0062017498f80950b72157430e86591b9100ee6c280351bbe00ec6b7910b007a37543c28d990f5212141ba9396807b00ec6b780611ab201bc86d8d07007a02446cc403d807a021c6dd4061a33200d46ef910b0276209c6f5403da1be00ee01a8ddf00763564021803d04ea366421f8def00c236ec03880b103d6087a030c0391b5600ec6ac80351bbe00f46c282ad1bca018465f95bf10b6401402182751b32461c69586b311463754043d085221a04ec8cb40618076356401a8ddf007a09d46cc843f1bde3614afd821e807b00ec6ac83370076356402180351bbe00e46d587271b0a3724ae7813b2c2236ec5178cdd007a3d9cadf82ab197d00f641180ef23e100ee01a8ddf007636ec01e8de50e4e1c84af8403d806a377c1388d85007636ec03880870dfa00f46ea87851b3237cc2198b2f1e3e109201ec0351bbe09c46c2803b1b7601c401e80871bde208c12090db1a0e02446cc81eb221a571c66e80611f4e0b1a048c0351bbe00e46d595a51fc5021e01c8dab006a377c3bf8c031baa436c683403d80724d3c6d5403b9b0a00e46d5803d006a377c138803b1b9204ec08e80868077361401a8ddf04e21574517812f222500d601d8c4b1b0a03f46838041006a079c4618cdd01224364ae380710a0d02466c2803b189603f46838041006a079c4618cdd09c61344283403581fa341c0488d5921aa00ec62580351ade00e46d58d9904da06c46ea811509a236ec4368ce11a5504560488d59006a35bc6cc826d01fa341c86a803b189616dc08a41b18122356401a8d6f1b3209b401d8c4b01fa341c02090d509ca41c408ad1b11a5503f601a8d6f0122356486a80391b5603f46cc826d230503f601a8d6f012235646c290d50076312c01c8dab01fa37548f2885b200a1ba427184d11b9236ec29c902d19ba16e4af3853700d604bc0f08deb22da53541b981b105d600341bb93ba81fb00ec8668c4a812300ec625809126563722048d1bb0d7e37ac01d8c4b22ce14dc6dd403b807236ac01d84ab094e02446ea403b806a35bc01c8dab022a03f401d8d07046e477c6ac423780b61a5c13790ee807700ec6cc80351ade470c6ac826f007245f46d540fd807236ac01a8d6f0076366407e91c31ab209bc8be40fd807636646f580fd1bca1bb401c8dab0d1e00d46b786b7022a016c11084431a0e43bc8f3826f10b6356445d8733046e37bc1a294d8846f045401c85f1271903f601a8d6f046e09bc07e4237846e03f607e8d58846f00d46b78deb022a00ec6cc805b007236ac01886971b0a43bc68382ed1b920acc65f8c0119ba46ac0998dbb265e34ac0ee8fff102a401411b42ed806a35bc02d80391b563614b008251856632fa08acdd51b0a00ec6cc86e91be610cc8104091a35a372201dc0351ade016c01c8dab006209cc048803b104620947b387d3235e025c6ea81c9071d02460488d59007236ac24684951b761b0c08a403b806a35bc139805b007236ac018803b10b6219480287d5235e025c04a8dd50376070c08c82ed1a5641b46dd8237a05a16e489a403b8122356401c8dab006200ec6dd82371a5601ec7cf8dc904a21a3c19bc0fd1bc9094601c83371b5508de0488d59006a35bc139805b007236ac1ac919504a21adc1648deb1c563794adf8cbf0556361201dc0351ade09cc01c8dab006208dc43787d5235e00ec6ea838f9a0e168c8498dee85db02446ac80351ade09cc02d8081023e0b1c26f91ea85d301cc83f8ccc846f00d46b782730d220d5c8f882c9116e34ac81685b9046e379471592ff273e437211bc03921ea36aa07ec2ad1b09024601c8dab012203f411b42c79ade37ac97f91b2846f00d46b7805b007236ac04890611a0e09cc1cb8031010246bc80a8097012a375469581bb023241b46dd82371b92047ca94838d269e16e4434902c846f00e46d584df023a46f40c6c5a31bdd047640e886322ca46fa048c0351ade09cc01c8dab0062123424a84ab094e36ec6ea8dc90d8641b46958f051bde46f440e87d31be60244049c65900fb04642bd403b892a572a01ac0391b5600d4683807d189600ec6ac8d852162337402b80931b324354830409385d200ec6ac811d00fa312c01a8d0721160e3c8488d2b10c237bc0a487ed23c100ee6c2803b00fa312c85882ab19ba046c65f403b85d2047403e8c4b007236ac01a8d07007636148588cdd00ae024c3e78f67071d024e86a8092823b01f462580351a0e) (q (ReplayFast.packedGroup 6 0x12fc84646798cf2190c2248445088e20c444985cb02ee111c2248625100e1a0a342c3fd0f2a1ddc20f46838c2a110c2228db11b420804262815903dd19fe2b690488cf3190c2248447106623dc9589065128519c6224844502f6172a2dbc3f12055168e30a865e8afb0a8c6fd453784a2084a29ace91195609cc72045258a4a3a9424a8eb88a4b12b42508e9a8a4322d4540451781da08247c092448a0f111c2248830898f18e4a25879502b223dc9d6911888630e941d5839f153d04766c48d910926362a049c093023910b60d38216875b589c5c1438f84421a4c83e885b0e221ad21c6c04d07a90bf614882fc870b0f8c4024381882a0c047ab41d183a223d21bac1e506fe0f32023c6a10de2009a004c009008d0dce0048da886d70024631435980124fd21a5c0092c150d1e0048cf2867f00249ff433780124f62193c0092ae10c8e004955e8643002466940df8012037a009c00900250bb60048dfc85cb002494f42c78012494a134c0090f81069e00481a684af002481a425380123eba128c0091efd08de0048d62846700247f7422d80124c9a115c009199508a60048cb4844f00244a7421f80122302013c0090d09008e013800980460024b1a41b18bfe18f42a98da4824f15bc0a3407d8ec200c2011c00900fa25d40118d8680fb0024115822700fa0fccafb82be823f1bf4a2d407d801208ac11390c0803304bc89c400980120c1400c401f9dc23f4a00cc07d001219fc33c8229044e00644ad9139244204bc38f898d0e32355c4d98d6c8033047c102807d0cfe19e400c801f0e3e263408b8efa823f0c04004407d867e047c19f800900fa25a41fe8421109a3b7c49a8301133901f603e8126831b1564ad9407d80120c0403e4127a89a108208fc0090f5a268a08eccbb1965024e8a98cbb271d02466f082711ae101f61fd83fd12a101be6338bc71bfe09dc70b406187ea3192008c7fb10a21092004c00900de018433c86710452004400c822700fa25d4a728d4513aa12343d686e30e2a18dc619865d0c3602aa03ec00900de008e19f87ac801301bc0308009067e15746e5832312e90026168856b1b960c8c4ba8dcb0646089c6ad8beb045235c433c86710d0608b44c480230ffe0abc8f782b1198200246f3823306420c9c40a839707f22084212825310a61acc35b926480df0fcc4de86830ce219fc17f867903f240bc03e806100de10ccb168bca80df07e44a686790ce208a434182271fce01bc37196390eb2377203ec2ff0816018403e86830ce219fc1028679205e03ac5e489bc80fb08a41158227130e10cc03e899d0ad618fc32788af11663b9c3f1896d0d02020409380cb24ce0b1203ec7ab130d0186030807d121e109c216843312a901f6030839700fa0fe41fd83fd121a242448191391fbe0bac1bf848480fb107442a888b067e3b4c48f4061920e0184487822700fa0fd448583ad29de507203ec061060e01f433c86710d0608b420a8db880fb08a41138bd117a609b45eb40618cf219c41148683044e0184218807d120e26f4371875922e23f9c609407d8862241c037c2290022006411389bd069602ac5d9406180c20fc49164061920e242c33c86710dc61b6c1da8e9080bb160c30485ea80b3337c81d8cc080ab01342d94047996a3e1201ed27f25961e8201dc6dd011a12f201cc239229500d61c2838107dd00c601c8dab006a377c018848d092612942568dbb1b92312c01d8d851f1a573c4a9403b806a377c01c8dab006212b462584a51b92124c6dd803b1ab2573c6c2403b80763664018848d007236ac01a8ddf094a37242498dbb007a12b46258071095237546c28f8d027635bc8638d071fc62054410919500a900ee01a8ddf007236ac01884ad189612946e484a91baa12340f595c71b0900c601c8dab006a377c0498c4b1b0a011c6e480310f9e3d9c7f688fb04a23792018c0350072024c01d804709e213ac6e48dab189600c40488ddf2b92337403b805d00b635bc368805880bb00d401d80390126011c27584f1189601746cc8dab1bbe4e6469585dd006202446e495c919ba025cae081bb039232fc1c694ae80bb024c6258035007600e402384eb1b0a01bc6e48ddf0e4a1c9c6f58de500ba1f3c7d1806080bb00d401d80390126011c2758dc91b0a36ac625803101220254ae0811f197e01dc8af40479b0a00e46d58093189600c40488be9008e36ec02e811d012e02540dd81191be6063403e8d98831b024c62580471b76024401c811d006a377c01d84ed2b961e040c68d0680fb10cc1e89145060d011e01c8dab0126312c01a8ddf008e01f441140478076131c6ea80351bbe02440498c4b0efe37bc6c2804719ba04cc03b811d036232fc00081bb039e07140e58d991a56341c1a38f651ade456c1648111001a41520d8cd850126312c01a8ddf239a428cae88d6e823b00e46d58093189600d408e8dde808f00ec2638dd5006a377c01c8dab0126312c84e80931896024401a8ddf007236ac02b90f71a0e1dfc6f788650faa1efc87891d7197e073c0e280471b3234ac8e98f651ab257fc6b7411d80fa1f3a08ac0cb0279016602c8f7b0bba34aa049c0931b0903f638685211de1024e01a8ddf01fa379429a8091007600d46ef8039012636aa07ec091007236ac156956481271384ab48dd4812300d436d8dde807b) (ReplayFast.packedGroup 6 0x21da141c443103a1d243a889b9100608040ac89a1138e0eac10180cb032a24843cb86fd0c4a20b495889f92b3219f4a16822f133e26044f695df011e090c1414625888e1124312888d0f2e1bf42058443088a19144b59385244244e47ef899f01ce03fc0d192b10e32151401189f90a9655ca401c443103a1d24401880710ea23e43cb870713f250b44f68605111d2076a1d8443088a111c91e89b9032a24843ca88ed1eda207443bc96b244244e44cf80e70e3215142a585550aa227b44fc860b098d20763ca88ed088e112440e48718f5a0b42437c56f29f50dce19383730f4210546024111842a498403b80c504a204421b5c41706d50e661cc8f4490d71d244d0486188860e5c1d283b1077a271c4dc8ff9129120862c1841704564e7c10990790bde182c8f6481b9e6254b447b4805842a1fc608180ff004519e612b8fde8ce3040c97145c9ac8a3cc226cc4d9098213142618ca289b3172464b84d91931172626d84dd1d5d155e0bb8fde8a17090c1b444438fe2172422189d90cf2273c2248445088e190428589110aaa155c49b85fb0ce225747ef913902ee039c97445578b921fc430b90490ae220144eb450b8fe2172433c89cf0aae206c285895c90371fc433c85c9139e155c22189d90c82112422284471fbe44e40bb80e70a86221c00385f90b9519c622187f10b9227643218679139e17ec33888b7112d172631a8449088a111c7d887ab0e1e198432f854b0be217243228541106222122e4cfb10e1e110c33c85c913ce259c19d80e710e117262a5946b0eb63ec43878449088a111c320854125ce1722357c449088a208234bc3051db5110e30484428d2318dc95d450b88921114223869088871fc434b850b08862572285c7f10cf21a5c40d44438d2e1fc433c89cf0886112422386af0c6e275c2af87070a1621e440ec64510911abe34b87f10cf2273c32e854b0db22074302893726a626fc200880513ae15c43578910906713e4013481d8886111440e481b939e1b6420b88d71306236c30289368fa3112422287d08fe3206c40c87f1203e56b42128963138a0ef478789428fe3206c40c87f1122e22d42b486d908861114427885310ea12dc2fc889313e51fc640d88b510321fc44b191392442039c4c98445088e1b642aa87191d9619dc2a2481b916a18dc43b85f10bf219742a58571103620cc48e89830fe22412419c63710ee17c432e8571106622d42fc886f0a96206c9a9889310d6213cad64833916a1b6433c8443088a105c46b8d9d1b6611a446c481b916a18142f886791066240443088931036213c97795ad126521be4b3886f123921de46087f110ed230645a86d90cf2105c46b88c091b7110c2228eaf1d2a1a7446cce5d0dc121c622284470aaa223c2a28f6d10e1235e89c91ed21c5230e2b8908c9183110c2228db11b3a36cc72e845690ef22d446088770c12259c2248447111e1904424887090ef22d431b86790cba15c443b881b920a206c49348c1916a1b6431b84450c2e19746d88fc51b9922de43a888e80230044abb48b58cf220644f1889d116a213c33c861726b624f245ac6791032278c44e860913ce190428348a38c2e227631b95db0cb9224e773882f040226ac3ca488f8886111436c8555096d21de1fe8443088a1b642aa84b726fe21da440c229004611ac2d747b58c8606249bc87b50b9521be2ab886090db47b42f6486b90c2255a40dc1bb1035219e2418f9b0cd2002c237481b8c0a206a430c3fd0d5d20ce2fc8605128d209e2f486cd06a9206e08c8443088a022c6208da1103636c2357c0ed0d5d208628391da903b36846e690a71b61206e0228071015920662a888058886111c34747f58e1e4a8a3f8c3fd0892111c322883310aa10823e9c5510dd919e671286788ddb1c647e44679a0a615b42a58443088e1f4c376867903f2414c2b687f51e8626c44028fd32b5a1fc2402c449088e21344278849105e3b9c32082010f2a26ac4f94679a0a615b433c89050fea258a3ffc1ab0eda41e23fac443088e159434747f1938a3c9c4c947ed8db6022411782868fbf0c441e192c4898f1174263874926e6567c37e95f51fb51bb63768e250886111c829854b0ada1f4e34789168fa3141c44985ca8ddb414c2b6854b0fa23ec438787ab0ada152c33c8445088e1bb44b1833b01ce151444285070c8248744f946ed8a96110c22386ec8fa3110c22389d70ddb1c1c2858881100e4cfa357c445088e19147ca820c8cf319e42b9856d0a961bb448b864501da3b9435746ed8cf2152c32286ec8cf319e430a86628f9b112422386251026082a3cfc3bd26051b9e22484470c8617f441888930ce119e632286790f3e414c22484470ada15cc37389168f3f1eac30a867f20a6152c3cf80ed0eed1f063838f348f3f1bb44eb477787fa083476f83bd206d1cce37e867c8e2318dcb1746798cf2185433f8e250c8a1c442a8855d122d1c4637686af8d5e275a376c4430892111c4248879251519e632286d50cf11b9e38392988dab11242238849109a23b498186b78f061e5235ac76d0bd91a0e05481f28cf319e4341864520a615b42248447106623dc3ca8f310e924ac44f9962113611abe2248447111e1f142228447257a150234bc7ab24391a4632280ed23f6223a347c70725211a0e33c89470c2a110c2228db11b42)))) (q (q (ReplayFast.packedGroup 6 0x3682482c56d0a61206640c890490ef0fe45aa481990ee20640fc828f127a2adc20b8fdf270a242c54c8943154a3b4445788b929ee4e0249ec877051e20640fc84171fbe44e49c280e7127a25242b58ed1115e22cc45c882f0fc6215c0928425039208024a4ced1115e20bc91e8b7b1287513c79381b4927b21dc40c89431279251e11b939e928744e47ef841703f20a3c9dd80c31f8e018476888af117220bc42b923d1fa62d2a49ed1391fbe105c0fc828f2776030c7e38ed1115e20bc91e806116f5246e6328fc690ef0a3c43b828f127a246a49fc28f127b0fcc17f8ef3115e3b4249bc45d0c39246e48d8a99051e539455f856b0c7a3b4c07787191ef222b445786fd1eda20bc2a3820309e6243a48dc91b051e18f42ad8ed1115a22bc7b6882f1dce48f4101933f0f2e1f7438c80cb170a1bf407789358f2624ce279854692370a3c76888af105e3b9c1018201267e1e543cb80cb02b21d2437e89a1123624845b3491b851e3b444578ee70f2a1e5c346882f0402056c10180cf019a1c64141828f01de3b4445988cd115a3db42ad863d0a8e13dc3a58f0b1236092c5954927840608043ca8797019605643a486fd124352a43c9891f88ba1874ac147918f0e1c843c8491da7aa4c3a48dced101de22b441a82d4921f032c3c9490da9ae2e1240cc28f103224345618ba9161606545c483fd28ea5332486c819051e243c31f890d07fa57aa48bc3a3278924361478819121a243c31f8ab70ad6193c45688af1dbe20bc7eb8b8f1ef21bf43838ba5247a080c5bd80cb1e4e18c43c9490f95fa243c53d491187f22bd2487c56b2afd2436486828f2b5e241a486c28f15fa2b7c485cfd310aa24264458ed0920f11045ae481990322416147887795860654a6b8b8890330a3c40c88770c7e0fcc17f856b120721ac3274877851e206453d856b07e60bfc77992fc90d73bcc4574819851e21dc40c863f088215ac32788ad115e3b7c4178ee71fae080491e879516aa05644358b4a90ef2b7c2b58a7b07e62b44044887715ea0e9c12195970db622cc415828490ef535cacb887715d52406188925e916f3cc4590481988822a623eecf3116951f367168e5d0dc61a6434d869d0d3e38bc7188e291bee1c1c3a8817c8dcf4b1c131807922450c86322871901f63f547c98d0a851f1b9c51187dd14be1f341908a11082e07e414747dd90321f363e6863d14d91f363e68a6d0dce288c0fc88b714be105c1908a11051f240452083bd29ae2934793893f14ae0c24ad683f9109a213c79b904f108e20bc38386ff01760a3c10087dd00660352480c3fb1fa63cd442788530e0e20bc4668a690402080c0ac80cb2c4628cc53288db8aaa1b7476548c1909e3f4a45bc7cd103229b245ac3d10721225e1de89ee912b0fec7e847cd8dce288c0fc888f1da6156452688af116622e47bc882f119a215c37e8203019628cc44a8a5f1fa64d643e68a40912b19f44ff8a40911f345c769487987e221de18883c12add1b9e32286e714da206452f83fd28420ff448d820d041603cc07c87d1109e407a40cc7ab1032498c52048198f560fcc40c46e792361b9c52f83fd28423b34106805f1da603cc430c7d1115d1b9e4108a4107e60bfc77988af2b6e193c32686e714d120b602f80f10fa320bc77387d09043100c2ac881d81f6554240cc40b0f4a28cc164843921f235c41218a57078a0f0450894d714991ade42688ad11da107c35b864c9007044c66f46e78a96159c37347d18506080410192b1029200cc8ce47cd9e4e295a373c5f1098e2992342c6d90aaa3b2a190cf0f14ae44e41908fde8a9b13d42a6868e86430fe41d2818f042207e434286e714820c84ad6884f1dce413c06583a51e8a1e5c79887490dfa2934a239391127d1b9e34283a502ee039cad6884d14661abe420883507f21f32342c073031e1fc407f8177020e1abc34295ad109e20bc1d2884d108208040ac83f9106a039c7a287490dce2dac5a087cd8486529a373c6350c2e16cc4d3865d254e3e9409993ce8dab1b6476546af874a5602342c63d0c9a4d9432785f10bfe152c05182290d0a2eac23292ec8d0b18e406f846b2231112636684488d070c9c410462584764c1a283c63d2b6d0a0e141863d0a0e57722abc6190d0511267bd848b088f01dc10a44458312190c99a444388221d9c3d442838886111414189df088e07e420b844913fa2184972894929ae26e42ab88410f5a1e943d38fd90eb61da44e3940707f23d141848819209e3cdc3a4836713f2032c37e8177285a4e4410a91ed1d01155e42684248893155c223c44312d619142238449109223b442684430506277c36a93030d0a218435789fc8507110c14189fd0f9a2524373896b0aaf19042ab86248f9b110c14189fd0fa21f344e347d188860a0c4fe8f0f12d6111c22486431062202c1e284430fa22484a218d19133d1f461e284430892111c42488ed0c4a05dc3e8875b0d5e17c42fc81f5015227b23e8c4431c323cc44dc4625888e112442488ed0c4a1f443ba87948f9b1d843e6896b0c86062431247cd9fbe05dc32086258892111422388948507110c141894926a6271c9b3896b0802183422484470c8a21243e687fd11da05dc1008f3102b226e41e381f08507110c2248447103a1d444dc819512420a0c4768f6d1092110c22284470c8a) (q (ReplayFast.packedGroup 6 0x241e798890911ed1f2614883f5082607e49ea8fdd210e31948ee471b8c7e3de225dc4bb051d148630c84c6843720bc76e401b8a42004438d87c9051e006c10d82d0888320247ea421b851e06545c4875116162dac07584031e62512c47688f311ee056476f883f20163b5c103820302ee032c10d83c503e22d042f8835f8db60ed43c7421b87e62dac5ce835f06160e7c144832b045e0af4219821b1681006e0dd828f07e6006c147856b114e25240658adf0c7a3b4438c9025115a1bf47b689348037006c1e2856b0c7e110432788af1dce24043ee48b78f2a3cc43a4925715d5006e2b5863f0882193c4cb8b55115e100400d882f1dce55440c281811e622532453c0ed01de2b7a44fc27f18d51f261478409113e2dac89c93bb2862157438c80c50f923baa44fc40922724eeca1880c5113d1b3e34086cf1eb5227e147856b0c7a3de43e4c6fd0f251c6e290828f17522d74483856b15fa1eb48438fdd0e1e3bac37e934501de1bd448789488c4b0a7415483ee8a7f18fc3e4963e8a430a3c25d85210a7e53945d745218812004414785211e1e50e42bc8d791b9635942198d8d0c4a09b413a8d4f1b821b3e34f8cc68c4b539459e45658cea19ec4ca453f92a611044a845218ad6525225dd4e5174910de0758802846702d462740118022206421b828f046612ec77b8a7a897707e425d83f9155e3c9c7a18aa48977539455f829103f2108479a884f10a61bf4417882b0406032ca878aa507ea018483282c5155e2a2c55d822f074a4fc2119c28f153203bc7e98853119a1f8c42688350e32157416a872f024a09dc54541ff87fa1f02008c819086e00440ff828f046612ec148853f0a420ff44b4855d00c241945ee8bd51606571c6c145218e360a441478421109e3b9c3ca87490d9e0184290862f046e4fec129453f8522411c176852107fa2b444b486db00c241943748be08a431c2c14784190842213c41782030d9e032c1fa862489770d941de841f10a623340d9841505221064290870f09764e1c37e853f1ae62f549d283ca8a7f0b9c1e78d5f1b3634743cd8361006114860d98419079e12143ad8365077a107c428900b1a3a12ec0bc906512d908ce147823307f212ec14881f900c2140420c8521084a213c4298ee7105621d4a9b88b720ca157404486db050e2e040be94ba89770ef4212855d10a61f8c43a88cd20ca2e5404586d90c0a258c25d853f0e5d08ce0fc8291051e08cc2b280610d9f10844298875109e20bc79a92790dfa1d24a91820304021574065815920ca52a45c0845301161b64a5d4565877a108442784191de60fd47834233851e07e4148841904660184290842110a623344278ee7116e548c2ae889f180e3c2a119c419079e544c119434d8aba3c2a119cf350dfa0a641de81f9082a18dc148939f0eb64f4ca918565113e0fd475f93d5289e0d3436782390465227e36d9065126218145c045658842213c417820102b2080c065939f0eb649e43a48f350dfa3b9c4268841082a22dc59593e9289e0d34a548fb300a209420ffc43703fe15923f3c8a7113d1596147828307fa15945834283884221344278edf1dce4ac4141436587fa2442141d3b3160d07fe0088437051e07e4148953703fe0fe41de8425109e20bc99f8b8500c22e620ffd53703f20a4421094911e6a0a0c426884f13e22e1437f8841105e01849f48f19077a080c1008b9906124e7c06680cf02b6211c3ad8b3d03fe0d922b2d2b1077a3c72141c42129223cd44278b850dfa20bc1fa823b2902080a008c565086e2064147801105063bdc56f4283851e0044832801f0e321f9a008c28f050600448328b628023157404583bd0c0a1f1c9ef8010850741947e9884f105e080c06583fb1e6a1bf420b86372a7a0a3c7e9884f105e080c06588530fc60fec79a86fd0832152c14183f5060e0b0c4a7c29312950a0e1fd9523170203bca6241ff850607fa4a6c28327251ece14187b284970a0c12547bd85061ef23d7c2830f5d228614188a0917b0a0c45e46678506199a44fc283113d22ee14188ba8f770a0c3dd47ed88ca16ca2b2c565086d1d0e1fe83fb15bd1596147841912a653947e9953707f6214c5c28f35077a20ac1fa86fd209e032c59e87ed260d10de40c8743156e10dc3a1828f10322adc54c8565129e29ec7d8870f129a419455d494d8ad21b64397945f118d15961478abf257a15923a1c94d103210dc4ad46918ada1a4221bc7ab1f6251ac38e840707e610dc17f82910e862f541bc47438ee21d0cb12496d960618144b5c6d90f1925a6a6b8aea92cf1b64aa2495d880e0fcc14890ad1a31256e4ad881912ba3ec4a3586c7268a426c37a89670ada4ed24b3cfb10e1e1eac14787e701da200a3f3cadf160603bc3f34963811652aa4aec63703f2102419d95ab28624eec0628fc70f56197c31b8fb128d61dac31985910b1e426c2c694a88127024c8a9495b90321eac4ad85770b4718d42d1495b8f56255e31a866092ab53945cc4953a9ca2d9a4a8d4e5160d1f9e2b487e6929f0cecad58073081218dc7d887ab28d64aec1f9903f087245841bf8fc68acb15947e4494d90320a3ca728ba520ca2e8404585690c0a253c4a6949e929f02d461f494d8cb202d462047e781161b643f349499daa080a4a1c4e70d9a443a46cc69911b124f66d6890b8cb2) (ReplayFast.packedGroup 6 0x28022a7d44d2a190e664688583120e209c76988ad115e22e47b6882f10ae48f4ad691391412039caad8471073218f427a854f0a850e663058a690ea20e643ff8a5491a3209c3058907175e286476988ad115e22e476f882f10ae3b34100930302ee05641cb83bd11a12ebe48388270c7a182c5348a4b26ca22e442b95ad0ffe2912592cf631da5241e4838b25104e156c31e864f115e20bc534933f16f12c964138b252b5e2ebc76888af117220bc42b933f040248f4ad68159289229e49a98af2975f56bc76888af105e4cfc1008ae902b25122592ced11172215c457882f267e209c1008159289254ccad692ef16e129a6a168be32891209e3238b03104e296c52385530c7a193c457882f247a282c3068a691649209e2ac882693db154c52448279606209c31f83fd0c9e22e442b950d0c7e0ff452485ff13de0eec51448d183e2281a413cb03175e209c31e8a1f0c9e0ec446885ff117227bc500885707f24d4c517482793da160c41349ed8c8e15ec4f64a09a5de28225d7cb03149228642ff86511172215cad692ef14892eae2498dbc973b40e45c7c0e3132d2d562f585e7033a441a413c60d104e44e2595c46b01c614ba592c57b1b7d209e0cc882720cd27b697789ec960715ac3238a9d8af64602536c3d11b3529a62ff8a5a94cb11942764a5f808a23c252bc193033a25d446a93cc949b29344b2ca570926259252bcdb3095a30f2526cd9d1b46128461d4a4183f64f22519c045009e07ba4cbc99701b6008a04cc291013128be5288a451436288e1fe950c94230e947a249fdaa2a282a4fcc3bd297927ce31e8d0a93e319a4336866b06363fa24f6c431079636324f3c6f513bf031427f443193ce10c44ef49e78862279a4ecc6470ad627624f3c3bd07622a724f1c8e31389277e55483b716d927663d693be93af0eac59249d5874228224e7c6270bd5271e1f49312938b0c441ca47098e161c240134997932e008a4dfc3d5137b536c276489f913e14d222fc70b08be51ba4dcc23906a5246696b89191eba3a4a4d9c8d5019114de20985369363536c8c885ac9357232c31949a39cfe321c24a8e808a4b149464e499fa5f6411a4cec4692b39265e46a9076932b3e348f68f56932700742c5920c92eb06744ba498d833a17a403881ee93130f949c288d4930f104c7778217034609424c0c61328e525f693f92cb2ba525e631e87190c92563478549758326008a4b4c61312d125b646a83ee92d3008c19f92d292b711f42f44955857a0b0434c920292a74984908907892a3094ca64493f837a345249ac56d08ba18542744905810a1eca45bc7191a15229e31b8632906f01b40dc474385fe0a441f9867d057a1a948e094db0b65039607290388e631bf4a3740c3a3fe534a00dc61b0cfd004600d801101860a0e3d5921e8187006c008828301850d9630b846b0b650a0e14787310e860a0c1488f43106e0ff41b28aeb07860c441fa925f109e51b456848379e8649e479a84210e921bf4426884f10a63b7c4178ee71056080c06593b315d64fb41fa8b03116e0b147718ad10db208bcaa1428392a20ff414147438e622bf4a728ba50aba03b44a480cb114e2dec798875111ea512c3f181592c461d0c41b48a7a9ca2e944538401171e03b42ae8949019618dc14883f500c20f0c188863124be1f844648b33106e49ac04686fd120a2e82453c0ed0aba2524065864529ca2e949d991f7101620bc10081592c461d0e599808d17411cc678782e52272039c3a1873107f215747a1894916e6032c14883f504720b1437e879725862caa398cf0f05ca1cc489c80e70842214c3f18617113a52ac040889d0cfe235c23580208e6325541fc949124f23cd430b816f0e621d2437e8e1d0b651f763978c070f111d0e172800f001a08642ae861729ca2e9431b889d0db211ac0b788810b6618b43a492690dfa038c29943258c2e4122061c01b00220c9414780c30226229c77c40c3851e1d0c31b8f0f082e44e443b80e708423cd442788530dfa3b9c3f188cd28624eec06280c30a62152c2b6812511ae24d478b87dc926b185c765889d094212d46d84911874a403a3a1c7431e1e3f7c89c887712aa05dc073895329ca108442683a50d5e2cf23a1c1bb0e8610843e0884d109e2d9c4f88731160e3b7c4178ee71e860fd40758207040608043ca8149019a033c3a4816524ae1fa44aa81850f5d1b567988ee90e5d0c9600d801116ba0a3ca728ba5064a2dec79888f50c2e4124466889d0a961b52192c28f16ba24441928afc92230a3ca728ba50036004420b91390c2e0fd400d863716ba19742a5943127761c640618f151dd50c967ea87190aba203c4668f0b1665006e192841900350c96192801b051e06547a18b88864b24d400d828f002215ac48895b306ca3b4445788b9105e3b9c42b82010f2a10940ac8749064a2bac1fa961e926b504c3d6951892230a3c2b5863d1fa1243e230852e90ef0fec43b47319e862e1225dc5650635006e00d84bb00220a3c49f819517121d4420383f305220bfc77994e51e62512c4648baf11ee056476b8203019619f415e8bd50dfa1c2ca0b952b27562eb42b48730889f0bfc22747c98f76228225dc01b00221eb425d8ba9051e15ac3e48afd0c7e193c4578ee71e622dec3ca81710e922ccc9d589098db655123e4c7c916f6))) (q (ReplayFast.packedGroup 6 0x5f404d92630bde0abc0898059171e179404d85b9091a140444f8cdf0996135c9958dbd1b5a378403186890d6211e44348f6708a90abe02c817d26ce43f419d4059971e12340be809b0bca0fcc15793670c26044c174805903ea0aac15980e314ad0ba628083c5113e0164a5682ab0a3e2eca157cb8f02fa026c2f282e90226551c2138beb00b2038c15788ab28910ba65c7848d02fa026c2f2850107e6191c204833b0ad6372c1748438927f24fc69d42e9881207e41f99431042e4bbc96382e9079a4e448d18fad17671bec9d74b8f8ad6191c2bd809b1b95276667d8c3e930f18f492c496991aa0af24adc6a106a5254670d82711cb123a614a9414903710147df474587e6300415f45ef813640fc0be45e58136191c2bc889e8a7f4d143d2427b85221e6c18d859d0c5e0fba04dc17d013614fc13d831926ce0bfc14883f30bca4c2c03a9039175e1ffcae945e5813605f429f827b06320bc42279367080e0bfc14883f30f36043c5f180db12ea16743178745078a0e422cec5ef0bd6184c4ca4319889a3f2c20382ff07e616741e2825b258a0c6418b8b8f28e1167617f84071f96113436582910bca1c242c4940d218606742ce45e585fe3f2c226844f080e0a441f9867d057e038c06d8975281a430c11f80170b3a18bc4f8459d8f3617ba29fc17d01360bfc5ea817d01360bfc29f827b293a1c7476d840707e60a447df81a50e12534ca16453f84f605f404d82ff17aa0fcc17f84071a3210ac14884e1274a37ec9ea870b12a20af2270c3cd1a3110ae14881f9130e038c9eb83cc84f705f404d856b0c8e15e413d435b880e1e6c3b493ea84f70bfc6bc41a59a320bfc14883f306f225741c190ff25ea47b4985409b82fa06949b3811301360d6c1f98647081615e413d843506df184c2c1944902de05a40ee895b132d09ee21981ada89205bc0b48969002a265a0d2c17d07e610ac0d281131e921cfc0fc8409286217644c493d708690696215817d07e6167420284351db60cec1ad86470af2152c04d949d0eda47a413d81a5234a0dbc1bd86cb0bde14fc38f41a589c227640d681a501c62f0c2718329200509ee631881b04f516760be833b06b6191c2bc842b0a96026c1f9840b12fa10d41e6859d09c2179447490472ba60c9c3b287690476400c2648f8691d31e6c8f489d88bcb15e48bf95751cba1b8c34d942c8b3b318c5d98651115a3b7c9ce85e48a7f18bca3044e189c2137caba442b86b6026c0be8647086610ac29f845f022643f49c292ef04c61b3a22fc579085610cc19d845f0eda527462888e922161b2c00581ad0e3e16748db866b09be31aa628c76d0d9e0e440d68c6688bf15e4215843312fa1b3c62884cb09c645fc22f82ab04d914fe1ad86470af205f4215854b0a7e044c0fc93bb018a30d229fc4330676318c5d98651115a22bc76f8ee71e6209ec29f876d293a31b4a5b8e188a7f179429f8ac901de5112636c76d24e931ae11f905a98cf138c194826c98a3138426f8f5a9793539454446b5a34a52b40cf86b488bf17b42f4845f0ffd17965629643161d0d6e04d848d02fa2f24089840926ce43f4a18821725de31b496384330d9e16e42b58c3f1b1a32dc6b2802b0bca36fc2ee85df1b5e00c41ad8f388bcb16e40e791f50efa36bc2f28030982f1a64a7f4bc982fa319c2b58d79086636345e48c17293a574c9cb8769189646ec0e64c17a21631425e4cc17187e0aac5e44c678ad605f404d8d79067610cc6c68c670c2636fc3c287830efa37046e390bb0061319e631860b1b7d318e3018bb298a307348ef8c4b9aca4c846c645d988124d9c97783cd0869026e323857b013615ac6bc459da34a52b40d285ec84f72c3429f8ac6813705f4323843308561ba42bd856b1b1a370413d81130e7e4d9c9c2821725de02ac9638c3f1aca1e146df85d90bba177c2cc859d1b5e00c448c809b19fd09ee323817d0af61ba42b58dc108660cec6258c511b8236340e6827b2332353a628c6d9162620845664c4b8866363460b82b31b861c846e2879b0ef600c2056c583261a301c0564c1385260322603c06d00e24982602d0450bd1300e1618baf0e19233e4678f7527f930061f2843a913f15ac6e5426d98a209b413a94c084db354c1368d688a6b14d444f8c8704ee38d25f4c70914112f9e62694051981176620481f9042e0b1c06285d897c70bfc14883f324e219f20e6cdc11b1a09d46b241b7836e307461c81cd1881119e2338bc697a319a48a44bcb8c5e1d125e4c2791a9d207e0fd881e978f48141604bb394fe14fc5374baf85861a9415e4bab9f7e1c223a2c74507dd2c0e30692608f333d643cc4399896a12a4645417d8a520e640be8b0314d22752581c50714b92a765d58de0945f03b40778ad894130fd479141a5835a06944cb49d58c8e1564a92499d82e251221ccc9d50c8e26741cc81712892156454e49d582fa14a47ec89d493b3273c96e85ed0bd6290423e847b132e1c24071846128dd27561e78d9b2a9227547fb499d8c8e1eb4483c6470af215646e547ff8f361ffa468c75713390d262c185e700f641e20bec9d90a02160c1cc831d0c8e1eb4581942d08ba36b40be860b11ce0d246ad482784563f7a3ffd047064d0e664838399111e291a1ccc90711a20e6476988af117220bc42b923d2b5a28bc1d8930326a6) (q (ReplayFast.packedGroup 6 0x24061fa83c10bee18ec3268901115d2a061df8a80971f25143264a819162402c45988cd0db63c2c784951694af1b1c48e49ff852e25524e3c17f074d261e0bf87610b9925b608394272c251606201961481a701642c08559070625b455a80d3244256cc53c48e98ace194242ac3f907fa2bca2c0c05911d216023cfc3bd084a2154445879e8b0325b432387ad1fb216043cfc5592b2d16064b683831172215c4c388b910ae22b476f896d070618fc3cf8580930f2becad68af292db01641c1896d01a648844c38a78874f02241d381d692db034c4b6922100b125b602c855901a60c0c1c1896d2b2e18f445789c707e23bca4b6c96d01a527d691e8a4a93b348f45b849cda47a2ba24e3d36315d1262e1fc87c091d34884069438380b223a402c80d307e60c0c383879717aa23d443e8d1926d60e0c0658d190d120f321c1c09905221054a4e83831f7e0c5c0828827904e094a4c3c55912db0c0c31f864f2b6222ba2f2c7070bc92556206902a92a30404082802291d3191c47480d2920f0f3c7718d9a91d31eb4455c3011b0d00fe01f80b0913f0f446cd889795020ecc82b429b82f2100414d456188c616ca13dc6030ac209ea434c63f2b6d1ad61e086b4904f089c5d747efa41e3cc239ac5610c7a13d48a146b1860a17622ccc33b0816085c0d187f107e60c140d285d904720af45e382c107d21a840b9835281a7034c02c414ba96a2f9a069c0d30296166454b863d0ab2565c45688af1dbe3b9c39a8b530d623f5c56e46b18816085c19d81a30fe23b9c79886b116911cd63b6949d1e621fbc5a4459981a6052c410859914f23b4c457833b0812085c0d187f11dce3cc455186b1860a08e49e745998296034c41088690c06156431e864d115a3db419d80e70c8e1c642a3854909e613dc9779439067607e42c186330b32209c30581331b7d16660fc85750e6a35942c8858f0b32088435e8cff1b8e367c3a5874f0d62218e43188a090d315643018979159d1f9e91e8b4881a7158402c814b060a1f9c2dc860301a51f9e3f388278c1635ea40ec5ff0c0629da37cc6f909fd1fbe20583c118da46dc365c6cb285d1f9e0a583050c8e15d46bc47638eae05cca1e47358aea36fa38dc6030bfe2a52382cc050bcd1be637c83ee887710ec099833a8d5f0e8435744458802111201dc569007517962b5871a80cf019c2f2470187ea271a1b2c16f06c916de20285b6885b103c21646b980b2004235ac2ff20611ac634993e08d133464148840705fe2f541f993d68bdf0ff499a45e58d7a44ba2cec3ab2c810c661fd83fd15b90abe30188968537058484a414b8ab20c640a5829b0b3a0ff4157459d8c7e193c45c885726060eec53f414b8632052c14d957f14e10a6e14d83188b130a4c14a84fe8b032ad47eb8b8c885708ec76c435b87ea0f3c10d431982960c645ad8ad90c7e193c4568f6d15263b7c7eb8b4f293a1c3c27a85410c061db4458900b116623342dc870f1526262c01886b916220efc36d878f0e521cd438287010fce1d8a18cc14b0632527431e864f116623344568edf0e1e3f542154319829618f432788ad1dbe0c641ad863d0c9e22b476f8fd70e3211e645988cd08571cbc36d8aca86b73f54577431994ea100c40e40559f4a0152186c30d0495052e283814b06322a5c31e864f1172215c76392ef16a50c6614d814a85d30fd410d42af8c060ef4ac5429b8c7a225213dc9450ca1052e31e814b16b6193c45988cd13fe2cc20d2c0dd01ae209a0a5c63d0c8e1eb47ee93650e1e22b47b69457130d034e27a863d26ca22b44578849105e3b9c10182011e621e54069814b02ca1d2c3f7858082fb08ac10b40e589fa0a6a02cc17d00b2498c0be8059034a482c0be8059034a113c9b3840705fe0a441f980e50632043c6248be301b653244ba879b04f616242ce40e582fa4d9c1f980591a32113c20382ff0522030c30680e50e8506960d2817d00b20bfc81883c1080e0fcc157835b17aa0ba21adc2910c8e15e42ac8bdd1bf60af4072c0e52c510abe0be8059080e069417f903107820a441f9864703f210aca4493e9274a15e42ac833506b640cc15780310ee637020d2c47902fa016417f876d0bca2f5461a81a512ba182c96e45e588f21db40be864700b215e42ac8bdd034a2574270c60b20f111e60be84e100b10dbe3cd93ea85d3101c17f903107820a449d2835b0e163c64ae942af880e0bfc1f9842b1399086e773821a80b3016423c41ad83c230ca02cc17d05d24d9c08980590c1a1ad415785ef0bca0dbc0d645e58816191c2bc85590bca3974371869f08c61a6c4ec8c4b03ce16ca2f7ca2710422852157c6470ab215ec15785ff1b7d17960e684331af10ba6174847982fa102c3d3853f0dea2fac61a890688bf10144fa44278ab225e2194c9511a9d0ba617491a502fa25f4a4e876d0d9650bc97a42e982fa0fcc23c8583084e0ba4305845f180e02ac1949041261a400c31c895488bf05f420586472aea3974371869b285a15e42ac8d78884f11e40be840b0c8e10cc21386cf0c1643f4603845f06521564625447982fa102c02c8a270c7a208438c8ed3142a22b40fc833b27763db407380c51a1630d451844278dd202d47ad42e98dd202d4aba421ba4ce086a159d4e912d90abe51e8821143d026e474871e80c73e949b082be80b3) (ReplayFast.packedGroup 6 0x1f9e7e594c9021e2f8a3dec5f109d91eee11b87a88ef30c441a9473380623bd46e987791bb91bbe1808bd48b333a7c75d84ab194111c61e88955079d052e9f9814a85ef55b40f48c8882971b247c682f6812313c436184e881070244560870701065394509830517aa4ac4479883f11da3db4a2d80cb08e22a6c0a58a7d227216640738ac30c8222da0a5c70728b6032ca728a13060a4ac4479883f17aa052c238c40b07e610d41cb829101321a2415e830926a22a9a1b4c751076a391a0a5c3211535024604187ab012249040a58a7907e610249318a97087256ac19d8a891f6251ac471837f1ae2090c556414b8f5608145078fb124c62a5c075924b19be37d499e814a81231c1c3d58de717d649041f98fb10816493c3778439055a0a84386931d1ab61a640488bc914050d6e5e383e912b5081e0d989b68107020c1038ac1256223e442b8fd3153621c4509901f244229f2103c083040e0da41ad873314f2488454b8fd308e2213a399c3fd12823ca4551831107ea173454b8fd3109a213c4298edf105e497c5e1882b04020e5c117889315122afc36d8643050e082c10680570cdf05244a645cd860252e21adcaad06b629e420b9221152e3bbc10b8fd301ce05dc42686af15110d6e1ad801f152d0d6e55683012b5a3ca4427835b15450da6041820703fe0da495888f910ae3f4ca368a7e86d3488495888f9055f215ca368a6e840f0abc50783690b9a2a5c7e983fb109a213c76f820714f211c66338470840f03aca218207157e05dc3b6805c8b9b0abc1b48a0f1dee29e40fc8f2708e33d0c5514369855e283c1b48aad07f210844278f4315460e9e183835a86d30da453c8417155a0fe4210884f1dce20bc42688410522080c3cb80cb0dfa0e94a878aa311260fd49f4944f157e0b1418487610472312c1b34369955a0fe4a3b42afa56223e442b94e528da280a0e9c3fd1e69020e55c8ab50e0e4ac4a7288ed11ea282c7b6887d119a020c53a841724423bbc54980e70e3213d42a888b7251e1ca42a2864108a61b4c2388493156e2acc307866e81072ad495888f71dae080447a88cd10fa23b438381590c8a13d42a8928f1092114c2bf86350b5e1854a018ab280d309ec01680690c8e034c40c82af196a22c445c87fb10ae020c2fb8ec714ba271c5984083971a4db4594406984f60abc016864701a6206403483ab0bee32d445887fb02fe075c4578ee70f2a1e5c346882f0402056c1018033201622b442081d3138e0334041897b0f7a1bfc3b0874b2a2e199c359836883a728c43b0887e80d332d44578ee7105e18ec52a82030f2e032c37e867d16a62ca4044855b01de4b7a016c119055e09ec06983a70b9a1ccc1d5817f196a22e442b88b120161fec4578ee7115a224442085f70c76074c0eb802d0b3a56b43b089d30ba2545c1b487970e961d3c034473384f60abc1d380d30b9a18ec4808b8c8b9b2e645d286030756145e1fc863d13dd0e9e157827b01a60e9c2fb8517244244e47ef80e702ee17341d5827b055e17dc2e68cb51162402c3fd88ad1082075c3b083692a2e09dc58a85590e324ad22e6cb53084e2ca228bc0d304f60abc1d38cb51162402c3fd88af1dce20bc4568891108217dc31d81190e66145caca896104021e543cb87610756057c3a5874f06d21744a8b81d700d31af403484a104ee02543e786ff1179145e65a88af1dce20bc57987970b02080c37e8b53019619f21d3cb990c065654583922116ce15644bc8b3c81eb09ec07a82af01a6191c40c8cb5115e20bc4fa8cb51162402c3fd88af1dce20bc4568891108220d42fb863b26c62dc44d6817f07560e9c3b08e0d0b3a1e5c10181d706d217440ad815f0d1a1d2c066811b01061af43dd907511420ffc389424b8ec2403207ac517055e09ec069890d0c7617dc65a88ad115e22c47b68841112220bc77387fb201648f45b8817f1c1a1d841d5859d0f2e057c0ad83690b9a1a343a592210c461f9c2ac87190a8e03d437f824a8e6705fc0bd8af28a2f0abc13d80d30a2e17dc65a88af105e2734aca89d88a2f2e645838ccb17090c662ad8516855f034c13d873317ba32d4157831918ce22ba635c47508ee1f22633c31117660fd45e1431981a609ec3998bdd196a22bc417923d1172215c5bc936d163d0abe069827b0e662f7465a88af105e48f44568edf18ce191c3d68beb1e4e32d44568edf0c7631ac57d8319055d31ae9ab858116b5319e5bc935713992f763238ba5286a2c1ca6b8b8503f23c9c030829517b924063018c9c8e67104439981f912020fc4188824d18ce31aca30829302e61d5c0d382371c31337618883c124bd2406069827b19ba32d44578ee7105e17dc91e82030f2e032c37e867d0fce15644bc8b1e8e67034c13d8cdd1202034c13d8cdd196a22bc773882f139a16043f3820301961ccc3cb4cdd8c06535c31e864d10f22e12669c057102d333648e83e9280d332e31f829a997f45f41954cb58c76569a659c63b07f60aba64ec64d1172215c9ad4c8b87ea0932636c29300c23f1a635c3f317660f048a84c6787e62ecc1e0912698c702248c44c518c7625164a2864a989705dc29b4c059f424e7a600ca8116352f9e7938beb0d6a1eb25eed35f0f5a4f0a5e1cee7105e4fba5d9c3f5049a0a4c208831103f2518411d8239046e069c9cf89e30429)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144c18d68800b105c0fc8c6d22723f7c9c280e701fe05dc1fa81a51ade0c1476d843512e606d47db90b902aa0a24002878b0be23d3c2fa88e7155e2afc1ff87348f17109c31e8a8b16562a0a34ac417214236ac9cf40059fbe105c9c281b502aa3edc1cb89730d2a07e4323806901c218e4319891f23a656642918511223a17c437e8749000a4e7c3ad90170f1536a636d850a9adf06946b4c3f50c8e1eb46d441a587ea44e407f841703f2034c6b481a51ade05f4182823917fa0af438583e90ffe4e7c61a81730a22375600283529adf191c6b780d29ba71b743974dc98c7220bc773820104061e543cb815901961d2437e8531123f18b448f450b8ec20ea428588450f19371e1d4928c8e63080c3cb80cb0e61247e31c891f0b69370e2ad80ef0a8d36ee27987929b57397485f4c6d882e07e47ef8c6d277536a620b81f91fba421c9a286c7052a2472636c05918d936662ad80ef2baa55aa6c2c9a113a1333666688951b0a260c7878b4b168618ec2ac83f91fa1361666688950f3e2a3a341c46b08d21a0a44ac63d1129360e3238aac9ae3180c2fa8a988c033f7484386c703f218e426391e9268a426c0ec86f525f622bc41782030196340429984a30b1a39a22f9cf6d10f5131e263856f0c0217cc54c46018bee18045b144c78be235c454c84c70be717cc54a4d718be217dc30084c716c5333620c8647155a35c40698417083207e432387ad1fba421c3638ccc9ae3105c20c81f90c8e1eb47ee90870d8e35c48f487710622501a666c3f5199935c620c86471adf1eb46b4cfdd082e07e429fcc3509f214fa6b1c56f098d243e2b781030fe2037c48749e3882e40f4a4e876d0356278a6adc29320ed332623984b69657156438c87611df922562ac8894910318ec2fa8fce8dab100c93946778c7222020e9c30503a509062208f3083a7074c12086d5060203845af8b351ab6039c07f81330e32105c66486fd231a19dc595864102fa2ea26add1390dab09040e9830116be2cd436a813315fe038466486fd1ab6463233bcfbd08ba13cc5d186dd0aaa151c33b872e9ab71c643228fbd08ba13cc5d18555248d332638c84898f2e122447a46d58482074c1808b5f166a2df438c8cc90a9615bc5d186dd0da93326120830116be2bfc07d87191ab61bf40e98b3501c204fc8c694db19b6442c8908cc89ab709041808b5f0f2e23b476f8fd515fd344e85e8ff291b70644a8d424191b60c045a68d1309461c6489c80e71fbe05dc00c81d307f62c8c7e98f35109a1bf441a86af231a0b545ba94db04823c3c1e88680905b0ff47e9884d109e3b7c106882d0415344e46d83011a2535663938d9091b71a4c46d8301084a213c417923d2a1e0fec9ed8f0f1535354e37e8e3891b70c04a0c81d3060210844278ee710a62334417884d106a140408c83d90f2e1e5410182012a6e1bfc381874d0066057418f8847017603543eb87af11761ec4127871705aa03dc56988db14f9089636d82249a8b082c1068d3b81e6017c3e848db95c21e5c3ca86fd0e92223446d8b049a0314bc7de8469106532361cc8c8c99e30f748964c8f801e002c0dc44a3826644e20e9c30503a50e6625183990b31128e25184af0962323a64fc0731f72467a0e9c1d303761eb444f4c1d9a0233c40e28c1c992b32849d1849d192932366468c9e9a57013c2374d15801a4cea689cb4d16fa007c5764d11a58e4e5c09f4c9d8ade32725fec0dd17f90dae0b9836a9a0f04ac89c4cfb92e64152679c00b02e916262c4863299c3066c0c8822699bf01e40fa4ccb860a4552602c71f1809327622e918c99130c5c0b4927a98cf389c9658e789897037c4094bdd96460c2c5964bc9815218640fb4ac187820c44aae86e3211e1b0493a4ab58bf2489a4b6cd131a1a1dcc688496b877e365248bcd571fe6354a446c56f0c324dca39bc3f9122d0bb617682370e6d21ee2aa9616907b15bc30c845d25d920c62fc896a888747a422148138a5e14c423587c989f6008a39bd14d04a51a4e1d893a085df0fbc177839485f30fa418a82f88a1b08a40f741d38106074c2868b090b9b091c556450d974e17345cd8693170e0fd4286830110320e8459f46939e522e9a2e6cba707fa14342e692790ea22e1a286cba7003e2da2146c60d03dd091e180829112d9083e06b822712ea02740fa41d38106074c3838551166a083c5af8b350f5a1b6c3cb88f5119a1ca438792d0841f276c38c8ac1029a2bfc4c18f0f17522e4432082431569053638c855109ea1c1c32284031a164b04442888d05160a3443d8ee71062204c41e850d251e1e5410782d5006e1a4c39b814d048a091c3e44b99916e2dc67c892b09583039c07d913915fd074e041870703a52ad616a9217116d25b6975841312d92ab63d68a0e83a72ab491081d315a64ac42a892c2955b1eb450781d315c22b4c1fd83bb1e6d2a2604e8022941f105ca844a038bf237324fac0fb116d1b2e2088fbb236e1b2c3d449d98762403a0b3c16702da008a4e9c6e91af927363069116936f3cb498149ad874a1112112c78f0b821e22111c223044a211a4bdc3f112c30f3421e495b81de03b453849558472008a4a0c3bb083924364f3939e9203157c36c872891431e9c3d291e90d8e4d143b885d725f521fe31a85b09033549c981410f821e56a20a5c14b0905) (ReplayFast.packedGroup 6 0x7661fa81d915ae0c443ef83c315be497cac241d9874a145a0d2c16703ed03e62fa8b5c81eb17dc0d2402d805a2a3c30180f50a02000456a898503b22d2c0bd925d25b222bc458882f0ff60c6408c8201040603e407984c6863300b4547800115aa05ec3018a3718c62c320ecc02d151e03d40ec800115aa16e492e88af105e3b9c35c830504024f3c3ca81590e9218e4a6d8f7083b300b4547879f1689069618c9300805b000401681a514e218fc0ec95b7152d07660ec871b14d235c20ecc00114e218fc01683f10c9a22bc0ec8cdd152107660008a710c7e1934457882f125210047089305030206144a641a5834a01a40ec860324ba565445788b310ea0c1476d80e11dce20bc30182010f2a1e5c0ac87490dfa52a4587845308ba1b6c5a885592b25131e0ad815f04371ebc8cd41d98c06102c0ec860301c20c145ea83f1115e22cc10d93cf10ea1ee41a28343158a52a436d855908a61174ac98ada86333e04ab541a587e2016435c8d710c76131c0d28a050ad64d74a7e88ad115e1d2476f882f26f2080454881591245069626386b907e2069418883c12ade49720d2c1a502f618ec18c8a38898f1ae431d80591ae229c450b856b2ad653f445788b10e9220bc3fd8201158a05644e389a115ad0696301959481bf453c1c5402d8002037c26380d3005a0692263c6470f5a0464070856319821e7c53889290c7e0ff4a108ecd041a017c05c87d1109e22bcad6864d15223f64263456381c20fd432387ad15b22a4c301925d2b2a22bc5a78ee706221e5492f8bc30f2e1d241a186fd162252a436d845d2a89037e18386472945001615282a30a5d000600280df1fbe44e407f8257199a00042b18b4526ce2d2c7878b430ec205dc07385f50c7a156432488ad115e22c444892b51dce402c55a8791168e1d240b786190fd9158e6c1853f88121e2a06fc001199a001406f8b45146e4d9c5a581231162402c2fa8b0d1e1e2d0c233c7611b8d048e2fa956a81bf037c233840926ce00441e3940f0dce18ec204913901ce048c51f85f5171d048e2b5864f25be22cc04087e30d9e048c0688b1488cf28ec06f8b5b01a2158c35c863b0bea192c457830f905e080a06fc0df08124d9c00883c707e23c3c31d830f1472289c2fa87610db60ea43c695e111c90c3e7ef818f2272039c9c286470ad625243278f79019622bc37e8ee724be1e543808749275618e42bd881281bf28ec35c85f52b0e22bc4598ee710ea1e543a493ed0ad62d64588808d08e6555a002c00101be0014547830f0002333406f8005151e2d142ac863d0c06565c457882f1ef253f410182010dfa1d240658159060a4f3ca6d94a8800b00140698069034b2a5c31e85591ae22512002c46708120fc40fc8fdf02ee0c140d28edb086a1a54a1c8397000a29fc54c863d152235c429f40058c8e35c40ec88ad116222443fd900b03ae0204aba863d161e001458b453f8ab21b6c3b08649255a1e3225dc63d2025119e32387ad03f2105c7ee853f0c010c3e13d8b4881bf00044938a050ad6037c0698a97153235c462840df924e28142b5864700b21ae46b8863b248a3de4a7e88af0dfa1d2441782030e6a0802002c639130e38342ce857f02b21d2448f86328003333432380050002105c18789831e1e44e47ef9385089203fc0c782570146037c25d830507e6089c0a384350d2a15d40f284ed00a2119a25dcfdf02ee44e40738f0f130612ea06fc30f00023f7c89c80ff04ae028c0c7817701ce3c3c20b9385130611240028ccd01be12ec2a38305028e152c38c863d0c4617d43248979115a17cc58e462396422e042ff89788a8f105c89c856f121e118498484ea89772dec5b6863b0bea2caa187c0052272039c18780d301ea18f45528aa30ab21c644f985f51bad0c3e000913901ce3f7c07f81f9061e069c31c846b1da612ec45784f3105e3b9c3988632861f001418780010ab6191c2a3455b87e61ac22a3c6391fbe105c67d89d1097213e460284f78cea538225dc63d0e32156476988830a8d12e620b8639123e2742187c417000a333454f855918023b4a04bc433027607da000c0050002016404b828f14523c3c7ef8a4502ee17d46d440978002001466686b9012e0fcc7878fdf031e105c9c2913903f2253c39f83ef056612ea04bc1bb134a021631d856b0c9e22cc46691150bea1f8c4568f6d111603bc38c892d1b323c2c397872d0a8e21ec06680cf010a025c48286870c4613dc3e788bd0e961d741878738849f093c16a4001800a000450380690d7217dc31d8cb5115a22bc4598891105e3b9c43a820104061e543cb815901961d2437e94a908a61174524855b08e612dc25c81bd0ee61742000c0050d72249c31d856b0c9e22cc46691150bea1f8c4568f6d125603bc38c887b1b3224b46e1872f1e1600ac0428001019a188c27b86d70f661f3c45e874b0eba0c3c45249278d7232d44578ee7105e01a402c8647124d248606586fd1b751cd60ac80cb1241070e49f81c9038633d22adc55b13d906fe6188c87037e3082002c417000a1cd46c1878b860a2452224c449227a4e7a39ac00513061cd478791391fbe00440bb878b01ce17d421385f50c762cac515478b878e1e2a504c6fd14111e2e008863b2272039c20b81f90c8e4eec062856b25be020478086190b1e1ba42bd95608e6b)) (q (ReplayFast.packedGroup 6 0x36942ff8b588f233c3442287908f3f07f43cf48318c3221ba40ec40301f6154caa848098dd237323f6c89500591f3e20883948f9b50c43c947b3a8de3df20cbc19729b91e7e31c863309f619da3c8c39f0ec220c23c5d2210b9200023aec63b24911d1e34a8a648e7317240084735876a4952125c5f5073e092a396c171179105b60b680a703ed1c6e7b2908b09d91c1640494428daf17d4aa741d991da23dc76f8ed703b10f6641780f883b3082c07ccedf041a088c0ec405f87fa18fc32692db1c2222bc02f882f07b203e228bc63f0c9a22bc1ec85168d3715643274167862227740b3868983fa27fa325c3a1103109ee13d831d06320c04294c3f50857156431e890284f70c7418c842b04f63c9c2948bea84f70bdc35c864b085601640d986891a5a561c7fa88ad1dbe09ecad789068d1314a4215c6b907ea0c7418c82ff10d6561a17bc31d0632191c5f382f681b31054a2783f5060203645ea809885ef0c7418c864708561eb420a944f00d20fd43258beb0132036435c8059036634b40bd890681b30fd4148830101c2036431182c3175e0bdc011442b863a0c6420a944f00d20a4417f92630d12038c68f879b0e3a553432887090855097612e89c4852f024427886e30d361a649b940d9852e040427d80d901910be62b78fda85ef041417c423d8e3a1da4ae941e9989237c20f1c173047a0f7a05ed56d05ee07a40f180bc8d63126c75746878c4e4a520e1cc411b9a12b46d041bf838606fa19ac757066a36e2325c64b063a546418c465184a61614328468392e63f7a325c6470f5a3f7c32585b9063a0c6420981f90d0644e4084810b05be0fc485c85b712e51a0e18e83192272042c1f8864b0b72104c0fc843522820262337c75b257d19463cd874704a5192e18e831924421ae2324c58303f218e431984f90d05182e30594490be61922178c2f1290e4f8a324c16b0045188e180829107ea4c622fbc07b089117ce2c194c285a71b6c2fa863b0ec20ea43c688dd11be239441a88411dce222c16986490e461e5a2c0c95b23e50c6604b83190b020f0418883f12ade561a2c0c581012e00b400085f70be6180631d95b714f117de2c08097005a00042fb85f3880618042f993788c0324bc2fa85168bef16e432385f52b0e22bc6e4854b12f229ba2f9cedf115a561a22fc3f108bd160604b8319005a00042c08cb510f201a42dc81b3196a22bc2fb86470be637242a58979159117ce0bf83ab070734b468e84331a350c6604b802d00020c641c183fb11010e0e4108a74863332cc2fb80690b0232d445788b3105e3b9c43a820104061e5c3ca815901961bf43a494a91596114c22e8af90ace023c36e84bc84f729d49bc8aa8812f00040168123012e20840088383160e0c6413d438380220c14070906f14f62b4400883050db60efc1c183c115ea090c6ae8d7d182e423a1c1cad10db60fc47228ded1582423c62e8af4812f048c04b80590a020c641c1459d84860ea42b1c6db0f99025e0c28123005a000404b85628a0f028c544409780b2025c1e387df15e62b3c4be8e66812f102c48a92c90c1a05c404b85068ac7048c016800100b2158c38c85591da622cc4668f0b14dd158e06985830c7229a440e85590ca222bc4178ee71e7e08043ca81590e923dc4234846b0ab219442058a81060a2f5497c8cc729da2b3213dc27b14f5155e0348abe8a473dd438245178c7e4c14708864d11120762283d18b0b0618e40b8860d1efa263433b8c4b03fa148a035c147028601ac05844c7828649340a3414d81f60532233c0e1058103c6201863f1c224c14326805f01e22182091c123030b208401641819faa15649704123800200b4091889515f9048e000802d112a191c3d68123030217c42ff81710b062be4473850715f506062ac89791595048e7ec8906805b000401d8ad5130a00b4091811903020fcc6658b4308ce2d242638b4b0bea0612233c03b000221a456a41818076000456a863f005a2d141fe86b71dbe3b34106818108ce2d2a0c0c05f130a06ec9a981811685119e2fa8466898f18e4000803b15aa18fc0168a690c1a160c5a38f3f0bfe4042233c9ef07762c32091c03b00022b5431f802d146e1ae42fa8123115e22cc4178ee710ea15aca7e94e5040608043cb87491692032c0ac86fd29524eac2298b470db23322093c0a9024d07ce2a58142830b100431f864d1c224c144578185105e03e63e880b9040500ee01680f90632000401680f903e605c435c9587115a3b7c9bc88b310ea22bc773882f0bea0f1c1f8925f04061e5c3ca831101961bf43a48b0f147253945a993ed29522d44229803a83e707cc18cc30520dd07ce1e383f10d7217d4ac388af1162402c92f8311158a119c56b41d980be19bc10040f9800200b418c81d90c7e131c2f885f50bfe0fd407c83fd2842082c10695b702ee039c0b891330a2e0f0c8a8855703e608e45b0809d132d145e0dd85630a2e358c5b1456380be2d4c4c88181ab5a0604427882f1299145e2c18171133a43845a88749142103e607c8b5914d256dc5ad44c78c7e19344578ee720b2191c3d692b10f2e1e545ad86fd0e9222344848b108633076418c863f0c9a22b476f88af098e0f0ca3144c78d724de402c95632b5e2d3a18cc5f50d71076656c81d90bea17fc56f8adb0fbe29a456b898b15b9) (q (ReplayFast.packedGroup 6 0x1e5410086fd01961d240ac91390f2652a407384f308ba38145bb4085911e06c4a728b78805b223c0d880010c8e18fc016803b00d22a7c2ac8ed3115a22bc07083011dbe20bc773964316da3de43ca82011de61bf43a4815907ba030ca54846908ba0d1c30e402d911e06c431f89a5148e15ac32788ad115e1ae476f882f01da03d410481870306080c10080cf019a1ebc3f481648003223c3f6888f005a00040d8808500760c645728a9f0c060602042c88f005a00040d8808505ee2b94a2a8a46810b1ae4447802d000206c42158959010a2872215c6b9111e00b436b81b1085511e644a80bf2a6910ae4108a3a85df10543b682ef2939109ea368a1486df18e4b0341b183620dbc181806901c20a441f982c30dfa2c943cb436f8362156402c801105fe0fcc435924485f31b647f842d3878a4f1c46d8b9d05220bfc1f9867d17aa2eaa110c29105fe1f9a0d8c1b103760c641108001005a180c4108427158d0ace38c8932844306c430184bb1e6106c61108001063a0acc16980690f16038489c80e70ab62a6431e8f310ab21c640d888ed15763db449982f885a708841b7800085670884000831d07e6102c01d8f0f032f3f7c0c79385227207e44a7873f07de0acc2b2819684430884447802c8443088418c888f104229ca110c221085600b2110c2d300760164008863b0ad6193c456883501de1c64042822105a90b4e01d8059002218ec41085590c9e22bc4178ee704021e540ac8749085628644d08a1b05a62852215c03b06df016439c42b78b02200a12dcc570b82309469882771a5d092e2bc857b0e124dba0c8c4f311c906164f38632828327d47c986d48247095c10a4101a1923e6c069c077027901a601d80d30c7e0504034803b04f6040443480d28203172455140d38076040403480d30c0229ea080d221007601a4080863d02460506adb8556824700ec03488dd0eb9040618c800114e503e6457882f115a3b7c76683fd0c7e061407c40c38c7203844178ee71de64f3c79f82b722ee1cc201dc24b02460a44180803b0c8e096c1f988b1245634642278407041a030c44781410c2608f45e593eb0f3e1e6c08085eb12ea03743a141418c7e3bccadb88af2b0e2e12082c40d05220c040548191020a0502125c03b02460c0412d844f048e15641068d1907e60a44061824b15d213d4958870711ea186494e87428497048c12d844f007608341f982910602030c12385591a320e5c91588b10c321d0c06580dd01ae10ac1b7879904962c1a1b7c407047a25d41b784e088573cc457988f509ea1c1c904425b8c8e1eb4455812282830504179825b044d0416082810101521864114819112a2119497685b309e2067c97990d1139d0616457939b1171048e447818502450d8e9a983c88247223c01688890076048c182840b041a156448a86ed15d1048e447802d11121fb4091420d860a038409341f39e822212091c5590e3211e476940f1833207ba04bc3c903ed017e12b919e807700ec04b830100be0fcc215405f81e20c04447805f0a522dda02fc63f037604641fe805f0d6e076476f87951d9a1e0c4db80f881e3091c1808ed3115e3b9c7988ef307ea2b9a04bc3630076046404b86e9030a0c1420583f3086a22c431f80f108063cc447688f71dbe3b5c445820d0406193c07380cb03e503c64878b130ea218342c188cf0db655d46ee843f2005025e2a7802d012e272c5bb80f10bea048a04bc02d0c7e41642fa8097135220b22a7cf290aa50f661ec884e86c700ec2a7830507e622c420584350dd20d8ca208acc86c70e5c44491391fbe260c081818f1f6e07844878227028e152c798875111da23cc420882920161d745ca8b3906160d8a2a7c03b0a9e22240168ae715f20fec44081228a9f00ec3238aad15f2153c56d45678f362d5201dc03b082a191c2ff88b1089e1ba432680e10ace15d4a76464d87e60a44180867d057a21f4a8394db132a29322ffc6470f5a259a01dc03b0dd20c1480c4517848608764be8e1e807706ec2ff864d063a048c01d821d115e22e4773885711d2100c28b48e9863a22241fa8fd30f2a1d2492b8acb05a62bba326c5ff0232360c47490590c9a00b44d280f08c9b17fc31f864c91d317fc47488af1dce248c7988ae4924722e442b8d171fa600b2487cb6304962d422a7c3fb0a9d143630c850c90fb52cc09e436387fe1b6c1219591050a0d8c2f8808125111e6618587511e621c1c3cc88f5045e21f474b82bc8f3f0c04951879f0f36037406b89750bd5242606b82910602188c8c5822712ea027462c8ed88f3f04f484f81428cef1e7c33b41678786059a409c6391025241e31c8c4a920b190455a487b8c8221ea481c3f11581239632292468877102421d42f185e24b1a2abc0d30aad0e662f8839891bb156404141e38eae078a311c0dd0c4522f6975948a91630fcc66548a5805a2d3217bc1bb05ed0c6618e8318812f0c7404b489581b6356a01dc31d007501a60dd8068911b07ec4c944d389a64be2444c2470001220e30c845d0402080c0ac80cb11064eac35087b2910718649d588e70b0a1d6243cc4e9185613c214bc0a90c3215bc22e829690eb01e47e1464d9a2e1932437c6e90dd521863508758908b18640fa41918322322241ecedf109a407a40ec0a91079154e2a9824116b1154e31f881d0aa6) (ReplayFast.packedGroup 6 0x1f960008a7c8fb3000452c47d78002290a3d8c00115c11e7e0008a9a8f3300044cd478b800229823c1c00114d5181e00086068ebb00045ab475380022dd23a6c00117351d0e0008b968e7300045c8473180022eb238bc00117511b5e0008b048d73000458446b780022bda359c00115d91a6e0008afe8d130004512468580022ae2327c00113b519360008ba68c8f00045d1463f800226d231ec001170d18ee0008a4e8c370004553460380022e22300c00116f917fe0008ac28beb000455845ef80022af22f5c001151917960008b408b97000459145c980022c622e1c00115a516ee0008b2c8b5b000459a459980022cfa2b5c001146915960008b3a8ab70004509455980022da22abc00116d5154e0008b5e8a9f00044f545298002299a270c0011705134e0008b648977490c9e98f551d521964757442b8c2a16ca213c109034d0f660d38f4c817f02fc094951c87630a44a9087e4830b172c3ad857f030a4e7a1ccc4730aaa3ab21c9cea723f234fa0a0c64502810c7e3b4949884ab10543d2423587b645ca0f6c001167e539451a41c799f208d46cb859f037606dc0e380450725016e0008d8f187234740fa81c5010500ae4bf8f8d1872364425a8d8f095a36244bf8f5b005607b4667402b9eb6357c61c8d91096a363c2568d89096636344bf805b0056208a02dc6b300b62f5c12a91cb0592365436491070e3e002c33584d280571f647d1802b2bfa3522015c2ab1f4a32c4280811b005657320f6cd5f06aa1b34ade85a1006234741c895b503da3faa127c0970b9a00045af8aff00022ea432181d316fa03ec38c8f31173223b45d38f6d01c221ec0938ba281ef4c0c8278f251e6e2134427874d0ea61bfc3838835044620bc100815d02c60c7c42380bb01aa1f5c3d787b1117603dc38b824e81e700043229303109a088c41680f316d50d2e69d820a81e7190c2f79303030e213442787d11dbe03cc9c542978dba49a20ecc643105903e603b913c812f000404b83b101f2076479885cd11f22c2c42b930283b3025c07c81d924423c3c43b950e83b30ec43a88f3111e623d447c900b119a215c4ec930315be10540ec861720921b642b88789160e1d6c38387a90e1e2402114d5e72b4200c2082c0a90dd103e604b82290b9a00043a883b11e6223b447988f91eda402c42b80f913b24c0c5828ae10c8204142a5856f16121c1c27a9299052e150c2a080e70fe90a5e2e185bb2019041600083b11e6223e442b930313b22b8458288f3107e1d44082829727ca2bdc58492a1256e1c1c27a855122fa4a42114c0970ea20ec479888ed11e623e4420900b10ae276407c81d91e1e48847ef817711522d442b9832483b30ec479888f910ae4c0c479883f0ea2185c192889d0a9615cc580870709ea543ca36929107a632fa0a5c61b0d2a13ba04bc001012e2e240a58aeb1e1e48847ef913916e621dc5a5818f0fe20e943e98f25170a1d241b2414b80022e240dd83fd064a15c45c2864503b1025e000809702961734576414b8376190c0c6832c812f052c1928f0f0696185c89c80ff026208a404b43479cba418a0a5c3250a9615c42b986170c6a052a0ecc1d92561052e1a38ae915ce190438384f50fa64a442fc86d908e64a6456a84530afe0c040a585ad1ea63aba1a3c1bb07fa190c19681d907764ac458f43398ae20c92196c3fd260617bc1ec884c864f15cc32e43198d0a4fe44ec42f78f36039419342d1833e52743b6886c84f735ec3bf8d7c836300046198b3a832b32341cc81950b32129c750419589663a720c6c0010d262df41da8b3483070004168418186160e7c94240f58f5a03d20b3c00103290596000887081f317e4a4940f580020b44530406985220fd49f4803905790166070867c80775124196942c805b1d2425c4001800200b420a944f04f602140d8803b00b20a441fa864701ea01a4000802d082a513c13d8085036200ec35c958701f215ac45c8857084a56cc77140f99172215c4568edf01f24de421340f9a8da28aa034c001005a1054a27827b010a06c401d805905220fd4323806901eb07e49ea87ad1d1e47747ee4069836200b413d803b0d72000420a944f010a191c03487ad13aa561c13d88af1dce50cc3ca40698c76156432788ad1dbe01a4061cafb29ca2872042c3f507861a240b3831122a227744aa4069a6f229442f28b8c805b0214000802d00d2223c20a8107042a030c148830105e601e4a06810706f60924a26936c81870a44180810705e601e401d878b154a06aca064069810a0004180806901c200ec447802d0362191c07a818d0ab218f47698f79115e22e437e882f1dce215c06182010f2a3b1c0ac874915c652a469c893681eb29cc07c8ed2810b00b435c863b0ab2193c4578ee70f2a021445c88571166233421285590362191c0b24085911e1ae431d802d01ea156432788b910ae02140c08a7326da2b1a0c0c63b0ab2193c4578ee70f2a1d24417820102b206c432387ad2756275207ac6b90c7600b41fe961501f21a6a042c6b90c76223c01681b10c8e021407a85591da622bc45988b91dce233442b8795084a05969af870f067103d6adb8ae8810b00b41fe863b111e56dcaf58a4a805b000444781b1005a2b94910888f036200b45728647148e15ac042863d1da222b44578f6d105e3b9c35c8f790406)))) (q (q (ReplayFast.packedGroup 6 0x570c55d89110ec21c6442688511e6e4ad480587270f1909ee89c827b01fe040c073832f05b6001c1fd80211fbe05dca918fd31e6a49e4426884f0e0e1d24417820102b20e643578b37071e2c721ccc0ff02062e4c5b7838f919e4a9a13dc2db000e0fec09992791b0e1964374827a865f0b6c338840f042e068477780ff034e039c787800707f60cbc38c8a87071e0a24645950f15410e3e1fd82d71072214c4a0432f87f6548c7e98f3524f2213c37e87070e9220bc1008159065e0c441fa89b8865f21ac5bf42db85b6488426942db85b60e3c32382db0e860cbc1d08564865f191c16d8743082e0ffc20e884d042e3bbc2b2817701ce1aba16dc357073213843a88f3111da23cc41a87fb107e402c97787310e323c3c89c8fdf0bde039c0bb83b702c24d34806832f03aa49b43c7875f0d160f5c1e98eff05b50e6645e85ef09760e6445e85ef09760fec32389e3078210ea25dc3bf0ac90e6645e85ef081e07e41cc92ef087718749a688230dd23a2a1ccc3110782208c37486470f5a403c7378f25109e468c3a4882f07ea25c21c7c2c90e8650e418288230dd240242b24359a5622e7a1a3d2f112c1008619d95ab24421eaca358021141e177c9779043026625ec21d42f9860a0fcc5fe85d880431eac01084a312ad052e23983990ae2196404185fb1d65001e00387ab029506162aa82f88297001c31a833b243a19840998021a44227dc7d890cb28d5001e438922122723f7c2fb8177029600845ae86351c4a2d642fe86d90aaa11cc0038347254d001e32080e703f22d6c27a8543110e001c0c285d0868f38947ef9139082e07e42b88346829721c47ef85f72272105c0a5922103f2020c54c8571254e419454a86d90aaa11cc1a3cea91cba115c78286e10d3214bcaf783592a5d00867ef81772272039c43892211c4a0ef40108b630c8217f41a392a720922d8425d854b09ea4ac438788ed273e3db43ad9045257e1a3c2a188011ace1d2c1c74347a4420084712887116c619041a385fd077a3f7c0bb913901fe039c20b93850bee1964409939f0eb641148068b47257e20043a4874b02b2233c5b084bb0aa213d46d78d65071e1a3a467c3f501c2444423581a7229623f41a748138bfa19041de8fdf02ee44e4073870f0f3612eca6b880100622d1c0ac876107ea03845a881a106222ecc6ea8812868f4884712913901ce105c99987a70e1e12ea010c871077a18d47ef85f72272105c91081f900421e9c84393b10cc2197c8f486c70ee24bec098837f0b1a268a010c87122723f7c2fb9221068e155446785710cb204c45b384f50d1e114c01048cf8aaa1b647129588868f21c436c8e251fbe17dc1a3855508e622ca1a3c6d90c0a44e420b8659026200841a38dcc917719646d848b38dd23aa2438c14b10e222cc89c80ff03f248849778635211a160c30485730ae2128c31988d721d638cc27f85e70cd63d5473283bd0c0a2d8478988e0916744e407f81f92442052c4388635211a160c30485730ae2128c31988d721d62d6471984ff0bce1814732866b1ea921c6461808289772d845b88d0a82973c3c910898322723f7c2fb80ff031e141c0a592210976283c3d58fdf031e44e407f850700be260c5ac8325012e15c4251812d10e1052e2b9814a8977260c45984bb067248842398b668977487c459848d13063f7c2fb8f0f24420c9430b854b0ae22d4c5b386d90ec217e425d8eb49167157c2808fdf031e44e407f85072442017c4c185f7082e3c3c3838a0f0f5622e44598325094604b42398b5d10e2025a459ceab0cb222ca45cc41717a2426c9cf8ecf27a61c32459ceab19363ac425a84ab1d6e0d1c74c48759b2e54046c84521a962337c844404d85fe013216ec1fb13860b7446d43b383f20b7ca658250809b0c143eb81830fae059c02640db8db60ea43b087892846237a026c5c90db610cc452804d07661f5c9ba85590c7221d4290845d0c32152c7be81f70d0218b42c3833f0dfa036c29948758b921ba41da8d908d033cac3cb404d8866172443a800b008201343408fc320b521d645285c9076a10cc1d987d70b9222cc61c808d09a61864422887520b63d6c8d289be90eb0f5443a8680916710cc3eb85c929064cac81443b38fae17243cf808902ce22940b083b319f230e4a6a94e6915f2c4c2b985c8915b2f345d881bd179d22ae5f98bb691370eac2dd41c99b2631140e48d04912b1acc07d88a48d271e7c07d87e4831b0634349818d02ce0eec2b5418d831a223e0b3878a911735b413b8c4687bb0fd41f790b9007203741ee48898e0e212a2a7c69b0d721c1c0008f3483b31b5c2a787310c8e0764269488181ba306214bc55f0e0e0a5a43ec55304861ce243dc7070ab11e460d887b70bca170c2e587910b75002630c85b30012143243bc5e50b8616ec4d685ac90e30fd45fe8239240e306242cc0bd03610f761ee8bf4838b09bc6c08d6d2162071466d8dd10dd213340e7c5391b6d07160e781c51b2a422c69446078952216444d860690db37342df8db28edf357461b957504de331c34f8d4684bb10343b7825c90d715c4483400180025062349c0010d2521a60008bdc83a700040e940838002020a1d6c0010759208e00095de90430004657480380024df23fac0011a810cce00083328fdb000449d47e980024f923f3c0012849) (q (ReplayFast.packedGroup 6 0xc6409f830506023f7c10880ff214a001c01783df093711ac21643dfa9be12ea18cc12f10ba0852017c0830a02046453f8a8506321b642aa8019005d0e560298083072a42949534395859e014c041857101c20c04182849b04ae12ec221841107be04fc6278bf107a20c4403091ef05261dac8cf839487bf0c14029849b010615c4953830104ae12ec097859f0c1216846a6826d26920f441ef806089770f3c136449b8602014c04180e10ae234441bd9047059e111620887ba86f7238c885813e864f2adc53d801f15310b3e02980830ae2038433686690e16340214bc3db2645095e5378a7f003e2a12118c6a30b4207246c887271b1907ce30a83d10106168423788972b6a182483441d987ea167c98b85a11f4a4f420e5c6e91a3a364436c9130833f347491d8f5a807300e4312419d983a06740de81cb1a45067662081c11845066600f8b60805f353c6618ca1005e08c20aacc431b82129c6d1414d8bb6446c3d0412390465512079c7e90aa6100c34d40c9829a193202ac5c30b5a007c2e4405389fa0c0418280530c1a186430b88230dd2074c3d683f500aa185c30c860d0232063c0ec800101921ec42e483bb01e5032638c8cab0c2e18643068ec52236149475c859f0936495c39787e727f2403a02ac5530c8e1c5c38c84731d8a446c75c405380a605c40e9863524fa014c0b881d300aa07740b78169100a032409183050602025c71283250a0e1ba42a586dd0282280c5d241418e0e1a02091c05302e20c0418280c9012e2ccc5658b3116222c6c32181f313e90326029805502e20c141b1405580a605c40e9863502de13f4180830503ea05dc02a8097211a160c0cc819d033e152c2b8857304c61ba44d88c4f10de03245668b37243622ba064c5ab0dd205c405e809189ee3e6202ac05302e20c04182805480bf2e7c5ac814115f101560e986350cba15c42b981330dd20154283865d0a96017c5a28b5b16221d4414b405f8dda2cc45bc8afb0db20ed407d8ce680a713f40fb84fd03de017c31a830503a61eb41e181230c7218a402984fd0602032460980ff02664374048846302aa13bc245825721d21e8212bcdcb1bc21c9c6f34155a132429c4e640918b6602447e084f08193017c31a81d3078618e4029815506020c14064412380be18d40e9831d0c72014c0aa84fd03760c0418280d703ee07bc12b83c3059d017e029815509fa06ec180830500be038406b81ef04ae338471281d3063a0b3a02fc053064e048c029883102aa13f4180830503a61cb40f783c306f6017cac185b10b0e032400a8c1301fe06e2064c1d3063a06ec12b82ce80bf0c140e987ad06021cb41e1883b07ea13f43aa91d30192017c12b813f10ee135403740c9802a007414981b9058a1fc45e880c886f7074c029872d09fa07bc1fa883102aa160c4ba85b103fa0a4c8e990eb0589032602380c8859f153c32282cf0c9a0c842a942cf8fce0cb2091c05325e616bc31680531c4a0c140e987ad0b66055427e872d03de1c6c8e983c3059e04cc60981230df621da167c879027d055627e84651102074c31a832680a7111425d805300ab128c32e405389fa111425d815501ba002c0068301060a045c09f8571059e014ca6d80550b5e1cf435440538016003408b813f0ae207bc0fb805308a616dc2d8854d1ea60dea2a6c19f07910dee647809706f6141c619854d166116de2c18593191e1ba42c4c37f0e650b3e005800d022e07bc0fb800f07ea08e41e186e90372098c90e85830ace159416290eb17be2f845e98bcd17620b3c839456587da162225dc635088905560aa8445860a066e37484ba82ab4a9c94084fd064a1ba40998139254e07bc182862d0c5e05542c28583182647e40118257033601e42b283f50889159627e81ef02aa0c9409c81330c5a304c011819b03ee0c141e4444583ee0e5caac8565058a0f7c2d280bd18662ce45668b2f088a2c9a2b2c2a111e22f4405e930f186600c459c8761164d14fe314865c8a5f273c9674035806a20ea27ec4fd02760c92283cb9f13962be45ac814d165d13f605486e901520c1425dc7ad10463782244c29301ae032427e8c02813b02740518137026226cc28341af8c6a441c7cc949d0ce61da4446939f035e017221dc3e505220a54aa587a487af2ecc1ef8c8a87a71eac7ec4399976a16da1c7c0ff22710d66098913885b744e407f841705f205f2165c3d705960b5a13dc84310a2403a0c7c18f04f6105ca3d82db03a627042e642dba44209ec29f8aac834b155448c418f84f6001c20b91391fbe4e1407f818f0a0e173416d83c703490b6e0e988d71fbe063c89c80ff0a0e19e44c18f0f24421a5405e80510096051c2ba851d08cd09ee003913901fe3f7c0c7850711ae185c19284a30dd254fc13d8e51096a394a13dc49f0942398a003c2db000e008489c80e704f60e3c4c18ba10c820ce45cf88b7110a3b9c1ac438f85b6008413d838f22720e642b892a71566001c38c80ff082e4e147ef83d3034221ac37e8489165d0f4e5d085f11716408c0ef8761257e40343a488cf16ed0e6616d88c3071f0b6c010827b000e1c645cf832f8aa23f2213dc2db24420cbc13d913901fe3f7c010838f0106260c02f8097064a22e42518bfc871f0cbc13d82db000e0fec7ef81772272039c0108571254e0c9484685f11556) (ReplayFast.packedGroup 6 0x43fc6884133894a0c041828e250266066600380948267152c36984a51c4a0664180940b060a071487481c7000e04ca0e3ccbb0a060aac622827d1aa90716070837b02550666180940b00560c1409a80192216066404a812b026704e4283412b8056014c182918d1ffa0a84156826304d902565978b13003e2b32043c053060a04d414f82ab20b62fdc1314057800600ac6d38e2500560c041828087012a30ec02b8b2f16260fec3938f34812b0c04a05854b026a04bc00c819919a207148c693310a723672043c4b3093230ec8848d9c800700ac180800317b2369c6cf940b027604cc2b8857309463fcc61d8cd11b46015c04384b5149a3684485911b0baa194c97d8372810f072c0e2405797b209f413f82771a9636240438d60800700ac18081c72816015c04a848d00060aec6e040958602502c04a8ff31b81025600184ad092630fc8848dae80070c04a058119025632dc1bd80371aca0664996885f10ca1f6c3ea80d5000602e466a812f187e09dc04a41998a0243a4049412b823204d4155812b187e353c66a827d19a504e60cc8b0080af0c040e391e92816046409d8139026615c42b984a31fe6015c0e481cd0db62cda0e6c1c70ae215cc2518301281647a409d8ff3023204e4099805703921b6c0e5c8af06422b320e4c4ad12ca12a45d8911b0d923104add86f5004d015e7f98c431972336402b84ab12ca07246e640579fe6310c02b81c50a1237641568bff122e30cc40b41c98c12446a0e3c3010232371409d8139026615c42b984a3188e32f466d81c7095a1ba46ed41c780ae07142848de3055a355c40b826f04fa35b49948dda838b2d8407d8b00835f071413e8dda809f04ec6e28119026a04bc65e8cdb006e141405c80d50fb6217c47d8ddb22ce073a015c02b009e41220cfc6270cb900ae30a802a830b0a7c1314067853a098a015c185009e00ac0178053060a06bc09a812f008a167c8928635211a168403383cf07a205d4156829d1f4a14c4318826280cf1ba42d08045016201c42cf806707ea4a6c0e383bf039a067c6c88d8b093244c20e3c1cb037f0ef44eb40678dd20114058807129b6225c6a681bf1b1a36446c58d5f038e347424c8067102906fe374826c835f06140178053060a18d42d0859f0b1a06bc7d281bf079e05d41e841bfaace225cada41af8b1a1684027908d0c6a0614015802f00a60c0418280e108d204fc37488ad0c66267c9f984fb267206bc1e795b5183e0ef41df8ee3165e2ccc0bd86d91a7906be2088237138a22d20c2c04f005600bc0298301060a21742d086150dd242340d99069030a167c7d2846f02ea0f4444b8230830b038464f813e82eb0fd43bc404f805600bc0298305027215c42b9804f0cb205d4304906903b2227a0bac04f0ae615c42cf86530cb204e409d802b005e014c18285a11f4a16340ba82b10d4607cc1a8835306220f3a0bac1bf0aca59341e8404f8ae215cc7d28139027600bc0298185033a013c900859508de18d43358565058a0f841fa863302ea007427f41858ae215cc09c813b005600bc0298301030a11bc353940b0c6a23c47d281af03923bb40d941c9836e0a5c79041af8b2a41542b2964c830b002c027906920d606dc1bf81af25ed00ae02981f9005604e409985710ae63bbc10a8fa5052e103c478863512e618240a5c58321d500ae0a5802b030a07e40298305071e0f3c1e8842d081e0fd4188804f28c20d4c27f85a4829744e41828053005e04bc8248103071e00ac0c281f90602168430a86350c12167c2c686e911ae559c3308633112e13fc4f386730de2099c0e48c4f02960584108402b88d203849538319027e03fc02983050056126c1e7402b80a64a9c2d080e106324ccc8528185005e0c0418281df23d21e6c1bd8c4f04ae225c3ac802b12d9095e2cf83508057225c30a816100562c720efcfdf082e18dc07092a7063204fc0819333214a0614017805306020c149cf90470ffe122c1358237189e077c4e8851503924d0444b82110c2a05840a5cb21163a3a14391814a842334343908d0e830b07e4155829d05520144a6d86350cba0c6409f80ff042100be029808301c218dc2b8802f055a0a741549101254e4634298805129b618c40c28319027e084608184172171061602980830c6e15c401782ad211a03842988631053a0c1413183050602014c04185710c6e038401782ad0a620c9c12b918d254e429431894db053a0184688818509b63d6a0c2c30500a60ab4041918d01c20c04a6d829d0a6218c40308d1104220aa42cf85a1069e0f8c36795d7039a35640c295c2842335ac6ec82751b2500be0298083254e00bc30a86e8805f0c14029808301c215c40178ffd231a0a841088263879e01841e84211860a014c04185710c6e0384017852d06024a9c27d918d0422095c15882a11ffa0b3c1318265008209ec0ba8615002e436a13dc30100c20b2a132c0830ae218dc29682570c5a09ec13291510597344413642658eb213dc221826504d909ee4fd808284c704fc99c8c4e8423014c0418571005e4a9c1678fdf082e00646638615000e56f40d2402f80a6020c2b880e106020c141ca92a7214a0c6409f80e701fe040c7ef8177005e183c230842d04c60f3c6278a7f150a2a2c54183fb0e321d841d2827b05960d9a017c053010615c40708395254e))) (q (ReplayFast.packedGroup 6 0xbd208ec6db01ff1d441da887481b7535c3f2406f881a49da033c3f505820d6c15e40418002528c016c04100ce1c64037802d065e1662016d2212816019c0208719227203fc15d802d01b6063c00388d7104617ac302855502061bf417c85e50c3a26ba081c1d10f2d036e20493851fbe15bc052846101b613c42ee8448805b44e47ef8013034e08ac33c85bb0bca17ac3b085fd075600b495f40db801e036a037c40900de024a06dc0a50a8d024e00089c080df01049cf875b00ce3f7c0bb839706fe16ec1ff808701264ac43cb85990dfa01ba049d39f1fbe0dfc89c80ff1ec205dc020875b072e019c2dd83ff010e10cc0fc8409270a0f74144871901ce23ba043c5bb0b9621a47a38f30808344e47ef92210812024c0e9804101920fcc16d84350bee036c9cf837506fe0f3434a818f015226f404340db8812024c0e98fdf22720324020922128160aec043823f008655d2064cf8b11c61ea2020c09303a644e407f8409270a3f7c91081f907e6176421a8665261203240d081a706fe0dc411387a9282e026c3db8bd109ee0d6402280412221032691083cd031e083445c40938812000404986db261235f2049d2210d2e000416d86952881021e000844b0f6d01be7ef840907e2000421a938505b63edc48a9599068a12e2033d2210812013403786d3198e1a6416d83f300ce1a541e0843480df48842e49221009a1b6c03786e71db6019a037d221009a44e407f8409270a3f7c0fc83f3086a0e5c03383dd00de21ec2ac80930f2e154427a857506b223cc47a868f2016233422987290e1e4e7c3ad848b0f7a1e32033c409009a0fcc21a8397244222942ec8f310ea2019c2ab88f31162402c9d3879e80df0384204804d07e610d403783592ae901be204804d122a0f049c2814700de021c00392130aaa0ca2037d221227203fc03388a5081201340fc938507ba17241f98435072e24543cf806f0db63f7c0bb943901020d640948093019207543fc8ee70f2e1e5437e874905b6278425c40c98bfa18142ab860b09a5024e43d85590aa20ca41528ebc810f488489c80ff00ce2294204804d03f24e141ee85c907e610d41cb89150f3e01bc36d875d28723f7c0ac9575014a08ac2ab80db0ec217f43a4878d0972237c43d939480df1024663869503c60b1a033d221081201341f98435072e1d7489c80ff1fbe0c2c93681610f3e4b940c78679015207942fb874680b717f4285405795662a5400f8a7680a7502c8f493310d9220cc298404f809e38dc1378e0e809f09f413b8df8807b00e424c8ca28073000c01a84af092e326201ac4b309621ac2014c0290aa500be38c87b080531ec43ae80198c8a1cda001cc95274612d424f8ea8800300a400081f90006074c1fa8301060a341c89c841701ce03fc0818039003217247e983fb0e32213479a88350dfa4f7416b4029800207e400181d306020c142d69139082e03fc081803900310006001805306020c1408c80290a02038402a80010d0a193c2a9869b10221c6407d8fd50516202c407882f1072080c10082d502be056c122821a8003000402a802f0fca1ec41dc8fd30e323cdc792884f10a61bf43a4882f119a08040ac94a908ba1b5c2aa8dd2805f407c426884f1dbe088c015c6451a8900a6041802900560ee42e185c906421662015c0010836213c773802f00561ec2017d2b1003e1562014c0290b5900ae3e986b88053193c2a980c90d35006600c8d0709461eb47ee940b06f60aec03740038006389437440039c4a00f401a83050602014c017802b00061c3c02b8029077e016a014c05700ce00f409a8035009e0c141808053005e00ac0018507077200a2033c03d026a00d4180802b00061c3c823918d02561c2c2229396805304e404982a10052098c6c687251b21016e03383d1079e0c44a4e8411088643243d483eb0ed6098c31291ef05421ab202bc03d026a00d402783050602014c017802b0006025402b808700b60ef404982a117a2121c1f582630239021e01e8135006a0c14029802f005646347fe82a104c60ef4033cd8d1b2212946c440578e322c4201ec0030e1e0c14180802b006a015c0278e25007a025202bc05306020c1402b80871a2204fc208835d0f5100f636c8154806b013c182830100a600bc01580030e1e04ec2b885730dd200d401e8a4d0c0a070c32c85db0f41016e5988b15003e2b3a01ec1cb166d00d602b80352472416a01ac057053a0aa403385a9006a00f420883870f5100f61df803d0cb2016a033c3d10cca098c1a188ac80af30cc7ad82ad053a0f441e782630476526c222404f894607e4182830100a600ac001870f2272105c00c8fdf273e01cc135848b1c4a1ba40d2819918661b3c14e8dfb07a100de37481a4800700ac017805306020c14001804f038e015c0e480371bb6019c34f8d57035e311c099812f2525019e5f28cc707ca098c4b540378a96014c18083050232502c15d8be1038a43a46ec8503010e0dec65c80372b7e217c3ed80d5017233640978c3300ce3d6a0e4cda71b46502c15d41c7891a071c6d38d131b45071e24684a7091e04cca0581c71fe6310a0e3cff3221236ca099cddb188e459c6db4057860a0c040e4404f800600bc180830500ae1294099804f038e07267128198838f2f942a58301188e222c0d7827f1aae3654155829d0552) (q (ReplayFast.packedGroup 6 0x32c06b80e1025a05142ba818d2a0246b490c91c7099216cc00481dd00fd06360af87b724fe06344f48558831b1c647038c7904fa39b20afc9e90b3104b607080d70002045c00b812d057e2f548fe412d81ae045c03b812d233e4b1c07080dd072e0004153815f281606340d5869d0c3213a20d5d2c7000213bc3db861302d106363748e5b0aaa06c20afc15f2a0241340c6957b0bda1e420afc3970356426437482bb1302057c0b48c7b0eea186470141698b76172443485c32572179207ec001057a051c09e82c105264b1c08b807701fa2f1c2b7851d0dd21e44306885881fb0b043858c170d4615d430c84ec81f300e401688b100020fcc07c813d1a2a08fc5d78d15051203f42dd88690b96170c798840119ed03f61ea91e32ae903e601c88b100d210a400083f301ba035c151823f0cda19a4a0587a90ee225d407c831b2c4903e640f828c807300b40348429116200041f98291007205a407e82c301ba08fc33493eb0f365414000829101ba08fc33493eb01ae536c0e581fb002e0264a068153025a41ec28680f9034a1b5c270874312be1cc20e5c001052208fc33493eb0dde27c207ec00107e60ae493786a517aa051c00780990636542c33d80fc82d30a4400082bd057e03848ff8bd117aa4fac81990e913e21a8c0b485b3002e186430690890f2100e614888b1000200e20d5d57b031a11bc42c418d8c3206c423781a480d3060c9aa805b831a01a40d5805b0fae102c3d2875b0fb215aca6f83a9048638d41d78c6680d306340e583f103560b2403441cb8356063431d875108161e942b5875b1e62485439a405b80b606ac7ec405b851e063402d8689039618ec0e987d926f2202c4178ee70f2e1bf410180cb039e19f43eb41cb851e06340d5805b0d12257c3ec94d71e62156c4768edf078a3f540e541d3831a06ac22f418d8356016c344878b031a074c14783fd1b363f344d6855b0fb20f0ca87863a83a706ac7ec87d90f16016c34483fd031a543c3228737065906ae3d681ab0fb2074c0ea863a83a7074c02681ab1db61f620eac31d29ae1d442ad83c50ad60ed436d887483a7016c34481d3048218ea0e9c1ab0fb20c441e083f100b61a2492f81cd90163f520d5c05b0d1206ac16483570816073431d895f29ae0e7c3a88f31051e156c47688f311ee160c3069223107e3b5c2918289256e080c11780cb07e60af421981d2839b016c34481ab039a016c34481ab040205640e788f31052102c16483570ad625f41d486db04860a04142822f010207441a88e2d0eae331a0e8c40b08661dba0e7c20102b2080c06583f10f2a1e5c3a486fd0ad60ea436d82431faa203c4158281045e4f420d5c7d7080e01341ab805b0d1206ac0e7863b12be3cc414788f7047a18342c18ed707e60a449f58567040629a406583b0839f113c3eb41ab80b61a242ad94d70c760fc402687d71de60426405942880d31f5c026922880b700dc02d818d2941016e01b8069079e0f242b587d9031a1e2c084884d13060a3c3b0913901ce3f7c0ee8177082e0e6ca3d81f9112250243eb82e50bee2414294846514ca16cc72e834100b504263c584230fb101a601b8fdf06fe3a3a02dc755066900de0d581cf0ab610247ef9139035e016c1648109020e01342b587d920620efc03487830c7200dc4e8828f1f6e247c3b085fd0e924afa034c9e9019601a201bc1af0c16192446b85290af602d401b405b8fae06ac0e7855b081207e47ef913902ee07441e087d90ad61b6c02d828f27761c6419780c5186a1e0a0e8c1ab07e207e40e8942b0fb107460d781cf0ab606ac0e8939f04d610240ea87d683a310243eb81d10fb250e40eac3ab03a715ac121856283a30fc421c879b0d9506ae0e7855b0c7605841db8f310ea223cc943900b1fbe1f640d5828f0bfa0d7c2b541cf9e1e1f649b3828f0812073c31d83c71fc2013416494390b3a15aa0e7c7611e621d44479900b0e6a15aa0e6d45f0ff9072e026843c839306ec6678cd719a233640f386071989047e3118415289e254400080d907ea538c1d880cb13d203640e381990522000420a83f50c46513c4a88489038a01bca7183b101960bcc03c82150392072c5c6864504061ff476f8fd726f2020c5d28611023e24220e5c00107ea215477994588393071c0cc8623082a513c4a8829100020bcc06c83f50912071403c821500de538c1d880cb290a07245798afb10aa0e8482741c981b20fd400084150c46513c4a894e30762032c4f441c78c461054a2789510522000417980d907ea12240e28079042a01bca7183b10196071c0e489e90b321934325874c838f113c04181c7039327a435c41c78c8a071c4f4874c838f3f5c187880a838b2f541ee41c3933210720d7cfdf00e644e20d3d4790b85068607680ef0f61031e06383ee82173b7c4268a22820f041c0fc895d1fbd041e0b2810b020e4bbc2248f0f1fbe109c7ef81770ab600441ab82c9031a3a3c3ad838906fe17f46af8d8b1b1e200495f84770d7a11cc30e874f04b2119422c8d88807b103c12682170342262201cd4b3014604a45f14035a11e4c2a001c003007200d401e8c9683331eac0aa415f9bca39d43918e6082ab487c09fc407060604ac1a341358db21b6c58e41339cd61c8c736412ba4c63464181840d085e0a440378bd501323efc87f8317104e) (ReplayFast.packedGroup 6 0x464a36884f10a621444178ee7119a402c10182010f2e1e5406581590dfa1d242ae8eed1e1600440b1870f0ec2371c96885f10e2a4a5a086c0d5023202ec0868011203e213476f937902c5043680f818d0031035605d80d5109e3ccc05d810d2606047c78d811f072e006420c80970c224b541dd82d10491035605d80d5023e056c0ea83fd03d9075605d8ee7023e056c958801916fe15c4192889303aa2a820f6d4f701ed056e77392b1105e00645808ae70ae248f41928a7681ab244c50f883d0c8a0ff41a5938881770b240fc922102b607b45248f2727d203fc18483f92b5a21344278847105e3b9c101820125621e5c01980bb0dfe53d406a41ed9e82213cad680ff1e1e535c506415b83f23d0c0ad8f271e1e2a84a72935b16fe213c4178ee7040608043cb87950196056437e874929520a6423482ec82b73d0c00c8413244203fc1fc83a52b5a5874426884102b64b941728217002205dc3b0836700620c249e993e9209a0d945bf415b9e8603fc1fc83a52b5a213c773882f109a2244420922102b607960f2801083c70a440f141e5912600620f1d3e9062a2fa20adc2910ec2056c9f481e306123d440418a090f2d056e3b08aa11352080c10087970f2a19040bf815b0bfa033c06686ff0e061d2c63585d083c7104ca2793e9276e14da0efc1bb01fe06cc8988f10839b1d4455040198832077c0008019039a134c12386d707fa543c27083f529721f9c40c41cd803200041fd81e307ea073407f83a5209e4cdc79b80cb0dae1bf4161945317fa26220f1c3fb2a1e13820e6c01907860fd445e831124be073436b40198bde001c36b81e3003227247ec40198bde03fc00380190dad078ea0f873083bf059429441d98c6e102419185a10cfa504429941d5a83e2e020e9c00714b5073e63485c1184d072e0ce808283573f340d541b19dee28f20d5c7c1160106861d982df049a25ca0cbc7ab08bd061e1eb83ce807b0fd420b81af1fbe00f47e381b5289e4eea015c3fd109a213c76f802a82c703fc0b1801f0832061c04b8001078652e405c8b6305d223020c3c0ff02c605a600880b98c860ff4a468421109a213c76f8223105e082c1018187017203b43e84163803e058c7a18ae682c70f0c18883f524be213c7e9842115b60fdca5c82dd0109007e00f8a7702c6213c42988cd105e043450f816915b6037c5664169943e29dc56680b501122ec4793923d15cd058e9b68acc821b000456686e92881007e00f80110c86507c7978a0c803f046400f89391576190c0008bd5105a2a547938f291541007e1fe9523077a3f345c0800117aa3c9c00f8b6281ff04340b18b8b02d22bc407f8aab032e2e547e683b9164d065e3a18163171604340b48af101fe2aac8119303031b224c4274169800e04320b1c10d24821d0a08ec6370ae24aea086ca53021a05a408e8b8b0e861eac0b18a5316a210dc5784169823a2e2c8ba874282c704745c58743113a0fcc0aec40903f218dc3d5947f1141047608e8743113a185c20c95c31556294c59380b5079e5292096c60911390476529810da9ca2e4a07fc74301fe0ce45c940ff87fa03fca478a5281ff04641fe832116a2047c5b792d501ed03f6adc846e81d71a9c10f85a509f211ba074c0db1e86154a06dd4d700121e7a043c0db0d6501a60048069009b01342e5811d114901a602694d70f3e04742f5400981d603a404380fd0012016c03480ff021a1b6c6be950113c9047601a9440821b0fcc3598753021a53ac452410d8ea60fcc0b440ff80b6013421982ff023a1acc12f875281d703a404380fd00120f14096815d293a0044086804d00b603ac36986e92a0203fc35994e5288618f4405882f040205649d540eb80b640a41da86b301d61b6c0898cd8821b016c0b1810d0db60ed4722410d80b61acc45294e501d61b6ca21863d19c6202c086882f279e49bc100820329b646440ac80cb2951058ea8083690d662294a7294430c7a202c77393cf0f2e536ca81838d2bf10576004808701d21014096805b02260684a058cc70db63362096c0870012016c03483c5080a03a407e83f305fe0a4401a812d0e3a1e6c0ae82d329a615e42ae87c282bb1c7414882ff07e62f5440d82530d4a1a84125855d1c8504b62028220806b0bfc1f995051aa21a6401a40e99e1e03a417f80fd001210241f9819681d31024043806907e6455421a913907360bc40e8408781d2021c034840b01fa0024096822103da1c743cd82d281d3021c2e181b10012016c07e81ab0022063432194e50f3215643a88f31289623b447988f511ee058c0ae8edf10e6402c4668ed70406220c06684d30db215a42fc8787039e0824074811b0f5e072c25e41cf8ad2061c2e387af096e072e42d8f6f08b506ae9a981aa836303f42e541ab810e03f4004812c831b1c1479841699e7a157438c8811019648fc775412d80b6172c2e192830b75021e034840b01fa00249b38f0f22723f7c00885cb0b7603240bb8761073e00c4043879b07fe4c2c2e440fd801203e60b3805a81bf1c641a6407f8622101406f4009800241bc00480398816024a016c001028e051406b9338801322c41cb802d007200240f381eb03c202a407c807f29b610fc2d940f992a605a203fc00901521ba44588039272e00048014009807200b40348429116200041f980f901fa))))) (q (q (q (ReplayFast.packedGroup 6 0x59c0dd811929ca18f406c882f1dce080c10087970f2a032c0ac86fd0e9211e4a5487930c92247a06cc1670fc2221406c860302ce539431e81190aba03bc38c86412a2225244908eea81b3059ca72863d14d2001c0778962819f059c0b282c9009903360b393b301da203c3f1855d28d2172a05dc0bb077e0eec1d48aa8817706fc62940b393f227f2047c08f000d000e2778003000d021627581a5000d017e05e80068067174430f85ce803f181400340198c7220bc7738f3f04061e5c3168d52800f0064003864700662e8402f808515f202cc559801f1fb203fc4498108803f006400380b31566191c02f8033174218240428af90b06535c4498b771016007c46886451faa3f5c5ac80ff0ca21db4242401f8032001c0598ab30c8e017c52d80331742182431a94d716ee160c00f859b28b6212c06581590002019a059c007003200cc5d085830c8e182431a8325113a152c5cf84f50e0e1a3c918884a80bf001c00c94e5173e001c00c8647006604b45d040338066539400c800714b6017c0e98af880bf006400380330a0208140598ab302f6017c00c800701662acca6b811f16ed02ce00c80070c8200cc27a86470e0e4ac42a8868f109623b42298159109218d430b8f82810b006400381d280af513c04240338066006400386470c2e00640038b9f113a191a019c019000e2e7c019880b101a402c00c80071566001c00c882f0406032c10081591dce1e5c37e87950e9217f491e8b770c8e18dc1fa8b2f0dd20efc36d878d0eb61d8407f8411253605d482f87150a6218c48d18d7c806700640038b9f156616e4019811926022be4a6b8b77007a11ac0b980e3047202ca019c0070032296c5cf81d315f2535ca008b7701b22d62003c057019e001c09681232119001e02b8635019e0cecad58409019a02ec086889d04020564003803307e204d4a0881a10f564bc209ac40903f2163c6c240338272001c05d8aa114921ba458e8135006504e6066820100ae043444e85f1017605843a88f3111e6402c1af8a86821b015c09c80ce800f001c067c13f019a48f408680cf00ae05745248199168e04741908b7e82bb015c3d5810d00ae05742f88609170204fc067817b021a4c0440687fb18c62c720aec10d019a4cfc5bf81190402056405d813f019e015c076946b02ba160c1b78eec82bb2e040bd85fd19de07a46a1413f8176015c0868aa128d61d6c0e68f3111e6402c39a8a86821b043422f87ab00ad043602b810d0f5603fc06780bb243a081c008410d8f56055491740cf819a015c05d8a77247a2b9c3d580cf02aa117c91740cf80ae02ec53b80cd247a2b9c100815928d63ec4363840b07e2080c0658a1f267e2c04067831107821d9c95991ef159a02d41df80891771033ea358fb10d8e1eac05d8a770c6a0fc406787550eca1d044ab81b30b6a16c491995c7115a146a067ca1f017618d484087091dda18242f980ad0cfa1ecc07581130599033602b87ab00ae487408680cf019a2b9c1f8805728d63ec4363840b08762fac48e40cf80ae18d4330880711f21e540ae874f0e961e5c02b946b0eb63ec406787fd11223b7c05d86451fae03fc3b38163027e094c2bb801108d214042fe817b260224f42e8891308aa11d437f886282c7033c3fe8edf0c8a3f5c07f8fd5019a117c5a3415da43a015a086c7fd00ae043409cc7ab12ae048e0038576821b3ec4387946b0eb60cec07395ab02ee18dc44e811d257617c42ef854b256a0042067c0cd100e23e402b80bb01062a841f880cf113a001c3ca87970e921bf40ec89a102b9033e02b87ab017629dc05d87fd1dbe033c50680cd1542015c0868abb07a6506c07f410d80ae3ec405d80cf141a4de4a2180ff152a26ec1e082e705c21ba454380b50731033e02b80bb02aa3f5454a40cd900e23e47984057819a14a40008056819b02ec2f7811929ae0eb205dc28302461eac00440579046274a019c0b50112310a00fc0190e0e2e7a00cc033000e02ec00c92b111f2215c7e981ff15b5006600c8033000e02ec09c4019803200cc2b880070176106406683fb0842213c000832500ae224c00f9023079e35ca066c033000e02ec56d898f02320256015901e806704341fd8421109e006444980bb012a10640198057003e0f3c0ef4033817604341fd842110a623344278ee70f2a20bc10180cb040205643cb86fd003203343a48033109a088c06781f90dfe1bf434687490e964384343854b0e2a44548438fdd2762199c38786f728a21efc785872f1ffe1dfc3c08e131d1a39a41548378819f105c0fc86372952146ca9e40cd821a0fec05d8421109e3b9c3ca8749105e08040ac8f31012a1f0400c841901062dfc1de889300220c1c0d5818705d1025608683fb0842213c41787c11dce213442088350032058c04a84171e1e4b9444e82171dde03fc0088a6302ee039c1d2876104061e543cb874b0e260d9c1b680cd019e1a341864095821a0fec210884f012a02e40f24095821a0fec05d842110a6233420c8a1f01be02520b1c6170031043605d8a3d1e0602ec51e8019021a2a547878f132922228c5b0415b8cb2361a086c0bb021a2b6c9ad884f1dce20bc0dd8419040248f43ca8159168e1d241eb83a6821b02ec0d840d583f2182461a81a3035217cc3e440bb81760434566810d0176006406a94e51602) (q (ReplayFast.packedGroup 6 0x60c01b429b8b7e36fa13fc63703f2105c9998fdd210e1b1ca98863321361634a18853284ab020c31b86610ada0adc04186370cbe09542ed86611b7a2fac13f8299819a004213fc5d70c66143c05a827e852f133c2668c4e851b35ec2de8d76850f54eca6740198032202a142ccab04be324a140c25f187509fe374819a84fb1ba4145421f80ba4aaa0f5c0312c361df43bd8dcc831f03040c741e79b8209946cf419b833630ec62182231879079606681e481b7036c45241e182ba03346d9419b8336368c1138db2833709041328d9c831f144c27f418b8f5a382a0b4d0c927e605120aac16500b5052608f805a827710640b24131934e063a085c3491f3103f62b6866080af103402b40bf89da0a2a032d13b10fe1b1c10f405d8216017403287ab0b45019602e810b03c207ac0328fb12086195481386270bd1019602e810b03d6019431b865480cb042c02e8065017e0f148408fb10f5605548f440bf821651ac02e406580ba042c3d581eb24a2042a02ec10b03c207ac0f380bf00ba0854098819b28b9017605f813b01fa042c0f081eb03ce0e5c0dd808102ba2f846818dcd1a4a01741228ad115fa0524a36885310a235f4415900b03aa0a1c14282c900ca062c03281490fe61fdc3f5882523c21e241b086ba817f0284054810b03c207ac0f3827d0152042c0f081eb002202fc0e684cb209102fe0f5827f220609ec05080a7021607840f5816927a651441e4867f0e1a168c3cd879d017e44cc46a427b83fa07ec19f40bf87ea0fbc9d2939103aa02fc1c241a794ae1e9a0b4c10b034e05a42d141a7821607ac26b904882d30f0c0f581e1027602a4008827503ce139c3cd8e092bd205a40d385bf1b9d069e69487211a4d05a66da87211b6d04ee08581e103d6079c37480a909a21374271819f0bd200440e690bb085503f60b486e9050205a408581eb03ce03f40cf92a504f503f607e816905024c540d3813702763e9416040fd82d207ac08580fd050215dc31b865f03c2432400881cd04ea143c28f8045223e584498a8469051a18cc80e83e1260d0a36234879b002218bc14683c30f3a0a5c19e8331234602648da9555041a26b4587429787ea4c1a146c3c926f61112140c28102d21ba2140c0fd02d207ac0d5d0c9051503f60b4810b03c207ac0f3820b035603f40d381c9980e45ba0d5c1eb03c2042c0b4828104161ba4145921125ba290404e816903d61ba414584871f1a01c488385b9040a0e5c7a58e3b03920c7c0d5428b851636cc6e682211b4506ae0ea91b5200606ac51340fd808a03f2145c28b0462097c6ce428b9b62088c6d042818c4e58244e7427f89961314268894282d302a413f8011021607ac0f38169017219fc3218a5d256223b438384f50aa24a442299497109105a608581eb0cfe02a413f80110c8602040b494e501da15747448125171a1f841e18ee71e622de20b4c0a902d209fe05080a9021607840f581e704fb18d4979916f098a067c2f4427b808a09de31a92808417067cb04820a84db18a432f41a7821607ac953405d80ba49820cdc1e703d607840858131042e104c39f82148263085c1f18215014604c43f8819f02ad042e13683c3078a066c05481eb03c2042c05081e726a600440d3876b0ece3dec13b84dd29b216ca13bc6db04eb21b469241a7839a459c7bd84f70e65042e02d85cb0b5a3f7c2e1810b034d066e13683c5033509b6004826c827f000409f426d84da016c054819a84db002408c826d04ea00241e442758232223a136c41900b6059c1e4426b8c8a0cb2003c4ab000d0996256800684bf12a4003408d811a001a12cc555000d095e2b48006849b129c003424b894a001a124c4b1000d091e2fd8006848b17e400342418942001a11ec49f000d08c624e8006845312640034227892a001a111c493000d08862488006843b123c003421b896a001a108c4b3000d083e2578006841b1b7c00341938c1a064a03fc3c100fd082e308852e812f106404b42078002119a010c021008107fe0008bd481bb037410741f38c2a067c47340eb802e33ca02ec63500ba160c77686cd0b5e3e6400580ea83db16cc89581f683cb15243108544812b1acc31f809480571fa420f884d044600aca9187e483bf1a6c30087390d0a191414d41d98d361934322855109ea4ac47c8854081d303a4452402980521e7a0ebd3a91fa50756000830683a71c1c59841938b060d2483c81930ced071e2e180090fca0efc36d80f9038e1ec40e986b70486087490c86e903aa38843838c9d0d7107566a8802f1c45074e1e089031c8907361148450839715bc2b6805a837f185c04141b785220fcc20383ee83631be431941ab81da03bc562408b8116001a0d2d619000d068e2898c348267396c0998e5b0e4a1c9c73841a1877a29720ccc0070db237820cac1f7036e020a05ec0070dd202f20c6c1ef0395061e28c84ff018a04f20b1d5e3000d057636c8006827f089c4b441398bfa0ef40eb4135803a005c08b412d832a13c400341238abe001a086cd7f1afa1c9c6bc41098b0e16d207fc04300e2432408480ff07ea02bc05892a72316122401141098cb21844b0640ff890e19a416c40e39f4a03662878c34819f001c54e8dac819b11cc003404d819a05940b3804d08060364359404d82ce0132066c167019a1acc06788a501b3) (ReplayFast.packedGroup 6 0x20a0e1c05b1d8e213c4498011038629541d1829c8387507c51081a1a9ae292c18881f9083206842088f27176628fc88283fb03850a762fe83f90ec224c436d8a308507016c20b81f925ca3bbc78782810c2e05c47ef81af064a004452a8a5d07ea0fe43b083a51e6e3c9482780310dfa1d2406593d30b66426451880c9260e45bc37591a32ae90a06141805a84ff012c0a341b1a8d61eac32a81b1216e34b213ec66f28d50976200938284a3047c128404da9ae013212ac0cd1d5d094603783c8849f392c4338e50849b1fa4a874221823e00d20d8c7ab2459065e0cb805a818f031c0d840ff847a08c41108c371afa44ac6ba409d890e19a4864813700e20004021823f016203fc8c5861104da0272125c3db246908a68549242844b30fc1138dae843b1d443f7421981aa19641454217800235fa0f3c15d1b99078e334812f002a3e620eccc0d042230420ebc1d903ae09341258c8483b339ec64082651d05075e63f82111cf907061268da2836f09640f2405f80be23c40aa41a797be2f640038102834b34c4617826f1a65060e37480d4830347e405e417da236490c3d4415582ba329c760823d1d6d031e0638632825f19ac23484fe824f069c3d2411d83ce30fa08bcc41046230f2081cc430502310207ac25d022d035606a80f51b4608746d940f5849608a46ce406f82aa01bc02080f51a72047c04b40f580823c3c000806f0f5a34e404b83c327820152037c0f5020618043a880411e1e000469c87ad1e621c5c12788f320160a4403785ad0e6a0d7c3ad82450b7a1e8c40e870f03b1040e08f804102061f7c38b80e10002049c3d680cd02023952081c0411e1e1a6c2a987df0e2e190c1e1864d01f613d40b883f52c3e1d243ca88ed1dbe3db442486d50e5a1714091854281f30574122878c80831fb401c87ad14d900e607c8001294500ce0668247006500be01c805a8053010408e81bb1042021c09781030d7229a412c80410002047c0e38029005e075c34d410380821c1c2a88103023e00ba097c0410db6170a08ec179023a06f40e080011af630dc2dd90cd288104760bc811d29ae1d4a08ec84b00021bf4383874d01c208043fe8edf231e3f543ae41098bee111c224403d8106041c83286e9020e020c31b803d0cba07e4084850f0b4a1bac08380830c6e00f432e81090a1e105c0fc8c350b4a27442c48fde8213041c041906511ae0a2c01ec1070106419446b9139021207e401e851b0cb23f7413f82eb016a393c72a822718f900f6083860900420424041906504b2235c89c8fdf007a18dc0fc811d010a11ac2c6863309f60f6421883cb02ba3a0a08ec083020e419405a4109807a041c20b8083042e4a9c71295bd270a042409792a7244204742b881f9010a163485581d5028d04be89c812f02a705746be41098c6e236472e8f5308ae21ac0a78108807b020c0838637082e00f49538e25270a0dac0a988d91cba115c4358f050211054e083803d1c4a057401e8107010638942b880ef84b2370206acdaf1b3e088c6e0403d81de07e404181070c6e00f406a84170cfe235c4e8827d0b4a169c1eb40ef83f2020c0838637007a18cc2c3858501aa105c30a858f0b2216349c28fdf2272235c4e880ef0cb2421c7ee827f06fe094c3b1825081df44440779136807b020c08380d502a600f20b9c25902ba37020a9c4f909f618b406a863708d605cc2da87570eaa252c12989470d0503560fc8609186a035495385f322660442083c1f90106010402d81650aba01a461a92ef0bea17ac02080830752054c30d87511e6223cc47a900b119a041a0a9c4fb082e50440be831f03c5041e36d87dc81fb010402d40ef91b22fb4042409980422804077815d04ae02643878a750e5e0abc469409981de026407e858081df1f9483280828133020c3f29065140200440ae825701de03f438780990e5d03f65008257002209143f292d1090a490c06688bb02ba22ca077ca01002229c412b8ecb0e3202664638f6d034900860348083023a01a401087ab2b560952034c5ff0c82008407e805b01f2186c04c80ef00d21f92077c40b0426041c07740998bea1d8402d840b07e6020c30d875106160e7c0c087e503f24afc93680ef0be209140ac9541013103f620583f30bfe000402087e501fa17d4410815312be186a0a9c0410fca100404180e1023e1e7c34987190daa202c4078ee710721e5c37e82c3051255f42f540fd80020fcc07e8edb0c3503f6095879f00821f9400087511e6223b44798edf20161b5421a8397044a17aa034c61b006f03f40344021804200dc2ff40fda9f24fda010c02101060474008402180421eac01bc29d006e03f40c181f9036e054c10c895d0369060e1f9829d006e03f420481f901de186c9dd894f123503be02d855d0f3e03bc38c8eeb0dfa19040418f3111da3db4a8884f30f9903f60bb87e501fa1e7c36a880b1dce3cc407c861a81fb06cc16486b500d100de0418041000215bc0d9812b193e5762010c29d010600840d980370306016c000812b193e1a4c6724037853a1a440414021804200dc31b80fc853b09140668177053a0a8414f87ab0c390a7e0108259053d0a8614e80cd23f206cc150812b193e1eac349861d19d50a8614e80cd23f209640f487ab0fca15ec674805a853f0e4c3d5857a853b03348fc8dbc806f))) (q (ReplayFast.packedGroup 6 0x11043cb401d802600240dd81d9003a0f2ca50402d802600240dd80fd006e021c02d80010dfa1c1c015805914d218e45ea80db1f561c6412c8190803b102c00e402b8026015400440298d92005600a8f98803b00240dd8013006e041c02d4013802600e200ac00100e2034a009c01d007600ac01b805b0002102c0148edb005e20ec00980cb0486057a009c029001206ec07e803700b6000476d906b003a0054016806700263e14036813c805b00dc02d800101fa102c0148edb005e00b400481bb20d6007400a803b0686474c2ba919f1c1204f2016c03b107600240dd80fd002a00dc02d8001006a342403681fb038a131c015803700b600042be82a7048600b201ac015005600dc02d8001028e051403981ff038a15f41539575005b081c01a4029806e016c0008edb0051007608a803700b6000476d80fd0076007401b805b001206ec00081b3038e00b401b805b00022f542e480fb1faa19144078a69186a1f1412c82b2803b007414a83e5007600dc02d806900fe0e2c1e091b704c21d9c11b870904765662034c03700b600a60048029070600240dd83331135007601b805b000203845ea83f5057a102c6fd8092802b0a4c1fa81fd001206ec00a8c6502cd005601783f5006e016c00a800d003a04fc0fe8293081637ea01dc037029100d601b821700b500b6015803700b60004a20400980d2045401680fd00121f9401a803b0806036a034c115072e00ba01dc115006e102c004802d0c363cc447a88cd00d2020c07e805b000200d406d806f0bea5274387803b0612038403a85eb05263c2c2a584c680eb0004b07403b806e002408a802d0c363cc4479883f11da1d44041805b0002211c01d832a80df00dc0048115005a186c79888f3107e23b43a8808300b6000491192b700770a2411783f301c20af201ac009022a01a42058037005a186c79888f3201620fc3a8808300b604ac2fa830b0b0600ec0ae821d0f1217c43ad8f3a805b002401b805b00023b6c2f586db023e17ac2fa802b006e016c00085170f3d0026004806f007200b407e87e9100600d412686b2806b00dc07b826a805b00e4401803700b61eb407e80010d361ce4300802d08021d44798830b255e23b4479884702b2210441f900b05123c3495b8717045e183416082bd07b61e943d3875b0ed21d9484d878904a621842b0815c805b00dc02d80cb01c200d2015c115005600dc02d802d04424862016c02b0d8a045401b805b0256468400083f301360454481803700b60004015802d0d8a1b8c095826701d6566ca1b80750d3a3f04a4e85b312de051203ac02b0d8a40cc8d08115006e016c0008744805b00b43748075006e016c095806e80eb0414016802b0d8a01d41e2942f108901d601b805b0f5a00ac8d08105005a06ec3628001234a50bc37190331a6e1a74739818b18fa3954727820704f222fc724837d1cf100b6004802b006e016c0168251243100b601b805b005600040168291082a047ca7890c3284e2c0c40180fd006e016c00080970d361ce438b81891a6900d64f4864c805b00dc02d802b2c061b1407e80011f1201e403a802d03ea04f426f80e10ae900ae015869f006a102c663403580561a7c01a81670f5a1044a634035820a00d2015c02b00de00d401b805b00561ba405283f3013e04fc09580011db603a407e8135236a1afc04d402b805600241f9803501fa00dc02d80010816024c37490cd079a1344052809f027e02542c593090bd2179c7c290bb228d025607e81b3226500ae01a8081020a03f401b805b00021fd49e7884f01e6047c0ef802b012903ce07e803700b60004079841f277221f42d64167806e016c00087ad0fda0f3c72441158f5a059a082c037020a016a02ad4d70c7900d601a81d1001203f401b805b0002170c37485eb29ae172c76d85bb00aa23b447b8edf1dae097410180e70229015601b805b256209cc2cc4035806a074407e8054806b00dc02d838103a2092435f827d04fe00d43d6427f8492379a13ec03700b61c1c10385990d3e09cc3724249806e016c6a88380840f00dc02d8707040e1662017c037005d00d6148803700b600041f9803526160afc11d82ba83a300dc02d800102ce1eb40e8824884e700042b780e1028d09266ae8d7304e630da121d00317aa15f20b3c03700b600046c34165801644a209dc001008a09fa083c3cd012503f601b80fc809b086c729403782ce01340b281070fca191409d831d006d041e0b3804d020d059e00481648277059c09d8601009a002430d420f83b60a1a0ecc3b707561d4a0e1c37f25ed06c610d820f18e5068663b8e590492398a0cbc21b000e3a920bcc285194905860b08179181e086c5de41798492083c5e0416183b22efa05cc1611442068452580b914ba016c966808307e2065c52a81790c6a06c205cc161144228c41dd81c301720a3a0e1c16114424c0c427889300b506860b08a2103423ca452e41a185020a0a0b0c16114aa4bbc14782431496070c041805b034229741db87510bfa09f20b0c2431496070c041839d06160584936424380b6068452e833b032e0fc452a8fb10f5648cc8ab82eb147e28c436d82431c82168c37441c383420a0452e41a18386295478781a101050a0ea6b80828387105c1fc8fdf02ee070c525952301064b940088f31287e22a20e1c1c30506) (q (ReplayFast.packedGroup 6 0x2bc5e8802d026e3992004c01d013e0274006912b001200e4000802e803b027c00e81a90415007604f86e9013e033a006c09f0dd201a4000813d0052003400e80be805301a404e809f000200540808f970ce6277c060401d8206003600e809f00020034334869d0d46005402a807302c9003600e8069000204f404e809f1a5611bc006800b17aa0584060802910ce1ba40aa416193be232c17d867302c201cc374816582ca39ca0b0d5831e0a01520aac09d003a029404f800100fe003c02ac16100aa0552014c0a51cbd00760348001027a027404f801d1f4a00a40bc82c0805302744f380a508da502c4a881fb21650076014809f0dd2007405f4179813a43a20b2ce6f0e4239da09bc01f007100a6034809f0051013609b823d009904de638823118ed042e5ef823117b50056034809f0029040e0348001013e00b4080801d80e60072060c0a51f550096081802504ca086c6d040698182027c374806900de042c09b809f02f2065c76182651d45030604f8195018201cc374810b026e027c6f081651899030609b810b013e02f40e3818f0ce619ac04e80c1013e232c241807b25ba3d5404f8137021605220cac1a9032a18bc0858137013e06d4039819b23a205320dac10b026e027c0008006803b36f400e82230482324a0d4c09f0dd106563198195021604dc04f86e9034d06563198073013e1ba460a809f02b905961328dac8217027404f8001118a3e94293866b014a063c085858d0c660f841f682be8217471c04f809d00022314335818f0cd204dc085415b9886373411e8db2821702940858bfb18ee398c11e815b1ca5042e0528453021631d45db823118e2056e7cc886700f642a483c410b814a086c1208bf9049e3944854810a80ab1c3c73287211ca608f463b4009813a027c06d8008803b32ac1138ea4801f01540078073003a056c5e886e9195a035200ec055001e56f40078073003a036c05a8daf187e0904ac4405582ca007402a800f00e634840ca8a5f030506561128c3f1b3e168467f81bd037d05963748055001e01cc0ad80d480ab01545e8848280ab00b4007c00f038501067318c750482394201dd0691ff500960b28102801f01cc37481d3001e15dc0008bd100122f5401d84830b060092003c0411c9a398c0038c76801f074c0398055035201540fc81d300e648044788195031a003c005857700022f44910803b213600942c194bf036906a637480bf17a20d542418f990352085202ac5770106074c37480730dfa00045e8803b00aa2f5401284830bc2042a0e9c0730dd2297c5e881c9890e0a2a0a4c10302ca086c132814882cb37340038da2822f045c10d82411b6105866ed8dd10436311a0adc13b11e1035e06b81651f39035e4338583014a058431981e308de34ac00580d6829f0294056414b92ea178c04b412f81f6160c2bb850f02b502be09780d300b6029407d8583180e4c340f9820f015d04be069805b039203ea072c04500e2131405740758c524b743cd807481bb4bec07240d7814a081c0b0800d1355025e03381fd0f95024e2a8855d0171018e2c181f280bf02940a5404b80024412004c05b017e3e9400481951a564804780866902aa016c0fa8195029e0004160824b01ba338404980970a42317c0e9400980b602fc7d280030002029410b806300be0554519846d009643a45e88fb50e1a04f45e386f307b60bd40048d1480c700040528fa50dfa0b0446280d70d4e04bc0ee80590b2a169c2b283e100c5077600086fd0582077467091470791085e051810482630914066820d1d5d00260988008804b0094004420b84320022032c0650011081e13b800883e744ec00441e58caa00220efc1f3001106fe0df800883b3082c00441d19ed200220e5c87f0011071e1368008838b1c44004419f833e00220e1d0490011067629f80088323168c004418ba4b600220c3c42b0011059e4ab800882bf4a9c004415b914e002200dc01b0011054e1b280088293242c00441479126002209fc67f001104d69528008825758840044123a8d6002208fd2f70011045691b8008820f3bb40044105a43e002207fd2cf001103f6966800881f7423400440f7a0ca0022079d051001103a6829800881c33dcc00440db8c2e0022069c611001102a63078008814b18d400440a38f56002204fc573001102762b88008813715b400440958cc60022043c661001101fe32f800880f3197400440758cb60022039c659001101be32b800880d3194c00440678c6e002202dc05b000235ea02dc00900b64a9c0008d770152000407f405b80124a9c05480a3064a00240009611026e121c5e8809d058101660f8805d03dd015600485710ae6000405f805f2402149c007819d032a04f483481c3264901060208e4b04ca31d2020c21b04be31ba01dc6f1030d00e601d80390002054a01dc009010600d495340398012020c95380378dd200d630a8008805f002400f815d02b63732016c609001100ae6c78d1d0b7e362a00ec257024602e2009c935001300740098009037603f401b805b008204ac06d802d010e00bc30194011016203c77387c5256200ac6e4854b0396225438c81e4805f535c004402d803a00dc02d800903760104095801301b603f401680871faa202c417923c805b007401b805b001206ec020812b0026036c07e86b3005a) (ReplayFast.packedGroup 6 0x2e00084cf098202a47bb8c5f000f0ab415580f280030004033805303c9000600b80010dd2002c7c68e3b000e007406d85db2b7a0e4405d81d700e614d200ec00b0dd2000471d8024800f000471d86e900160074921911b001e1214003401d800238ec374800b003a036c012401d800238ec374800b003a56f4012401d80020f4419e8331079e38ec374800b003a069c1778006803b0f4419883cf1f1a176c3e740018dd2002c7c68021005e036c2ed95bd00ae00040288233079e00740ea87b680031754ade80db1f1a000447583cf07a24bbc04b803f06aa01dc07a4057805e014e2ed8122805f002c3748021005200bc028c0af016900be00586e9025a019c0a4807e803b4d4c206801c800f075400340219f1a432492191f9001e00a4008809118ae015c2e0825f04363242005d0a70016005e0078028801701847c68067002e00843648095001600bc627805100a601c6219808680a7019c2988f8d189e2fc4883807b2236014c03a82e101b6098a028c0611f1e3e345f8911b00ce18cc8e8819e805f0aac680400ba20e002c88d80611f1a00bc0718bb523a602dc083402f8a3e441c03d80611f1a019c5f88c4f0a3600bc028930707ea33c41e4402180c23e34035802117e2146c62b8071248647e400880570436073c138825b18b501c67c6806117e20362028c43300fd0086035850f002e1aac028800f208e009c3668021186a0d248574021801e01840088071042e00840478247013d01c624281d480d7003c09a401780c2005c28e800f00e1005e00b813300d601847c68c5f239202c402891d3016e45dc0078235020e4fcc8fc80111836084c732824703de1602058c0611f1a1eda035cf8d00c21aac3db401788d2441c005801722363e34030806b115630d204ac6a3066d01c606781a080c301c407284c5008a016c058405580c206ec1e783d12882104418e86e9198e1a7c34e8d4700aa35d2030c0890376046404a83cf03aa0f442068291021602d4080912b09ca397466380611f821a7c317862b227e05d2085c29117620182080c1d503760f4414883cf00c21b6c5f0409588664dc42198089012a4cac6264095886602548668c4c81a700240c88576819f06c463a82111cad01be1468030808f076c023405b81b600a2020c04102de04ea02bcc57034a17046548e3f04de3852023c057003602bc02d80db00ae029c06980cf00ba1bac0f5804727a600548264047820a016c02b80db00ba029c06980cf0dd607c413d81eb0b5602bc39d85970f3600443b5810100de132c319802b04ea011c3c28dce8203015c06d910e819f138c8b4819f1a4217a4067801081a7016c049405780ae02bc8644057820a036c02d80d30aee02bc008810104ea082c085853b00ad040699580d381b6076437480d281ff019c03f405b81b6016a07ec0152a01034e8648162815b04d404940a180ce0792025c66d28c90106069806308d604ea00ac0fd01b6029400a804b008101a60c6805780ba07c2025c1710252040406d80a5031604ac07f858300c6462c4c6875708ca12fc01185e703fa017c17b4041825205c406d80a500f2015c0208f0103e205b46b980a122de01a4025404180ae05c40948101008202e404983c3015a1b6c0a040ad945623fc516405781b6029403c812902e20e5c78081f102da02848b784e300d202b4025c1d505ca015c41b404181b6029403c81290082104418883c31e0209ec271804b2bc902b60568d7a8083036c0528079025205c40208f0103e205b4050916f09c601a441b82e503aa5792056c7851af9010609480a501b601fc008817102020e5c02e81ef027a00c4245879b015a3e2c85087710f3a29945e8951f03aa0104172944f28fa06e209ec13d0ec25394594413d8eb605dc04986db0ec204dc212884d10a63b7c466872f0e1e4e7c3d4848507ee0754089883b26ee46d456b4137a9ca2e32094c12901b605c409b805d01dd04de0b880db03de1ba408e812908d604dc09dc14b032504de8fc8117822e056a094c6e902e2036c03181ab01b605c4031818103dd047606d80290aee0436052810381b601e2080c09b03bd03c6016814e81af04b406b8002810b1ba4042409f841a328a048cc570122086c0d2404f809e027a077c02903ee011495440eb81a603c206ac1c90049033e14d8dae815b161439d81ca813f1cac62a409d881206ca048cc2d1852097c6174085805a04b404d8063010a03ac0168115012202fa042c1150eaa160c01680a502d605c446885f30012026c05686e9017e01ac0d3863280d713e427d80270902008a034c0a502d6318202ad4671ebe46e2020c2fd03a900de4869138801f00dc016800f0082036c01a80b503360574621805500e6053202ac1c10239010601a815d008200d4374807301dd01060b380350082146c374815d17c1010600780350aed003e0078009006a0004020814303fe58ec02a8009030501060008bd5001e002401a805501b61ba4034804102760352034c009025258ec0424055801200d4000802d02d100fe0048001028a050c038803e801f00d40048167006e003c0048001021901365988b3d283e2b3a020c009000201aa01cc0090aed00be033850f045100a600481c2803b0f444e283ce802b002403c400d809a0102004c069013a027c000800d0012459c00a8101204e)))) (q (q (ReplayFast.packedGroup 6 0x164a9c87e080ff036c07f402d805a004203dc01b007d01de66b807319a9011e0308046809701043228776808f30fc0398c40808b05746f0815d1b9a01cc0b940278146064401040238dd205ca00bc0f7001e002e374801703cd000e0338079034630d403b85110f66002c0238002802f019c03c82450022005c00581170a3e143c61a804500962ec200bc0af002d001e08f8583014a001c23e802701ba008a000c1370001015602a8000802f005c0784077802e04ba03ac017013101c600b80c280db005c0f4406b811a0002034c08b0001018e3e3800080c3005c087405f802e253a02eca2f0001004600b801080b7005c0884059a7ce0002029d4e50001013e99f800080972f140004045802e4d1a021c12500010106076800080770344000403782360002019c089000100ae090800080531574000402585ca075200ec0170a9602b200cc0a70089003689c8417006e3b3c4ef400b817a3f1401240018016005c00080b911da4ac2005c0170002002c1478093002e000405c864109ea21242bf868f1112114c0ac800f03e5002e00b8001017213d4049868f1112114c0ac8042800f005c23d86c301e200a2002c7490255000e00b8052800303dc37480010006003c3994003802e003c07b800100060a3c001806700f2001c86480050a1e1694116806d0399001e0338079001a0a2c0058006801b019c03c817d004a0f9c003c593239d000e00b811f03260d240789107010a1ea41f3812e800300043b480f70dd2003c033807f0ffe11a406a400181ee000c374800f00ce490c002904b00fe01e400a879b0a1e411c2d280010015000e07b80070dd2000a003c0f72486045402b84690ffd000e03580f7001e019c03f879b208e001c08b8001802e003c000841901e20a3c00284690a3a0074222803b016600ac001951e800f005c00780f702a6001c00781168003006400680010066096400b93531416007c374815d1fb237340398dc0806729a4000402d82ba1ba4122817d04a900060078017001a28b4000804b0cea1b6c147802d01362492016c2450906095200cc00d002e00b41478a510ec2006450583ab02fe03dc019889901f100b6534802d0032005c505801f02ba202200cc01700ce006450e84170206260c777809b051e4fcc37481e08033005c52880190136013c04d815d015e036c02086e900b22f8429d8024809f005c14780cd01b610040c493771016013c2bf82450f69006600b8a510802036c07d828f031200649bb405780260082029c0f1010901460a4812c809f029479f4049805a017a022c03514c900fe10b803e808700b4031403f9662005c01f80a501b601242d7857f017216cc3a4879511da011400880430c8221242a588f5119a224406f8f0b16b61c3c29e84150f521d6c2e9817700d1010e00b80b9007e036c02485b30e921e5447b8ed70406032c47a87e3014a16bc3168c61008604740968081067e304c07380930249012605280db00f2005c021803f023a036c05c84d700923c3c2088afb166203b436d801519b201a40fb94db019206b2024c017008a00445c6804915f6257c00a8b788093005c0228011171a1d8408e846503f244e408282e50cf20054018879b16b603145bc85a50e321d446f44045802e00fc08e80b901b64d4c0a380fb00c62e3440584d701d6506c57d4043808600fc06d801501fa0f240f64043807e036c2088e5d1f8253cc371403f82b205c4a25875116f100be00b81128053005c2bb80d680431ba40cc401d808a4ef2009c0a90389002e009800b046209045df401398222f0411e8c0a8017302410d8bba800b003c145400380ba571a000c00b0dd20004002800f000602fc2878029041a004c00e8c35181608f4608401d805204c400840139782326461a8298801b003c050400b800a00040094005800a01ac004c009013602d2002c06701b6001404d8078800b0014005801529b5002e000800500b6036c37480bf0086001e02e804725510016086800501361ba2002c0db0002001400380030a3e02fa003c00500b6036c023813f043d001600d8001000a011c02e80db01de0a2a002c21701b6000c04d80bf0a3a001c02d930707c2001406d8003042e075417182e7017e1ea47c5853b03dd001e06d800c800b036c001809b017e147402d8217009e4c1c1fa800500b6085c62783630021001606d8c570462313c2df81ad03490006000809b000a130409a40058002001c0058005013603847fe8021033a1b4404d806701b6133c14b801d079e0f443db8f2703a9008600080070e1203ca00ec0710f6d002e36184c3206603ca003c001000e133409f40078002001c267813e800f001c00280010136019c09680a91eee313c5f880db0f6e01c40c24005800a001e00084c1027d001600080210016026c002847f000e04b402e804302be02aa003c66908f611fc00391c10d9a036c15c80e109f618b437e8bef02460f441e782390f720ddc7008022800f470404d806701e614acaf7804900f233f427d823f01b6008c198857d02ae0ddc04e83ce800b000404d801d0042002c03380270d4a03cc29582b50c6201e406d80a921da001c7bb8005089a11c2003c0010136008400e802701361a9400e80070e3e04ca00ec0670039008604d80670d86130c34f8027003b13e476482b903a1002e005813f0001) (q (ReplayFast.packedGroup 4 0x7e40dd8007000210ec0934001802606ec010805315f6535c5bc8007002217f420b803507ea07e4000879b00520fa448e8bd10d82373a014c01315f6105c1fa81f900510006009802100a62beca6b8b79082e0fd40fc800100534fa402f83ee8003004c0dd802100a62beca6b8b79000e0044188807d0001001e20b803507ea07e4052858325de01240608565018e4f54189802900761194231802f000d00ee2c181f302a20452017c1f9018200d4232846300b60bdc115402983f2105c1fa80a5018e3f7484391d925f61c04032402181ee007e00f86e90089004e0148021037601041028013005e00ec014802103760104102801f00d2011c03b403b813629a466a801100da3daa017c013014600bc01cc039004500be010804b007603a459883bf0066015436d8d9109c630e2009c0291b96034c0148021037601043228205005e0824696880f0fc6010c034809b002601b4676402f804205ec02b8010804301043228ee50076016403d80210076016401f815d00ce036c102807900c200bc20a802d0dd202bc18f805112ee045a030c04129a101660108041040a01640ae802300e6018401794d080c305741028041082a00b4374831f19b203544bb8061022d016607b8082804300a402c80831b96026c0104059807601fc01f403b8076) (ReplayFast.packedGroup 3 0x1cbc46388c91eda3b9c0db8f310f2a00440028ae4800f004c004800700a63d0c00a8ae88013001c00d800701b6002a003c0130002020c03a8a6902ba008c3748a6f001201ac6214001804e00041de8425109e20bc100801f01ee056400f803500020ef4212884f105e3b9c42682030f2e1e540a387490022061c2fe8007005606f401b80211b9a135407440218e421dcc95a400780020ef4212884f105e013c00f80351dce1e543a48187028e00442fe80070f2e214480587fb027205dc010872700c6039c10a804c80431e342e384d8800f00cc36d8055190613747454001803e004c029802115f6105ca6b8b7907ea))) (q (ReplayFast.packedGroup 2 0x4f4c38680090f36029400682690d82547a004c0070006421ca2895192761001e0008f0f000500060018001007900160fc8003804e000400980070012001420a8a7501b6006c0ae86e9005a2f840014009804e004c0038070800b009c009800700e200040138013000e2b6453a80db003600740ae805d0e32) (q (ReplayFast.packedGroup 1 0x4420b9139035e00143ad87a9227a01bc17581d4800b00c400b8039000e4f4c84c8003004e0004002810900320092002c0070002005c001800528a2) (ReplayFast.packedGroup 0 0x14001898300010016001800f004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37928 : (runProg 6 (evenMask 217) (s37928,get4 s37928 0) p37928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h39 h56 h60 h62 h64 h80 h84 h86 h103 h106 h111 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4734,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u29 Z1565 29),Z6534,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2260,(R Z7501 u24 24),Z2260,Z2260⟩⟩,⟨⟨Z141,Z3679,Z141,Z141⟩,⟨(R Z1011 u24 24),(R Z4939 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1811,Z6831,Z1811,Z1811⟩,⟨(R u113 Z2518 113),(R Z7704 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,Z3975,Z329,Z329⟩,⟨(R u86 Z1230 86),Z5268,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z1924,(R (R Z7195 u16 16) u80 80),Z1924,Z1924⟩,(R u56 Z2737 56)⟩,⟨⟨Z524,(R Z4295 u84 84),Z524,Z524⟩,⟨Z1400,Z5611,Z1400,Z1400⟩,⟨(R Z2107 u42 42),(R (R (R Z7430 u16 16) u24 24) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4775,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R Z6763 u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2303 45),(R Z7573 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z176,Z3735,Z176,Z176⟩,⟨(R u86 Z1125 86),Z4981,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1828,Z6857,Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z7748,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z366,Z4031,Z366,Z366⟩,⟨Z1321,(R Z5346 u84 84),Z1321,Z1321⟩,⟨Z1964,(R (R Z7299 u16 16) u80 80),Z1964,Z1964⟩,(R u56 Z2841 56)⟩,⟨⟨Z550,Z4404,Z550,Z550⟩,⟨Z1418,Z5711,Z1418,Z1418⟩,⟨(R u106 Z2177 106),(R (R Z7446 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z4820,Z936,Z936⟩,⟨Z1659,(R (R Z6786 u16 16) u80 80),Z1659,Z1659⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7622 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1144 86),Z5024,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1846,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z7818,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z402,Z4085,Z402,Z402⟩,⟨Z1346,(R Z5403 u84 84),Z1346,Z1346⟩,⟨(R u39 Z1998 39),(R Z7376 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z569,Z4473,Z569,Z569⟩,⟨Z1440,Z6006,Z1440,Z1440⟩,⟨Z2199,(R (R Z7462 u16 16) u80 80),Z2199,Z2199⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z982,Z4854,Z982,Z982⟩,⟨Z1751,Z6807,Z1751,Z1751⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7665 u24 24),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u86 Z289 86),Z3860,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1178,Z5230,Z1178,Z1178⟩,⟨Z1862,(R Z7095 u24 24),Z1862,Z1862⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u14 Z471 14),Z4217,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1380,Z5542,Z1380,Z1380⟩,⟨(R u56 Z2044 56),(R (R Z7413 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u60 Z3009 60)⟩,⟨⟨Z599,Z4536,Z599,Z599⟩,⟨(R u93 Z1487 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2229,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2229,Z2229⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4739,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),Z6574,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u106 Z2269 106),(R Z7509 u24 24),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z158,Z3684,Z158,Z158⟩,⟨Z1042,(R Z4943 u84 84),Z1042,Z1042⟩,⟨Z1815,Z6839,Z1815,Z1815⟩,⟨(R u49 Z2525 49),(R Z7711 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3994,Z340,Z340⟩,⟨Z1254,Z5280,Z1254,Z1254⟩,⟨Z1943,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1943,Z1943⟩,(R u86 Z2770 86)⟩,⟨⟨Z531,Z4374,Z531,Z531⟩,⟨Z1406,Z5638,Z1406,Z1406⟩,⟨(R u109 Z2121 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨Z35,Z3510,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4786 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,Z6769,Z1639,Z1639⟩,⟨(R u109 Z2315 109),Z7578,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z185,Z3741,Z185,Z185⟩,⟨(R u86 Z1132 86),Z4991,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1832,Z6872,Z1832,Z1832⟩,⟨(R u113 Z2557 113),Z7770,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z380,Z4065,Z380,Z380⟩,⟨(R Z1328 u30 30),(R Z5354 u84 84),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z1970,(R (R Z7303 u16 16) u80 80),Z1970,Z1970⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z556,Z4429,Z556,Z556⟩,⟨(R u60 Z1422 60),Z5738,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2181 106),(R (R Z7450 u16 16) u80 80),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z944,Z4828,Z944,Z944⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6790 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7642 u24 24) u64 64),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z244,Z3827,Z244,Z244⟩,⟨Z1148,(R Z5196 u84 84),Z1148,Z1148⟩,⟨Z1850,(R (R Z7068 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2613 113)⟩,⟨⟨(R u1 Z408 1),Z4103,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,Z5512,Z1353,Z1353⟩,⟨(R u39 Z2002 39),(R (R Z7400 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2946⟩,⟨⟨Z579,Z4496,Z579,Z579⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z6110 u16 16) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2210,(R (R Z7466 u16 16) u80 80),Z2210,Z2210⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),Z4870,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u106 Z1755 106),Z6816,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2506 113),(R (R Z7672 u24 24) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z305,Z3866,Z305,Z305⟩,⟨Z1182,Z5238,Z1182,Z1182⟩,⟨Z1866,Z7137,Z1866,Z1866⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R u106 Z489 106),Z4234,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1384,Z5554,Z1384,Z1384⟩,⟨(R u56 Z2049 56),(R (R Z7417 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u127 Z3042 127)⟩,⟨⟨Z606,Z4568,Z606,Z606⟩,⟨(R u93 Z1493 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2237 u111 111),(R (R Z7483 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z767,Z4745,Z767,Z767⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6630,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2275,Z7546,Z2275,Z2275⟩⟩,⟨⟨Z162,Z3716,Z162,Z162⟩,⟨(R u93 (R u86 Z1070 86) 93),Z4967,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1820,Z6846,Z1820,Z1820⟩,⟨(R u49 Z2529 49),(R Z7722 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4007,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1281 93),(R Z5329 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1953,Z7245,Z1953,Z1953⟩,(R u56 (R u39 Z2790 39) 56)⟩,⟨⟨Z541,Z4385,Z541,Z541⟩,⟨Z1410,Z5658,Z1410,Z1410⟩,⟨(R u106 Z2166 106),(R (R Z7438 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u22 22),(R Z4790 u84 84),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1647,(R Z6778 u64 64),Z1647,Z1647⟩,⟨(R u109 Z2326 109),Z7585,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3760,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u86 Z1136 86),Z4997,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1836,(R (R Z6935 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u49 Z2578 49),Z7777,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z386,Z4074,Z386,Z386⟩,⟨Z1335,(R Z5364 u84 84),Z1335,Z1335⟩,⟨Z1974,Z7314,Z1974,Z1974⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z560,Z4435,Z560,Z560⟩,⟨(R u60 Z1426 60),(R (R Z5970 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2185 106),(R (R Z7454 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z957,Z4838,Z957,Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6794 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z7653 u24 24),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z262 14),Z3831,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1169 u24 24),(R Z5202 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,(R (R Z7072 u16 16) u80 80),Z1854,Z1854⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z440 65),Z4198,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z5522,Z1357,Z1357⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z7404 u16 16) u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R Z586 u16 16),Z4516,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z6294 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2214,(R (R Z7470 u16 16) u80 80),Z2214,Z2214⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z4923,Z993,Z993⟩,⟨Z1765,(R Z6820 u24 24),Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R Z7678 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z314,Z3875,Z314,Z314⟩,⟨Z1193,Z5248,Z1193,Z1193⟩,⟨Z1870,(R (R Z7173 u16 16) u80 80),Z1870,Z1870⟩,(R u113 Z2713 113)⟩,⟨⟨(R u106 Z501 106),(R Z4262 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1389,Z5589,Z1389,Z1389⟩,⟨Z2071,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2071,Z2071⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z614 u80 80),Z4597,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),Z6378,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2242,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2242,Z2242⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4771,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1606,(R (R Z6733 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u106 Z2283 106),(R Z7567 u24 24),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z166,Z3722,Z166,Z166⟩,⟨(R u93 Z1083 93),Z4973,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z6850,Z1824,Z1824⟩,⟨(R u113 Z2549 113),Z7736,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z4016,Z353,Z353⟩,⟨(R u93 Z1293 93),(R Z5335 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1960,(R (R Z7294 u16 16) u80 80),Z1960,Z1960⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z545,Z4398,Z545,Z545⟩,⟨Z1414,Z5674,Z1414,Z1414⟩,⟨(R u106 Z2173 106),(R (R Z7442 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z926 86),Z4814,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R Z1655 u80 80),(R (R Z6782 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7611 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1140 86),Z5007,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1840,(R (R Z6940 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u49 Z2589 49),(R Z7786 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z395,Z4081,Z395,Z395⟩,⟨Z1342,(R Z5376 u84 84),Z1342,Z1342⟩,⟨(R u39 Z1984 39),Z7345,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2916 u61 61)⟩,⟨⟨Z564,Z4451,Z564,Z564⟩,⟨Z1430,Z5986,Z1430,Z1430⟩,⟨Z2189,(R (R Z7458 u16 16) u80 80),Z2189,Z2189⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z962,Z4844,Z962,Z962⟩,⟨(R Z1736 u42 42),Z6800,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2478,(R Z7661 u24 24),Z2478,Z2478⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨(R Z1173 u24 24),Z5224,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1858,(R (R Z7076 u16 16) u80 80),Z1858,Z1858⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z459,Z4209,Z459,Z459⟩,⟨Z1368,Z5532,Z1368,Z1368⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7409 u16 16) u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z591 u16 16),Z4531,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R Z6310 u16 16) u80 80),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨Z2219,(R (R Z7474 u16 16) u80 80),Z2219,Z2219⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,Z4928,Z1003,Z1003⟩,⟨Z1789,(R Z6825 u24 24),Z1789,Z1789⟩,⟨(R u113 Z2514 113),(R (R Z7687 u24 24) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3879,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1198,Z5258,Z1198,Z1198⟩,⟨(R u109 Z1905 109),(R (R Z7191 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z518,(R Z4275 u84 84),Z518,Z518⟩,⟨Z1393,Z5599,Z1393,Z1393⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4603,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),(R Z6466 u24 24),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u60 Z2250 60),Z7492,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3455,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R Z4735 u84 84),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u29 Z1567 29),Z6538,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 Z2261 60),(R Z7505 u24 24),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z146,Z3680,Z146,Z146⟩,⟨Z1013,(R Z4940 u84 84),Z1013,Z1013⟩,⟨(R Z1812 u103 103),Z6832,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),Z7706,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z331,Z3982,Z331,Z331⟩,⟨Z1235,Z5271,Z1235,Z1235⟩,⟨Z1936,(R (R Z7196 u16 16) u80 80),Z1936,Z1936⟩,(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨Z525,(R Z4296 u84 84),Z525,Z525⟩,⟨Z1401,Z5612,Z1401,Z1401⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4778,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6764 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2306 45),(R Z7574 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z178,Z3737,Z178,Z178⟩,⟨(R u86 Z1127 86),Z4982,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1829,Z6863,Z1829,Z1829⟩,⟨(R u113 Z2554 113),(R Z7753 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4032,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1322,(R Z5347 u84 84),Z1322,Z1322⟩,⟨Z1967,(R (R Z7300 u16 16) u80 80),Z1967,Z1967⟩,(R u56 Z2843 56)⟩,⟨⟨Z551,Z4422,Z551,Z551⟩,⟨Z1419,Z5712,Z1419,Z1419⟩,⟨(R u106 Z2178 106),(R (R Z7447 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,Z4821,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6787 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),(R Z7635 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1145 86),Z5042,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1847,Z7010,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z7822 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4087,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1347,Z5509,Z1347,Z1347⟩,⟨(R u39 Z1999 39),(R Z7382 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z573,Z4475,Z573,Z573⟩,⟨Z1442,(R Z6026 u64 64),Z1442,Z1442⟩,⟨Z2203,(R (R Z7463 u16 16) u80 80),Z2203,Z2203⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u84 84),Z4859,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u106 Z1752 106),Z6809,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7667 u24 24),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u86 Z292 86),Z3861,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1179,Z5235,Z1179,Z1179⟩,⟨Z1863,(R Z7112 u24 24),Z1863,Z1863⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨(R u14 Z476 14),Z4219,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1381,Z5545,Z1381,Z1381⟩,⟨Z2045,(R (R Z7414 u16 16) u80 80),Z2045,Z2045⟩,(R Z3025 u63 63)⟩,⟨⟨Z600,Z4555,Z600,Z600⟩,⟨(R u93 Z1489 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2231,(R (R Z7479 u16 16) u80 80),Z2231,Z2231⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4740,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6578,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u106 Z2270 106),(R (R Z7511 u24 24) u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z159,Z3686,Z159,Z159⟩,⟨(R u29 Z1056 29),(R Z4946 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1817 u103 103),Z6840,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),Z7712,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3998,Z343,Z343⟩,⟨(R u29 Z1255 29),Z5298,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1945 u46 46),Z7240,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u86 Z2779 86)⟩,⟨⟨Z534,Z4377,Z534,Z534⟩,⟨Z1407,Z5653,Z1407,Z1407⟩,⟨(R u109 Z2122 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4787 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1641,Z6771,Z1641,Z1641⟩,⟨(R u109 Z2317 109),Z7581,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3756,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u86 Z1133 86),Z4992,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1833,(R Z6873 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z7771,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z382,Z4069,Z382,Z382⟩,⟨(R Z1329 u30 30),(R Z5357 u84 84),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z1971,(R (R Z7305 u16 16) u80 80),Z1971,Z1971⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z557,Z4430,Z557,Z557⟩,⟨(R u60 Z1423 60),Z5755,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2182 106),(R (R Z7451 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z953,Z4829,Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6791 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z7645 u24 24),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z247,Z3828,Z247,Z247⟩,⟨Z1160,(R Z5197 u84 84),Z1160,Z1160⟩,⟨Z1851,(R (R Z7069 u16 16) u80 80),Z1851,Z1851⟩,(R u113 Z2614 113)⟩,⟨⟨(R u1 Z415 1),Z4104,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1354,Z5515,Z1354,Z1354⟩,⟨Z2030,(R (R Z7401 u16 16) u80 80),Z2030,Z2030⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z580,Z4513,Z580,Z580⟩,⟨(R Z1462 u124 124),(R Z6166 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2211,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2211,Z2211⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,Z4871,Z988,Z988⟩,⟨(R u106 Z1756 106),(R Z6817 u64 64),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2507 113),(R Z7673 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,⟨Z1184,Z5241,Z1184,Z1184⟩,⟨Z1867,Z7138,Z1867,Z1867⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨(R u106 Z495 106),Z4235,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1385,Z5572,Z1385,Z1385⟩,⟨(R u56 Z2050 56),(R (R Z7418 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u127 Z3043 127)⟩,⟨⟨Z611,Z4569,Z611,Z611⟩,⟨(R u93 Z1494 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2238 u111 111),(R (R Z7484 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),Z4746,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z6662,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2277,(R Z7551 u64 64),Z2277,Z2277⟩⟩,⟨⟨Z163,Z3718,Z163,Z163⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4968,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1821,(R Z6847 u64 64),Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z7733,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4009,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1286 93),(R Z5330 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1954,Z7246,Z1954,Z1954⟩,(R u56 Z2791 56)⟩,⟨⟨Z542,Z4387,Z542,Z542⟩,⟨Z1411,Z5663,Z1411,Z1411⟩,⟨(R u106 Z2170 106),(R (R Z7439 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z906 u22 22),(R Z4793 u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1650,(R (R Z6779 u16 16) u80 80),Z1650,Z1650⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7586,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R Z192 u84 84),Z3761,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u86 Z1137 86),Z5002,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1837,(R (R Z6936 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7778,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z389,Z4075,Z389,Z389⟩,⟨Z1336,(R Z5367 u84 84),Z1336,Z1336⟩,⟨Z1975,Z7326,Z1975,Z1975⟩,Z2893⟩,⟨⟨Z561,Z4446,Z561,Z561⟩,⟨Z1427,Z5974,Z1427,Z1427⟩,⟨(R u106 Z2186 106),(R (R Z7455 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3319⟩⟩,⟨⟨⟨Z87,Z3617,Z87,Z87⟩,⟨Z958,Z4839,Z958,Z958⟩,⟨Z1712,Z6795,Z1712,Z1712⟩,⟨Z2472,(R Z7654 u24 24),Z2472,Z2472⟩⟩,⟨⟨(R u14 Z265 14),Z3832,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1170 u24 24),(R Z5203 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1855,(R (R Z7073 u16 16) u80 80),Z1855,Z1855⟩,Z2628⟩,⟨⟨(R u65 Z446 65),Z4202,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z5523,Z1358,Z1358⟩,⟨(R u39 Z2035 39),(R (R Z7405 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z588 u16 16),Z4517,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2215,(R (R Z7471 u16 16) u80 80),Z2215,Z2215⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z4924,Z997,Z997⟩,⟨(R u39 Z1770 39),(R Z6821 u24 24),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2511 113),(R (R Z7681 u24 24) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3876,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1195,Z5249,Z1195,Z1195⟩,⟨Z1871,Z7180,Z1871,Z1871⟩,(R u113 Z2714 113)⟩,⟨⟨(R u106 Z505 106),(R Z4263 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1390,Z5592,Z1390,Z1390⟩,⟨Z2074,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2074,Z2074⟩,(R u60 Z3054 60)⟩,⟨⟨Z615,Z4599,Z615,Z615⟩,⟨(R u93 (R u86 Z1528 86) 93),(R Z6402 u24 24),(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨Z2247,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2247,Z2247⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z776 u111 111),Z4772,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R Z6736 u24 24),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨Z2286,(R Z7570 u24 24),Z2286,Z2286⟩⟩,⟨⟨Z167,Z3726,Z167,Z167⟩,⟨(R u93 Z1088 93),Z4974,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1825,Z6851,Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R Z7740 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z354,Z4025,Z354,Z354⟩,⟨Z1304,(R Z5341 u84 84),Z1304,Z1304⟩,⟨Z1961,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1961,Z1961⟩,(R u127 Z2828 127)⟩,⟨⟨Z546,Z4401,Z546,Z546⟩,⟨Z1415,Z5675,Z1415,Z1415⟩,⟨(R u106 Z2174 106),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z927 86),Z4815,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R Z1656 u80 80),(R (R Z6783 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2383 45),Z7612,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1141 86),Z5015,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1843,(R (R Z6941 u16 16) u80 80),Z1843,Z1843⟩,⟨(R u49 Z2590 49),Z7797,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z398,Z4082,Z398,Z398⟩,⟨Z1343,(R Z5377 u84 84),Z1343,Z1343⟩,⟨(R u39 Z1987 39),(R Z7352 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z565,Z4452,Z565,Z565⟩,⟨(R u60 Z1431 60),Z5994,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2191,(R (R Z7459 u16 16) u80 80),Z2191,Z2191⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,Z4849,Z979,Z979⟩,⟨(R Z1737 u42 42),Z6804,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2482 u111 111),(R Z7662 u24 24),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R u86 Z283 86),Z3855,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1174,Z5225,Z1174,Z1174⟩,⟨Z1859,(R (R Z7078 u16 16) u80 80),Z1859,Z1859⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u14 Z460 14),Z4210,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1369,Z5533,Z1369,Z1369⟩,⟨(R u39 Z2039 39),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2999⟩,⟨⟨Z593,Z4533,Z593,Z593⟩,⟨(R u93 Z1484 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2223,(R (R Z7475 u16 16) u80 80),Z2223,Z2223⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,Z4931,Z1004,Z1004⟩,⟨Z1799,(R Z6826 u24 24),Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z7689,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3881,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1199,Z5259,Z1199,Z1199⟩,⟨(R u109 Z1906 109),(R (R Z7192 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2731 u125 125)⟩,⟨⟨Z519,(R Z4277 u84 84),Z519,Z519⟩,⟨Z1394,Z5602,Z1394,Z1394⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z7427 u16 16) u24 24) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4604,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z6470 u24 24),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2251,Z7494,Z2251,Z2251⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3456,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z724,Z4737,Z724,Z724⟩,⟨(R u93 Z1580 93),Z6546,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u60 Z2262 60),(R Z7506 u24 24),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z147,Z3682,Z147,Z147⟩,⟨(R Z1014 u24 24),(R Z4941 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1813 u103 103),Z6833,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),Z7707,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,Z3983,Z332,Z332⟩,⟨(R u86 Z1241 86),Z5272,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z1937,(R (R Z7197 u16 16) u80 80),Z1937,Z1937⟩,(R u56 Z2746 56)⟩,⟨⟨Z529,Z4369,Z529,Z529⟩,⟨Z1403,Z5619,Z1403,Z1403⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4779,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z6765,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z7575 u24 24),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩⟩,⟨⟨Z180,Z3738,Z180,Z180⟩,⟨(R u86 Z1128 86),Z4985,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1830,(R Z6868 u64 64),Z1830,Z1830⟩,⟨(R u113 Z2555 113),(R Z7758 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4054,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1323,(R Z5352 u84 84),Z1323,Z1323⟩,⟨Z1968,(R (R Z7301 u16 16) u80 80),Z1968,Z1968⟩,(R u56 Z2846 56)⟩,⟨⟨Z554,Z4425,Z554,Z554⟩,⟨(R u60 Z1420 60),Z5719,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2179 106),(R (R Z7448 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,Z4826,Z942,Z942⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6788 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7637 u24 24),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1146 86),(R Z5194 u84 84),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1848,(R (R Z7038 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R Z7839 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4088,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1348,Z5510,Z1348,Z1348⟩,⟨(R u39 Z2000 39),(R (R Z7398 u16 16) u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z574,Z4479,Z574,Z574⟩,⟨Z1445,(R (R Z6042 u16 16) u80 80),Z1445,Z1445⟩,⟨Z2204,(R (R Z7464 u16 16) u80 80),Z2204,Z2204⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),Z4862,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u106 Z1753 106),Z6811,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2497 49),(R Z7668 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3863,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1180,Z5236,Z1180,Z1180⟩,⟨Z1864,(R (R Z7117 u24 24) u64 64),Z1864,Z1864⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R Z483 u42 42),Z4220,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1382,Z5546,Z1382,Z1382⟩,⟨(R u56 Z2046 56),(R (R Z7415 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u127 Z3037 127)⟩,⟨⟨Z601,Z4556,Z601,Z601⟩,⟨(R u93 Z1490 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2235,(R (R Z7481 u16 16) u80 80),Z2235,Z2235⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4741,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z6602,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u106 Z2272 106),Z7516,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z160,Z3688,Z160,Z160⟩,⟨(R u29 Z1057 29),(R Z4947 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,Z6841,Z1818,Z1818⟩,⟨(R u49 Z2527 49),(R Z7717 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z347,Z4002,Z347,Z347⟩,⟨(R u29 Z1266 29),(R Z5327 u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z1948 u46 46),Z7242,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z536,Z4378,Z536,Z536⟩,⟨Z1408,Z5654,Z1408,Z1408⟩,⟨(R u106 Z2164 106),(R (R Z7436 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3515,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4788 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1643,Z6772,Z1643,Z1643⟩,⟨(R u109 Z2322 109),Z7582,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨(R u86 Z1134 86),Z4993,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1834,(R (R Z6886 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2574,Z7772,Z2574,Z2574⟩⟩,⟨⟨Z383,Z4070,Z383,Z383⟩,⟨(R Z1330 u30 30),(R Z5358 u84 84),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z1972,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1972,Z1972⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z558,Z4433,Z558,Z558⟩,⟨Z1424,Z5774,Z1424,Z1424⟩,⟨(R u106 Z2183 106),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z4832,Z954,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7646 u24 24),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z249 14),Z3829,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1161,(R Z5198 u84 84),Z1161,Z1161⟩,⟨Z1852,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1852,Z1852⟩,(R u113 Z2615 113)⟩,⟨⟨(R u1 Z421 1),(R Z4190 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨(R u39 Z2031 39),(R (R Z7402 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u62 Z2953 62)⟩,⟨⟨Z581,Z4514,Z581,Z581⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6174 u16 16) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2212,(R (R Z7468 u16 16) u80 80),Z2212,Z2212⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z4889,Z991,Z991⟩,⟨(R u106 Z1758 106),(R Z6818 u24 24),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2508 113),(R Z7674 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3873,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1186,Z5242,Z1186,Z1186⟩,⟨Z1868,(R Z7151 u64 64),Z1868,Z1868⟩,(R u49 Z2682 49)⟩,⟨⟨Z499,(R Z4258 u84 84),Z499,Z499⟩,⟨Z1386,Z5587,Z1386,Z1386⟩,⟨Z2067,(R (R Z7419 u16 16) u80 80),Z2067,Z2067⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z612 u80 80),Z4571,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),Z6350,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2240 u111 111),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4768 u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6670 u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u106 Z2279 106),Z7555,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z164,Z3719,Z164,Z164⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4969,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1822,Z6848,Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z7734,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4012,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1287 93),(R Z5331 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,(R Z7247 u64 64),Z1956,Z1956⟩,(R u56 (R u39 Z2793 39) 56)⟩,⟨⟨Z543,Z4388,Z543,Z543⟩,⟨Z1412,Z5666,Z1412,Z1412⟩,⟨(R u106 Z2171 106),(R (R Z7440 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R Z4794 u84 84),Z907,Z907⟩,⟨(R Z1653 u80 80),(R (R Z6780 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7587 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3762,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u86 Z1138 86),Z5003,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1838,(R (R Z6937 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u49 Z2587 49),Z7780,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z391,Z4078,Z391,Z391⟩,⟨Z1337,(R Z5368 u84 84),Z1337,Z1337⟩,⟨Z1976,(R Z7332 u24 24),Z1976,Z1976⟩,(R u49 Z2895 49)⟩,⟨⟨Z562,Z4449,Z562,Z562⟩,⟨(R u60 Z1428 60),Z5978,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2187 106),(R (R Z7456 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3618,Z88,Z88⟩,⟨Z959,Z4840,Z959,Z959⟩,⟨(R Z1733 u42 42),Z6797,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2473,(R (R Z7659 u24 24) u64 64),Z2473,Z2473⟩⟩,⟨⟨(R Z270 u22 22),Z3833,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1171 u24 24),Z5222,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1856,(R (R Z7074 u16 16) u80 80),Z1856,Z1856⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u65 Z447 65),Z4206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,Z5526,Z1359,Z1359⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z7406 u16 16) u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u106 Z2982 106)⟩,⟨⟨Z589,Z4518,Z589,Z589⟩,⟨(R u29 Z1474 29),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2217,(R (R Z7472 u16 16) u80 80),Z2217,Z2217⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,Z4926,Z998,Z998⟩,⟨(R u39 Z1782 39),(R Z6822 u24 24),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2512 113),(R Z7683 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3877,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1196,Z5252,Z1196,Z1196⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7187 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z506 u78 78),(R Z4270 u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1391,Z5593,Z1391,Z1391⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z616 u80 80),Z4600,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z6406,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u60 Z2248 60),(R Z7489 u24 24),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z830,Z4773,Z830,Z830⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R Z6749 u16 16) u80 80),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R Z2293 u124 124),(R Z7571 u24 24),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z172,Z3729,Z172,Z172⟩,⟨(R u86 Z1122 86),Z4979,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1826,(R Z6855 u64 64),Z1826,Z1826⟩,⟨(R u113 Z2551 113),Z7741,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z357,Z4027,Z357,Z357⟩,⟨Z1307,(R Z5342 u84 84),Z1307,Z1307⟩,⟨Z1962,(R (R Z7296 u16 16) u80 80),Z1962,Z1962⟩,(R u127 Z2831 127)⟩,⟨⟨Z547,Z4402,Z547,Z547⟩,⟨Z1416,Z5693,Z1416,Z1416⟩,⟨(R u106 Z2175 106),(R (R Z7444 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3543,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,Z4816,Z929,Z929⟩,⟨(R Z1657 u80 80),(R (R Z6784 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7616,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3767,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1142 86),Z5016,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1844,(R (R Z6942 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u49 Z2591 49),Z7803,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4083,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1344,(R Z5384 u84 84),Z1344,Z1344⟩,⟨(R u39 Z1989 39),Z7364,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z567,Z4470,Z567,Z567⟩,⟨(R u60 Z1432 60),Z5998,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2197,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2197,Z2197⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z4850,Z980,Z980⟩,⟨(R u106 Z1749 106),(R Z6805 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7663 u24 24),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u86 Z285 86),Z3858,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1175,Z5226,Z1175,Z1175⟩,⟨Z1860,(R (R Z7080 u16 16) u80 80),Z1860,Z1860⟩,(R u56 Z2647 56)⟩,⟨⟨(R u14 Z465 14),Z4211,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1370,Z5536,Z1370,Z1370⟩,⟨(R u56 (R u39 Z2040 39) 56),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,(R u60 Z3002 60)⟩,⟨⟨Z594,Z4534,Z594,Z594⟩,⟨(R u93 Z1485 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2224,(R (R Z7476 u16 16) u80 80),Z2224,Z2224⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z4932,Z1005,Z1005⟩,⟨Z1800,(R (R Z6828 u24 24) u64 64),Z1800,Z1800⟩,⟨(R u113 Z2516 113),Z7691,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z321,Z3923,Z321,Z321⟩,⟨Z1200,Z5262,Z1200,Z1200⟩,⟨(R u109 Z1917 109),(R (R Z7193 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2734⟩,⟨⟨Z521,(R Z4279 u84 84),Z521,Z521⟩,⟨Z1395,Z5603,Z1395,Z1395⟩,⟨(R Z2082 u120 120),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4675,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z6490 u24 24) u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 Z2252 60),Z7495,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3458,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z4738,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z6570,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2264 u42 42),(R Z7508 u24 24),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨Z148,Z3683,Z148,Z148⟩,⟨(R Z1015 u24 24),(R Z4942 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1814 u103 103),(R Z6838 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),Z7708,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z334,(R Z3986 u84 84),Z334,Z334⟩,⟨(R (R Z1252 u84 84) u120 120),Z5279,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1940,(R (R Z7200 u16 16) u80 80),Z1940,Z1940⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨Z530,Z4370,Z530,Z530⟩,⟨Z1404,Z5620,Z1404,Z1404⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4785 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1637,Z6766,Z1637,Z1637⟩,⟨(R u109 Z2314 109),(R (R Z7577 u24 24) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z182,Z3739,Z182,Z182⟩,⟨(R u86 Z1131 86),Z4986,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1831,Z6869,Z1831,Z1831⟩,⟨(R u113 Z2556 113),Z7769,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4055,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,(R Z5353 u84 84),Z1327,Z1327⟩,⟨Z1969,(R (R Z7302 u16 16) u80 80),Z1969,Z1969⟩,(R u56 Z2852 56)⟩,⟨⟨Z555,Z4426,Z555,Z555⟩,⟨Z1421,Z5720,Z1421,Z1421⟩,⟨(R u106 Z2180 106),(R (R Z7449 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z4827,Z943,Z943⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6789 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,(R Z7640 u24 24),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1147 86),(R Z5195 u84 84),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1849,(R (R Z7053 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z405 u80 80),Z4099,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1349,Z5511,Z1349,Z1349⟩,⟨(R u39 Z2001 39),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R Z2942 u125 125)⟩,⟨⟨Z575,Z4495,Z575,Z575⟩,⟨Z1451,(R Z6098 u64 64),Z1451,Z1451⟩,⟨Z2209,(R (R Z7465 u16 16) u80 80),Z2209,Z2209⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z985 u84 84),Z4863,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1754,Z6812,Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R Z7669 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨Z1181,Z5237,Z1181,Z1181⟩,⟨Z1865,Z7122,Z1865,Z1865⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z488,Z4231,Z488,Z488⟩,⟨Z1383,Z5553,Z1383,Z1383⟩,⟨(R u56 Z2047 56),(R (R Z7416 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u127 Z3038 127)⟩,⟨⟨Z605,Z4567,Z605,Z605⟩,⟨(R u93 Z1491 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2236 u111 111),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z750 u13 13),Z4742,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1591 93),Z6606,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2273,Z7533,Z2273,Z2273⟩⟩,⟨⟨Z161,Z3706,Z161,Z161⟩,⟨(R Z1065 u22 22),Z4966,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1819,Z6842,Z1819,Z1819⟩,⟨(R u49 Z2528 49),Z7719,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4006,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1273 29),(R Z5328 u84 84),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1951,Z7244,Z1951,Z1951⟩,Z2787⟩,⟨⟨Z539,Z4381,Z539,Z539⟩,⟨Z1409,Z5657,Z1409,Z1409⟩,⟨(R u106 Z2165 106),(R (R Z7437 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R Z4789 u84 84),Z883,Z883⟩,⟨Z1645,Z6773,Z1645,Z1645⟩,⟨(R u109 Z2324 109),Z7583,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3759,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u86 Z1135 86),Z4996,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1835,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1835,Z1835⟩,⟨(R u49 Z2576 49),Z7776,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z385,Z4073,Z385,Z385⟩,⟨(R Z1333 u30 30),(R Z5363 u84 84),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z1973,Z7307,Z1973,Z1973⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z559,Z4434,Z559,Z559⟩,⟨Z1425,Z5802,Z1425,Z1425⟩,⟨(R u106 Z2184 106),(R (R Z7453 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z955,Z4833,Z955,Z955⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6793,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7651 u24 24) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z3830,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1167,(R Z5199 u84 84),Z1167,Z1167⟩,⟨Z1853,(R (R Z7071 u16 16) u80 80),Z1853,Z1853⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z434 65),(R Z4191 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5521,Z1356,Z1356⟩,⟨(R u39 Z2032 39),(R (R Z7403 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z585,Z4515,Z585,Z585⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z6234 u16 16) u80 80),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2213,(R (R Z7469 u16 16) u80 80),Z2213,Z2213⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R Z4921 u84 84),Z992,Z992⟩,⟨Z1761,(R Z6819 u24 24),Z1761,Z1761⟩,⟨(R u113 Z2509 113),(R (R Z7677 u24 24) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3874,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1187,Z5247,Z1187,Z1187⟩,⟨Z1869,(R Z7157 u64 64),Z1869,Z1869⟩,(R u113 Z2708 113)⟩,⟨⟨(R u106 Z500 106),(R Z4261 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1388,Z5588,Z1388,Z1388⟩,⟨Z2069,(R (R Z7421 u16 16) u80 80),Z2069,Z2069⟩,Z3045⟩,⟨⟨(R Z613 u80 80),Z4572,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6358,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2241 u111 111),(R (R Z7486 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4770,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6716 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u106 Z2281 106),(R Z7556 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z165,Z3721,Z165,Z165⟩,⟨(R u93 Z1082 93),Z4970,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,Z6849,Z1823,Z1823⟩,⟨(R u49 Z2532 49),Z7735,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4015,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),(R Z5334 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z7254,Z1957,Z1957⟩,(R u56 Z2794 56)⟩,⟨⟨Z544,Z4397,Z544,Z544⟩,⟨Z1413,Z5667,Z1413,Z1413⟩,⟨(R u106 Z2172 106),(R (R Z7441 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z908 u22 22),Z4813,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1654,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1654,Z1654⟩,⟨(R u109 Z2357 109),Z7599,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨(R u86 Z1139 86),Z5006,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1839,(R (R Z6938 u16 16) u80 80),Z1839,Z1839⟩,⟨(R u49 Z2588 49),Z7782,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z392,Z4079,Z392,Z392⟩,⟨Z1341,(R Z5373 u84 84),Z1341,Z1341⟩,⟨(R u39 Z1983 39),(R (R Z7342 u24 24) u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u49 Z2901 49)⟩,⟨⟨Z563,Z4450,Z563,Z563⟩,⟨(R u60 Z1429 60),(R Z5982 u24 24),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2188 106),(R (R Z7457 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z960,Z4843,Z960,Z960⟩,⟨Z1735,Z6799,Z1735,Z1735⟩,⟨Z2475,(R Z7660 u24 24),Z2475,Z2475⟩⟩,⟨⟨(R u86 Z276 86),Z3840,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1172 u24 24),Z5223,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1857,(R (R Z7075 u16 16) u80 80),Z1857,Z1857⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z455,Z4207,Z455,Z455⟩,⟨Z1360,Z5527,Z1360,Z1360⟩,⟨(R u39 Z2037 39),(R (R Z7407 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u106 Z2992 106)⟩,⟨⟨(R Z590 u16 16),Z4519,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2218,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2218,Z2218⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z4927,Z999,Z999⟩,⟨(R u39 Z1783 39),(R Z6823 u24 24),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2513 113),(R (R Z7684 u24 24) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z317,Z3878,Z317,Z317⟩,⟨Z1197,Z5253,Z1197,Z1197⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u113 Z2720 113)⟩,⟨⟨Z512,(R Z4274 u84 84),Z512,Z512⟩,⟨Z1392,Z5598,Z1392,Z1392⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z617 u80 80),Z4602,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1553,Z6426,Z1553,Z1553⟩,⟨Z2249,Z7490,Z2249,Z2249⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4774,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z6756,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2302 45),(R Z7572 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z174,Z3733,Z174,Z174⟩,⟨(R u86 Z1124 86),Z4980,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1827,Z6856,Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z7742,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,Z4030,Z360,Z360⟩,⟨Z1317,(R Z5343 u84 84),Z1317,Z1317⟩,⟨Z1963,(R (R Z7298 u16 16) u80 80),Z1963,Z1963⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z548,Z4403,Z548,Z548⟩,⟨(R u60 Z1417 60),Z5708,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2176 106),(R (R Z7445 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z933 u84 84),Z4817,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1658 u80 80),(R (R Z6785 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u45 Z2386 45),Z7621,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1143 86),Z5023,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1845,(R (R Z6944 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R Z7811 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4084,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1345,(R Z5385 u84 84),Z1345,Z1345⟩,⟨(R u39 Z1996 39),Z7370,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z568,Z4471,Z568,Z568⟩,⟨(R u60 Z1433 60),Z6002,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2198,(R (R Z7461 u16 16) u80 80),Z2198,Z2198⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z981,Z4853,Z981,Z981⟩,⟨Z1750,(R Z6806 u24 24),Z1750,Z1750⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7664 u24 24),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z286,Z3859,Z286,Z286⟩,⟨Z1177,Z5229,Z1177,Z1177⟩,⟨Z1861,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1861,Z1861⟩,(R u60 Z2648 60)⟩,⟨⟨(R u14 Z470 14),Z4216,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1374,Z5537,Z1374,Z1374⟩,⟨(R u56 Z2042 56),(R (R Z7412 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u60 Z3007 60)⟩,⟨⟨Z595,Z4535,Z595,Z595⟩,⟨(R u93 Z1486 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2225,(R (R Z7477 u16 16) u80 80),Z2225,Z2225⟩,Z3382⟩⟩,⟨⟨⟨Z139,Z3677,Z139,Z139⟩,⟨Z1009,(R Z4938 u84 84),Z1009,Z1009⟩,⟨Z1801,Z6829,Z1801,Z1801⟩,⟨(R u113 Z2517 113),(R Z7696 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3938,Z328,Z328⟩,⟨(R u86 Z1229 86),Z5263,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R Z1920 u103 103),(R (R Z7194 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z522,(R Z4280 u84 84),Z522,Z522⟩,⟨Z1396,Z5608,Z1396,Z1396⟩,⟨Z2083,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2083,Z2083⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4676,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1564 29),Z6510,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2259 60),(R Z7500 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37928 ok37928)
