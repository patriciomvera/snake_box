import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s37549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 7969885235038023893014) (lf 57349)) (node (lf 12282355879) (lf 1135019264605519939) (lf 12282355879) (lf 12282355879)) (node (lf 46734412161093) (lf 7896125303430559924288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1130522266879852612) (lf 1892547) (lf 1892547))) (node (node (lf 9740205138888510980100) (lf 3490139) (lf 17181638744) (lf 9740205138888510980100)) (node (lf 61026184060943) (lf 9298023783451228373008) (lf 61026184060943) (lf 61026184060943)) (node (lf 972888033719779464) (lf 10403020812) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 6124994647185017716744) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 1134986279256612880) (lf 1153030369411907652) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 7896161313535881281566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544182333624451366932) (lf 1130512368053829652) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566565) (lf 91268860657676) (lf 8389566565) (lf 8389566565))) (node (node (lf 963870386419851398) (lf 900827139937992756) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 7822320302841473335342) (lf 1400987) (lf 1400987)) (node (lf 5973385289) (lf 972867689868099620) (lf 5973385289) (lf 5973385289)) (node (lf 9335178535360133824700) (lf 1153040261392826382) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3424567) (lf 11140464678) (lf 1597587)) (node (lf 15637880997) (lf 6641539514444890226704) (lf 15637880997) (lf 15637880997)) (node (lf 8412634141899923931268) (lf 9298122893429356281928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1062958374113345606) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3211625) (lf 882795691481890852) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 6420241643651337650206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124496039062568972) (lf 1062934733606715404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726061) (lf 135249057988616) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731932296) (lf 963857187447791646) (lf 1153056757825585222) (lf 9731932296)) (node (lf 105015777091751) (lf 7896017206044386557996) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 882790749182656534) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513849524) (lf 891789696731316236) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269907) (lf 900827140072210486) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 8264961099116549947444) (lf 12953559213) (lf 12953559213)) (node (lf 23220338762) (lf 882796796832153638) (lf 23220338762) (lf 23220338762)) (node (lf 3293443) (lf 134150351650836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 16375513136) (lf 13221568645)) (node (lf 15772016811) (lf 7895981161854204739600) (lf 15772016811) (lf 15772016811)) (node (lf 4899528773) (lf 1130484879457419272) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 1062977065811017832) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743109) (lf 3187075) (lf 1153049058962374692) (lf 95117487743109)) (node (lf 12282388627) (lf 8264925058224903012382) (lf 12282388627) (lf 12282388627)) (node (lf 909327) (lf 747682759824424974) (lf 909327) (lf 909327)) (node (lf 909415) (lf 1153029265873731592) (lf 909415) (lf 909415))) (node (node (lf 5704687637) (lf 954857684640227372) (lf 5704687637) (lf 5704687637)) (node (lf 3825655861) (lf 7896107278036934131756) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419557713690646) (lf 11141341222) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1112522164304265398) (lf 1153002877996924942) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999886538786652302) (lf 918839882200670272) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 9298077846437966217268) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 138001057775664) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 8707745989688981749780) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3293521) (lf 130855037943876) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 7822230214356251344912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 1130522262853320712) (lf 7047159881) (lf 7047159881)) (node (lf 16577781927) (lf 1130538762775740532) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154370575) (lf 112163272884259) (lf 140750776483888) (lf 3154370575)) (node (lf 134702591025331) (lf 9297978755151535980574) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839151123) (lf 1130538755930636302) (lf 5839151123) (lf 5839151123)) (node (lf 7986913395) (lf 1153055654153191432) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838725143) (lf 900827139535339566) (lf 5838725143) (lf 5838725143)) (node (lf 516147) (lf 7896017207143898185774) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 15973179502) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693417238545760312) (lf 130851414065166) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10773348927598900822020) (lf 918844288233209928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115624304824) (lf 8265042165009354391606) (lf 106115624304824) (lf 106115624304824)) (node (lf 140752589668572) (lf 882806692436803640) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440927) (lf 107762206408726) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1153056754604359702) (lf 1138821)) (node (lf 15503646887) (lf 1135023665269669972) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 8265096213702441074752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1071964473856475204) (lf 1925283) (lf 1925283))) (node (node (lf 9731907717) (lf 3408225) (lf 17181769832) (lf 9731907717)) (node (lf 91277957943850287122169870) (lf 8265042144118633463824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 747682759690207244) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1153003977105915912) (lf 1941613) (lf 1941613))) (node (node (lf 1140973577) (lf 810737553727979550) (lf 9076770969544670511172) (lf 1140973577)) (node (lf 31339772698647) (lf 9298122870339612098590) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 1130531059751780372) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329300533) (lf 108861046964236) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3825393673) (lf 954862087988478004) (lf 3825393673) (lf 3825393673)) (node (lf 1548349) (lf 7896125293534955274286) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 1062939682415673380) (lf 6510288969) (lf 6510288969)) (node (lf 25636487230) (lf 82473304375316) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 127554489745446) (lf 1409359877)) (node (lf 127555698213028) (lf 7526983229984559317008) (lf 127555698213028) (lf 127555698213028)) (node (lf 5839069255) (lf 9298113888429124780108) (lf 5839069255) (lf 5839069255)) (node (lf 16443580645) (lf 1098987171132375110) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3178861) (lf 8707691955289546227748) (lf 1155085)) (node (lf 35737416605713) (lf 7379472335485979164702) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629957) (lf 1098963530625744908) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 1153011673687425032) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 1134993975838007326) (lf 1153052360986968152) (lf 12013707411)) (node (lf 135802102669463) (lf 7379517379178834346028) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 972862741730230294) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974963) (lf 140746883989516) (lf 974963) (lf 974963))) (node (node (lf 19059408916) (lf 963870381587324982) (lf 19059408916) (lf 19059408916)) (node (lf 16980091053) (lf 7822284277342989189172) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 972868789379727398) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 7969732111551181389844) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 108863999754296) (lf 11074183301)) (node (lf 26941055131661) (lf 6715398548333900709904) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286983) (lf 1130493675550572552) (lf 5973286983) (lf 5973286983)) (node (lf 7449927719) (lf 1099005862830047336) (lf 7449927719) (lf 7449927719))) (node (node (lf 774698310208405636) (lf 3416479) (lf 7969876236634862157862) (lf 774698310208405636)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 630857) (lf 882790748645785614) (lf 630857) (lf 630857)) (node (lf 16040911023) (lf 1153030365385375752) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283269) (lf 1008900885470511148) (lf 117110136283269) (lf 117110136283269)) (node (lf 466999) (lf 7896125292435443646508) (lf 466999) (lf 466999)) (node (lf 119311441748119) (lf 12349300792) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913369) (lf 7969669057857863204878) (lf 7986913369) (lf 7986913369))) (node (node (lf 303139) (lf 954870336271843392) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 8265105214304626065460) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 118757658394672) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 8781623037976501747732) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 118760544075846) (lf 11208302727)) (node (lf 130303739076749) (lf 7084369458605781860368) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527523827993837576) (lf 1130533257969762312) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1621353597059760200) (lf 8707493781512778776584) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87420906365063) (lf 783715955024183312) (lf 1099005860212703280) (lf 87420906365063)) (node (lf 134702859493557) (lf 7896071241543333707806) (lf 134702859493557) (lf 134702859493557)) (node (lf 14295916691) (lf 10403086356) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 6789041407241773760524) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 954858784151855150) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 7379517380278345973806) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061472918) (lf 16846340214) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 8781388847497343172622) (lf 2072701) (lf 2072701))) (node (node (lf 12148056197) (lf 1008916274136809507) (lf 12148056197) (lf 12148056197)) (node (lf 140750441922744) (lf 8265060179407863906358) (lf 140750441922744) (lf 140750441922744)) (node (lf 876645) (lf 1130522266074546232) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 129752439291926) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 107763145932836) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 9298167925027583557696) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1107993270875504708) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3539297) (lf 17181802604) (lf 900799099506311300)) (node (lf 105015105872015) (lf 8265060158517142978576) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 1130504670935449612) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429613) (lf 101164197019656) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3288473613) (lf 878307491057238046) (lf 8560262136579375169606) (lf 3288473613)) (node (lf 65424633258023) (lf 7379481350381815316524) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510599237781) (lf 1130538756333289492) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576181) (lf 134149814779916) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972860937) (lf 963869282075697204) (lf 5972860937) (lf 5972860937)) (node (lf 8389140541) (lf 8265105211006091182126) (lf 8389140541) (lf 8389140541)) (node (lf 119311441764553) (lf 1098968479434702884) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304224555201) (lf 9932505108) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 17181229094) (lf 2483134469)) (node (lf 1400875) (lf 9297870661063897497616) (lf 1400875) (lf 1400875)) (node (lf 118210990497927) (lf 8265105231896812109908) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 140750777180230) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167521805) (lf 3178869) (lf 9076680879959936892964) (lf 5167521805)) (node (lf 1369129474381414416) (lf 8264916051025648255006) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 990904631520952460) (lf 140747891376140) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906480301) (lf 7305739390291907379208) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1153055660595642472) (lf 1220629)) (node (lf 7010591510958326464662) (lf 7379562415175108132908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 1130533258909286422) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 8707754992490189996044) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288063580368977934) (lf 1008906378532118582) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592287) (lf 7527172400960118521908) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 1062940781927301158) (lf 2056415) (lf 2056415)) (node (lf 3383707) (lf 891794094777827348) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3375433) (lf 130854232637496) (lf 1105927)) (node (lf 59926403964941) (lf 7822203192758487072784) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166964745) (lf 137997836484616) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 140753058881640) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3539325) (lf 8707908129171172032550) (lf 918828891447050372)) (node (lf 64325255864341) (lf 8264952079822667284510) (lf 64325255864341) (lf 64325255864341)) (node (lf 598033) (lf 1044920335231418382) (lf 598033) (lf 598033)) (node (lf 17248936169) (lf 9076770936559321677832) (lf 17248936169) (lf 17248936169))) (node (node (lf 954862087049461892) (lf 1135014320024813612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532537) (lf 8265105209906579554348) (lf 532537) (lf 532537)) (node (lf 119311441649815) (lf 13288824902) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986683961) (lf 91268994875406) (lf 7986683961) (lf 7986683961))) (node (node (lf 1351843) (lf 1008911880586788928) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 7527136373262611120182) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 129752774836272) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 1153049057888632852) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 134153707094086) (lf 13355835527)) (node (lf 1062944631225090188) (lf 7896026197850478526480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906183) (lf 1130537656016338952) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 8707502788712033533960) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 878307490117713936) (lf 140753998102576) (lf 96217938911367)) (node (lf 103915996881045) (lf 7822320294045380313118) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 747682760227078164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 81373255860236) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488007) (lf 1008901980485607470) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 9297978763947629002798) (lf 2056381) (lf 2056381)) (node (lf 5973401685) (lf 1130494776941264932) (lf 5973401685) (lf 5973401685)) (node (lf 141304224719085) (lf 140747018207246) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229502117) (lf 954875282128011340) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 9298122883533751631926) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1098979474550980664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 17181098006) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 129753378816036) (lf 1204363)) (node (lf 12416508041) (lf 1135030262339436640) (lf 12416508041) (lf 12416508041)) (node (lf 125908377247941) (lf 9298077857433082495048) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 972886381565771846) (lf 7047258149) (lf 7047258149))) (node (node (lf 9814001136676590682123) (lf 3260771) (lf 135256305746036) (lf 9814001136676590682123)) (node (lf 1071961176664260774) (lf 9298113855443775946768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7315497029) (lf 972862741059141644) (lf 7315497029) (lf 7315497029)) (node (lf 13429788191944845393964) (lf 127552476479496) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 79724123619464) (lf 918841536971112478) (lf 8707908146763358076998) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 7084360466799689891884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 747682760361295894) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 7305649320498383061004) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1261056277933637652) (lf 1135006073083625524) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 499757) (lf 7379517383576880857140) (lf 499757) (lf 499757)) (node (lf 119311374647496) (lf 140748495478820) (lf 119311374647496) (lf 119311374647496)) (node (lf 3187075) (lf 118757188632596) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 14496235568) (lf 4630814725)) (node (lf 11745468587) (lf 7084324422609508073488) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 698134917183275016) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 1130534362850115672) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 1153030367264423972) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 7084333437505344225310) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1062970472097415308) (lf 10403037198) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 7969876220142187741192) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 172037) (lf 900827139401121836) (lf 172037) (lf 172037)) (node (lf 9076653869361651826838) (lf 8265006130714777223212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1130538756467507222) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 8707908114877520871436) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1288063580368977934) (lf 1135014320695902262) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516151) (lf 9298059832039456702516) (lf 516151) (lf 516151)) (node (lf 1728667) (lf 1130537658029604902) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 9002839851673342902292) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 108864805060676) (lf 4764803079)) (node (lf 59926403915789) (lf 6715425569931664982032) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899512329) (lf 1130511267736879112) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 1130537662861443182) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080514063) (lf 3441023) (lf 1062950674377408560) (lf 2080514063)) (node (lf 93091568025198314593337364) (lf 7527091324072197799966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510190609) (lf 1071941932995690510) (lf 6510190609) (lf 6510190609)) (node (lf 15973843176) (lf 8781713103371979554824) (lf 15973843176) (lf 15973843176))) (node (node (lf 2080563219) (lf 819750800632234030) (lf 2080563219) (lf 2080563219)) (node (lf 12953526453) (lf 7084360467899201519662) (lf 12953526453) (lf 12953526453)) (node (lf 135804653068487) (lf 15570526312) (lf 135804653068487) (lf 135804653068487)) (node (lf 7047159865) (lf 108861181181966) (lf 7047159865) (lf 7047159865))) (node (node (lf 1351717) (lf 1135012667535679552) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 9298023804341949300790) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345474265) (lf 134150821412912) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490077) (lf 90170020102166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3490135) (lf 129756868477016) (lf 1122313)) (node (lf 1433647) (lf 7527136352371890192400) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 698136016963354636) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 7305577260705321746440) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206245908618) (lf 954870333050617872) (lf 1153056756886061112) (lf 783713206245908618)) (node (lf 9002857885867424759972) (lf 7822338308443889827870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 1130504671472320532) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566579) (lf 9076464693983683182604) (lf 8389566579) (lf 8389566579))) (node (node (lf 819742003734659206) (lf 819754099167117364) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 7896071250339426730030) (lf 2056383) (lf 2056383)) (node (lf 5973401673) (lf 1130504672546062372) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131228) (lf 1153030365788028942) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10846928735012479320070) (lf 1008918477656555596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630403) (lf 7896107289032050409536) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 140754334187576) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 7305739397988488773654) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 1153030366324899862) (lf 90119)) (node (lf 11745419399) (lf 1135019269370642508) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115943860034904130) (lf 8265060184905422045248) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1044942876092203076) (lf 1892515) (lf 1892515))) (node (node (lf 9731907719) (lf 3539291) (lf 129757942218856) (lf 9731907719)) (node (lf 61026049810471) (lf 7527172381168909221904) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044945627757707400) (lf 16845471756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 7305586267904576503816) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854093) (lf 1135014318145765392) (lf 8560262135479863541828) (lf 26939175854093)) (node (lf 1499191) (lf 8265096195010743402526) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623764) (lf 972862741596012564) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566549) (lf 9395634188) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675913) (lf 918833290969448500) (lf 1543675913) (lf 1543675913)) (node (lf 2056363) (lf 7896107279136445759534) (lf 2056363) (lf 2056363)) (node (lf 5973385289) (lf 1130522264732368932) (lf 5973385289) (lf 5973385289)) (node (lf 25636552814) (lf 8781695092272004923406) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 101166210285606) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 6715326490739862650896) (lf 15637717129) (lf 15637717129)) (node (lf 8412670170696942895236) (lf 9298167929425630068808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1130533262130511942) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3228009) (lf 891802890870849572) (lf 13624270987)) (node (lf 35737416622125) (lf 6641602572536254922782) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871749) (lf 1130533258238197772) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 17180983304) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675923) (lf 1008893184392585246) (lf 8707908156658962727000) (lf 1543675923)) (node (lf 135802505339063) (lf 8264952087519248678956) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 1130511268676403222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1103514964915290292) (lf 972854491231944716) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269899) (lf 954863187500105782) (lf 1269899) (lf 1269899)) (node (lf 16980123837) (lf 9297978767246163886132) (lf 16980123837) (lf 16980123837)) (node (lf 1827037) (lf 1130511269750145062) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 135249863294996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 16509747248) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 8264916043329066860560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964805) (lf 1130485978969063432) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 1130533264412213352) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787525) (lf 3219847) (lf 1153055656032239652) (lf 112709673787525)) (node (lf 16308953267) (lf 9297942726354516951070) (lf 16308953267) (lf 16308953267)) (node (lf 7449698319) (lf 1130494775464869902) (lf 7449698319) (lf 7449698319)) (node (lf 7449927727) (lf 7969885227341442498568) (lf 7449927727) (lf 7449927727))) (node (node (lf 3556941829) (lf 963864884028997667) (lf 3556941829) (lf 3556941829)) (node (lf 3825655861) (lf 8265042159511796252716) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419007622332438) (lf 16845684774) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135805122822326) (lf 82472901722126) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 999903581552459926) (lf 918841539252813888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 7896161325630509187124) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 107762541953072) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 1153029266679037972) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 134153572876356) (lf 4765048839)) (node (lf 130303739125901) (lf 7896017190651223769104) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973286921) (lf 1044920334828765192) (lf 5973286921) (lf 5973286921)) (node (lf 15503777959) (lf 140753864188020) (lf 15503777959) (lf 15503777959))) (node (node (lf 81604190059559036492267526) (lf 878288798419763216) (lf 1044953867785797680) (lf 81604190059559036492267526)) (node (lf 99517816152213) (lf 7379562407478526738462) (lf 99517816152213) (lf 99517816152213)) (node (lf 102158438002440724053245970) (lf 140747891392526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 1153056753664835592) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838659591) (lf 918829992434565166) (lf 5838659591) (lf 5838659591)) (node (lf 516139) (lf 8264952088618760306734) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 16846274670) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 135249460641806) (lf 2072827) (lf 2072827))) (node (node (lf 12148121765) (lf 954873077803057187) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231151800) (lf 9298059833138968330294) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668568) (lf 1130511270958104632) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490079) (lf 108861718052886) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 91270471270436) (lf 1204357)) (node (lf 15503515783) (lf 1135023662652096579) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115943859833552900) (lf 9298113881832055013440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1130534361507938372) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 3440993) (lf 130857722298476) (lf 110510650499205)) (node (lf 91277957943849737030778894) (lf 9298059812248247402512) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 630859) (lf 85221546786828) (lf 630859) (lf 630859)) (node (lf 68726792478797) (lf 90169080578056) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3288473615) (lf 819744752982736926) (lf 1153040265016705092) (lf 3288473615)) (node (lf 65424767508519) (lf 9298167906335885885470) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1071941933398343700) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 118756651761676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972877321) (lf 954862082686738484) (lf 5972877321) (lf 5972877321)) (node (lf 4362575925) (lf 8265060175009817395246) (lf 4362575925) (lf 4362575925)) (node (lf 794713) (lf 1130533259848810532) (lf 794713) (lf 794713)) (node (lf 210014640652350) (lf 1153003977911222292) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 129753513033766) (lf 2483101701)) (node (lf 127554490237064) (lf 7822131135164449013776) (lf 127554490237064) (lf 127554490237064)) (node (lf 5839052807) (lf 8265105227498765598796) (lf 5839052807) (lf 5839052807)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020005387) (lf 3244397) (lf 7305793448880598712356) (lf 3020005387)) (node (lf 1369129474381430828) (lf 7527046288075924013086) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121509793800333) (lf 1130537656284774412) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 7305658325498614562824) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 1135014319085289502) (lf 9076897081329353392216) (lf 12013723795)) (node (lf 135801968418983) (lf 7896026213243641315372) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 1130522263792844822) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 8707691942095406694412) (lf 974951) (lf 974951))) (node (node (lf 19059408908) (lf 963877534855512118) (lf 19059408908) (lf 19059408908)) (node (lf 1564735) (lf 7896071253637961613364) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 1130522264866586662) (lf 1810587) (lf 1810587)) (node (lf 3482023) (lf 8707601874500905631764) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 118759604551736) (lf 13221666949)) (node (lf 59926672416811) (lf 7084333429808762830864) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047028807) (lf 747682759421771784) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 1130537662458789992) (lf 7986798663) (lf 7986798663))) (node (node (lf 918813498284261508) (lf 3441021) (lf 1153030367398641702) (lf 918813498284261508)) (node (lf 64324987412517) (lf 7527082316872943042590) (lf 64324987412517) (lf 64324987412517)) (node (lf 794701) (lf 891797947900542990) (lf 794701) (lf 794701)) (node (lf 131407344877742) (lf 8560262102494514708488) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 98966046916740) (lf 1008900880973979692) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543157) (lf 8265060173910305767468) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881991) (lf 16845832248) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913337) (lf 9076473702282449567758) (lf 7986913337) (lf 7986913337))) (node (node (lf 319523) (lf 963875884313002048) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 9298122882434240004148) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 138003205521456) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 9076770943156391444500) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 127556637229126) (lf 13355786375)) (node (lf 130304812884109) (lf 7379517363785671557136) (lf 130304812884109) (lf 130304812884109)) (node (lf 119310502125765) (lf 1071941932593037320) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257865) (lf 1152998479547695112) (lf 15638257865) (lf 15638257865))) (node (node (lf 96216999387271) (lf 810737552788455440) (lf 140753058463792) (lf 96216999387271)) (node (lf 101716973625493) (lf 8265006123018195828766) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 16845537300) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 7305550241306580729868) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488019) (lf 963865983540641827) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 7527091332868290822190) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 2097307) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208915598835772) (lf 882783596853985294) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 15369412773) (lf 1008916280780783688) (lf 15369412773) (lf 15369412773)) (node (lf 140750441906360) (lf 9298077847537477845046) (lf 140750441906360) (lf 140750441906360)) (node (lf 827427) (lf 1130531062167699512) (lf 827427) (lf 827427)) (node (lf 3227941) (lf 130851950936086) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 108862657576996) (lf 1204359)) (node (lf 12416508069) (lf 1135024764781297750) (lf 12416508069) (lf 12416508069)) (node (lf 125908377215173) (lf 7822338331533634011208) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 1130538759554515012) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3162467) (lf 134156391448686) (lf 1138699)) (node (lf 131403384938639) (lf 9298077826646756917264) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 882790748511567884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 107761266884616) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3288473609) (lf 900806791725080606) (lf 8781623065464292442182) (lf 3288473609)) (node (lf 65424633258007) (lf 7895990184446622285868) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771141) (lf 10403102742) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 135249326424076) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5973155861) (lf 1008905283517022260) (lf 5973155861) (lf 5973155861)) (node (lf 4094074925) (lf 9298122879135705120814) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 1130537657895387172) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 101165002326036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 12348489776) (lf 4630618117)) (node (lf 3154485291) (lf 6420241635954756255760) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 9298122900026426048596) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 1044953871208480856) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3277173) (lf 7969885242734605287460) (lf 42334217707533)) (node (lf 1466419) (lf 9297933719155262193694) (lf 1466419) (lf 1466419)) (node (lf 1062962225558880396) (lf 698139315632504846) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127590573) (lf 7969822176946659196936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 172051) (lf 864785697394393132) (lf 1153056760107286632) (lf 172051)) (node (lf 9076653869361651925158) (lf 7527136367765052981292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 1130534358420930582) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 9076689873965052117004) (lf 7986667575) (lf 7986667575))) (node (node (lf 157232243326990) (lf 1008913531129298998) (lf 157232243326990) (lf 157232243326990)) (node (lf 532543) (lf 7822320306140008218676) (lf 532543) (lf 532543)) (node (lf 1826971) (lf 1130533259983028262) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 1044916484390125588) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 134152767569976) (lf 1006706695)) (node (lf 26941055082509) (lf 7895990169053459496976) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 828747552714588168) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1130534364192292972) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401540) (lf 3359103) (lf 1153049059096592422) (lf 918828891648401540)) (node (lf 64324987297813) (lf 9297969747952281223198) (lf 64324987297813) (lf 64324987297813)) (node (lf 794641) (lf 1130531059349127182) (lf 794641) (lf 794641)) (node (lf 17248919785) (lf 1153040260990173192) (lf 17248919785) (lf 17248919785))) (node (node (lf 954862087049461892) (lf 810743593928343587) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 9298122878036193493036) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 16845946950) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852597337) (lf 9529851918) (lf 7852597337) (lf 7852597337))) (node (node (lf 1368227) (lf 1008911876090257472) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 7822284278442500816950) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 138004547862576) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 9003074038853966594068) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 135253218738246) (lf 11208417415)) (node (lf 1062952877763674252) (lf 8264961079325340647440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502125705) (lf 1107970729612066824) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908965) (lf 1152999579059339272) (lf 1908965) (lf 1908965))) (node (node (lf 6420178585566483398790) (lf 900827137522073616) (lf 7969885253729721565240) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 7896107270340352737310) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 6124985642184786214924) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532423) (lf 1008913530592428078) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 7379562416274619760686) (lf 1564851) (lf 1564851)) (node (lf 6510288983) (lf 90170355744804) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719069) (lf 1153029266276384782) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526040113556504708) (lf 954875276826345539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 9298167919530025418806) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1130537659237564472) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 738672805482364950) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3506485) (lf 134151425392676) (lf 1335435)) (node (lf 15637880999) (lf 1135030264486920288) (lf 15637880999) (lf 15637880999)) (node (lf 117111747289221) (lf 8265096218100487585864) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 1130522267014070342) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3309923) (lf 17181868148) (lf 9597722763)) (node (lf 1071952929991475342) (lf 8265105194513416765456) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5167947789) (lf 1130522263121756172) (lf 5167947789) (lf 5167947789)) (node (lf 13429788191944442740780) (lf 129751499767816) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 79724123619464) (lf 954849988058570782) (lf 1153049061244076102) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 7379508371979579588652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 85222217875478) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 9002749775282748817420) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1261056277933637640) (lf 864791194952532022) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8389107757) (lf 7527091336166825705524) (lf 8389107757) (lf 8389107757)) (node (lf 123159866687688) (lf 91269867372582) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195139) (lf 127553281785876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 15570108464) (lf 9463472261)) (node (lf 11611234443) (lf 7379472327789397770256) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 1130480481410842632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 1130537661385048152) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95117487743115) (lf 3424633) (lf 8560262117887677497380) (lf 95117487743115)) (node (lf 12282405043) (lf 7527055295275178770462) (lf 12282405043) (lf 12282405043)) (node (lf 909387) (lf 16845488142) (lf 909387) (lf 909387)) (node (lf 1957999) (lf 8560172030501967134728) (lf 1957999) (lf 1957999))) (node (node (lf 434197) (lf 918828892922937388) (lf 434197) (lf 434197)) (node (lf 9076653868811560468630) (lf 9298023798844391161900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713788998) (lf 140747891458070) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 135805928259798) (lf 1153049057351761932) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 105014031999119) (lf 900825483422752832) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 7822338320538517733428) (lf 4228243487) (lf 4228243487)) (node (lf 2056395) (lf 1107976778201088038) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 9076626827968315326484) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3178833) (lf 118760409858116) (lf 1543626759)) (node (lf 90671650296583557193433100) (lf 7084360451406527102992) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745221) (lf 891797947497889800) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1108016360619688046) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 3473791) (lf 1107986671322202160) (lf 3154255887)) (node (lf 93091568025198314593222676) (lf 7822239229252087496734) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1513262256455483408) (lf 1130534357884059662) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 17181819116) (lf 9003074032256896827400) (lf 17181819116) (lf 17181819116))) (node (node (lf 3691175955) (lf 864786796906020910) (lf 3691175955) (lf 3691175955)) (node (lf 105565532897460) (lf 7379508373079091216430) (lf 105565532897460) (lf 105565532897460)) (node (lf 122609976533143) (lf 16846225512) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693418338862825528) (lf 118756785979406) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10773132750418740527108) (lf 1135014321366990912) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1441187618913452080) (lf 7527172402059630149686) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1153045214564942040) (lf 138005084799024) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 91269531746326) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1140924423) (lf 3359067) (lf 130856380121176) (lf 1140924423)) (node (lf 26941189349415) (lf 7822284257551779889168) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 698139315498287116) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 7969660047360073564168) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206245908614) (lf 963849490866135056) (lf 8560181070686570725444) (lf 783713206245908614)) (node (lf 9002857885867424759956) (lf 7896125284738862252062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 882790749048438804) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679253) (lf 82472767504396) (lf 7852679253) (lf 7852679253))) (node (node (lf 963857191810515078) (lf 864790095440904244) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 8265006131814288850990) (lf 1466539) (lf 1466539)) (node (lf 729175) (lf 882795697320525860) (lf 729175) (lf 729175)) (node (lf 9445872513900345131196) (lf 8560262105793049591822) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10847144912193109418018) (lf 1008918473160097859) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663171) (lf 8265042170506912530496) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 891820488761327684) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 9076626829067826954262) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 8707908120375079010326) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 963886874261880899) (lf 15503581351) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 9298077853035035983936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 1062957274601717828) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 3318163) (lf 134155988795496) (lf 110510650499207)) (node (lf 61026049777679) (lf 7822320286348798918672) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258696) (lf 738675560435449868) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15772246187) (lf 7969669054559328321544) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973581) (lf 774708756708950046) (lf 8707836088069808390212) (lf 1140973581)) (node (lf 31339772796967) (lf 9298113863140357341214) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308436063486509076) (lf 1130522263658627092) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566517) (lf 101164465455116) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825393685) (lf 918841538447507508) (lf 3825393685) (lf 3825393685)) (node (lf 2056347) (lf 8265042160611307880494) (lf 2056347) (lf 2056347)) (node (lf 729173) (lf 1044925283906158628) (lf 729173) (lf 729173)) (node (lf 210014640652350) (lf 1153049057485979662) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1089541) (lf 3359035) (lf 107763280150566) (lf 1089541)) (node (lf 15637880969) (lf 7084261372214724771856) (lf 15637880969) (lf 15637880969)) (node (lf 8412670172895966150788) (lf 7896161338824648720460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1071965573368102982) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3309929) (lf 1098968476816900132) (lf 13624500363)) (node (lf 26941189365777) (lf 6715389548831227346974) (lf 26941189365777) (lf 26941189365777)) (node (lf 112713566560397) (lf 1071941932861472780) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 7969732104954111623176) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 1008913529518686238) (lf 9076843038133824847960) (lf 3422724115)) (node (lf 101717107859607) (lf 9297969755648862617644) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 891797948437413910) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041811574325428) (lf 1098955282677366796) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 156134677839884) (lf 954863182198366262) (lf 156134677839884) (lf 156134677839884)) (node (lf 12685058221) (lf 7379562419573154644020) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 891803996086911014) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 17181081620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 2097200) (lf 11074117765)) (node (lf 1417261) (lf 9297933711458680799248) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 10402988040) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1071984265065775208) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552868493) (lf 3375485) (lf 7969822193439333613606) (lf 112711552868493)) (node (lf 16308920467) (lf 6715425577628246376478) (lf 16308920467) (lf 16308920467)) (node (lf 7449665551) (lf 85221681004558) (lf 7449665551) (lf 7449665551)) (node (lf 909359) (lf 8560181037701221892104) (lf 909359) (lf 909359))) (node (node (lf 5704687637) (lf 963864889196724268) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 9298059827641410191404) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748167) (lf 1269808) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 675618012652552206) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459918) (lf 954868685058244672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 8265096207105371308084) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 108862053597232) (lf 16980386013) (lf 16980386013)) (node (lf 3457297) (lf 1153030366190682132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3293523) (lf 135253084520516) (lf 9597689991)) (node (lf 103915460010125) (lf 8264952072126085890064) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028745) (lf 1130531058946473992) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266164902) (lf 140753998405750) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 774708755769425936) (lf 1098997064119550000) (lf 87420906365067)) (node (lf 103916265447589) (lf 7527136360068471586846) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 698140415546802196) (lf 14430150867) (lf 14430150867)) (node (lf 7986896979) (lf 5534662810227242549260) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838921751) (lf 918841538044854318) (lf 5838921751) (lf 5838921751)) (node (lf 417835) (lf 9297969756748374245422) (lf 417835) (lf 417835)) (node (lf 9076798002144061571222) (lf 16846323828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 17181032462) (lf 2056435) (lf 2056435))) (node (node (lf 11611185285) (lf 954873085252239432) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151800) (lf 7822338321638029361206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652184) (lf 891813891691561016) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522847) (lf 118757322850326) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 11006246948) (lf 1335429)) (node (lf 100617059360903) (lf 1135023667417153620) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 8265105220901695832128) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 1098986071620747332) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3490145) (lf 134156257230956) (lf 13490004101)) (node (lf 96218744414351) (lf 7822338300747308433424) (lf 96218744414351) (lf 96218744414351)) (node (lf 7181279307) (lf 137998104920076) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478765) (lf 91268592222216) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 26939175837705) (lf 864780749256523806) (lf 8707908145663846449220) (lf 26939175837705)) (node (lf 65424767508503) (lf 6641611587432091074604) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 1130534358286712852) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676543674628493180980) (lf 127552744914956) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5973155863) (lf 963869282075574307) (lf 5973155863) (lf 5973155863)) (node (lf 4362575917) (lf 9298077843139431333934) (lf 4362575917) (lf 4362575917)) (node (lf 729161) (lf 1071946881670430756) (lf 729161) (lf 729161)) (node (lf 17249050849) (lf 90169885884436) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 130853024677926) (lf 4630585349)) (node (lf 127555698213000) (lf 7895918111459421437968) (lf 127555698213000) (lf 127555698213000)) (node (lf 98531217821732469624815622) (lf 9298122895628379537484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 1107994370387132486) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167489035) (lf 3285391) (lf 8560172045895129923620) (lf 5167489035)) (node (lf 1369121227842879504) (lf 7822194193255813709854) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130305886822541) (lf 1107970729880502284) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 8707610875103090622472) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 1153055659521900632) (lf 14161207443)) (node (lf 135802505322663) (lf 8264961094718503436332) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 1044920335768289302) (lf 65426915254343) (lf 65426915254343)) (node (lf 974935) (lf 7969876222341210996748) (lf 974935) (lf 974935))) (node (node (lf 156134677839884) (lf 1008906378532012067) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592311) (lf 8265006135112823734324) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 1044926383417786406) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 7969741118750436147220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 127555697705016) (lf 13221798021)) (node (lf 24741897609229) (lf 7379481334988652527632) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899528713) (lf 1130494775062216712) (lf 4899528713) (lf 4899528713)) (node (lf 7986798631) (lf 1108013062084804712) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 9002983976757023670310) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 7822230222052832739358) (lf 31339638464533) (lf 31339638464533)) (node (lf 630801) (lf 1130512367651176462) (lf 630801) (lf 630801)) (node (lf 16040960233) (lf 8707836055084459556872) (lf 16040960233) (lf 16040960233))) (node (node (lf 116558232961156) (lf 1008913530458210348) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362543157) (lf 9298077842039919706156) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881943) (lf 13154607172) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986815065) (lf 1153003977508569102) (lf 7986815065) (lf 7986815065))) (node (node (lf 352291) (lf 963875879145463872) (lf 352291) (lf 352291)) (node (lf 864796144030826654) (lf 9298167918430513791028) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321431) (lf 127553751547952) (lf 15101321431) (lf 15101321431)) (node (lf 3490073) (lf 1153040261795479572) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 129755660517446) (lf 10134610055)) (node (lf 846771849111306380) (lf 7527091316375616405520) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147973) (lf 1130534357481406472) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908967) (lf 78074452492296) (lf 1908967) (lf 1908967))) (node (node (lf 96217938927759) (lf 878300893047848976) (lf 140753461166128) (lf 96217938927759)) (node (lf 134702591025317) (lf 9298023791147809767454) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 738675560972320788) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 7969633027961332547596) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532435) (lf 1008901980485435427) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 7896026214343152943150) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 2097403) (lf 1777753) (lf 1777753)) (node (lf 208915598770236) (lf 891790796242944014) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 15369281669) (lf 1135017068199903304) (lf 15369281669) (lf 15369281669)) (node (lf 1597507) (lf 8265096208204882935862) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 1071957876786708536) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 134150485868566) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 118758262374436) (lf 1335431)) (node (lf 11208532105) (lf 1135024762163740739) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853765) (lf 7896125307828606435400) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 140750642962500) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3195235) (lf 135255903092846) (lf 1006739467)) (node (lf 131404458745999) (lf 7896161305839299887120) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 891797947766325260) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590572) (lf 108860778528776) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035244958226898321416) (lf 900827138461597726) (lf 9076770970644182138950) (lf 10035244958226898321416)) (node (lf 65425170161703) (lf 8264925065921484406828) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307415701) (lf 16845553686) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 17181016076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5973155849) (lf 1008905279020490804) (lf 5973155849) (lf 5973155849)) (node (lf 499765) (lf 9298167915131978907694) (lf 499765) (lf 499765)) (node (lf 123709622493385) (lf 1107975678689460260) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304157438144) (lf 107762072190996) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 13153894448) (lf 2483200005)) (node (lf 7181033515) (lf 6641602564839673528336) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575462789314) (lf 9298167936022699835476) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 1130533263338471512) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167489029) (lf 3252619) (lf 8560181053094384680996) (lf 5167489029)) (node (lf 3691421747) (lf 6641611579735509680158) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097464460) (lf 698140415144149006) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 1153022668803866632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3556941843) (lf 878307491996762156) (lf 1153056760509939822) (lf 3556941843)) (node (lf 9076653869361651925142) (lf 7822284272944942678060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 1098963531296833558) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 8707836057283482812428) (lf 7986667575) (lf 7986667575))) (node (node (lf 157234323775510) (lf 1135007169977434147) (lf 157234323775510) (lf 157234323775510)) (node (lf 4228309039) (lf 7896107282434980642868) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 1071947981182058534) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 7969822183543728963604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 135252279214136) (lf 1543577607)) (node (lf 59926672416805) (lf 8264925050528321617936) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973286981) (lf 1130504670667014152) (lf 5973286981) (lf 5973286981)) (node (lf 15638257863) (lf 1130537662727225452) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3383707) (lf 972878680487821360) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 7084369466302363254814) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510190665) (lf 1062934733740933134) (lf 6510190665) (lf 6510190665)) (node (lf 140753462198504) (lf 8707908112678497615880) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 116560313360516) (lf 810743601377476654) (lf 116560313360516) (lf 116560313360516)) (node (lf 12416639157) (lf 9298167914032467279916) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 14496784472) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852597305) (lf 101164599672846) (lf 7852597305) (lf 7852597305))) (node (node (lf 1400995) (lf 1008913531800387648) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 7896071254737473241142) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 23623114840) (lf 130852286480432) (lf 23623114840) (lf 23623114840)) (node (lf 3440925) (lf 1153051256911921172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 17181491270) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 9297978747454954586128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1130538755527983112) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 81372987424776) (lf 15638241481) (lf 15638241481))) (node (node (lf 711647915559436422) (lf 918841536031588368) (lf 1153030368606601272) (lf 711647915559436422)) (node (lf 134702322458773) (lf 8265042151815214858270) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 137998641790996) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 7231790286609372577804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 1135002774548742190) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 7527136368864564609070) (lf 1564843) (lf 1564843)) (node (lf 6510288983) (lf 137999715532836) (lf 6510288983) (lf 6510288983)) (node (lf 139104664527069) (lf 7969885230639977381902) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 7527172407557188288576) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1130538758749208632) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 7231862349700968775702) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 135250937036836) (lf 1597579)) (node (lf 15637733513) (lf 6346391609265000529936) (lf 15637733513) (lf 15637733513)) (node (lf 8412670172896167502018) (lf 9298113886230101524552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1044943975603830854) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3342691) (lf 17181884534) (lf 11476770955)) (node (lf 1071961176664260750) (lf 9298122862643030704144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7315496973) (lf 1044920335097200652) (lf 7315496973) (lf 7315496973)) (node (lf 16980484331) (lf 130851011411976) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731948684) (lf 954852741804097566) (lf 1153051260267364422) (lf 9731948684)) (node (lf 93696104703966975552176150) (lf 7527082324569524437036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 137998776008726) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 747674507178983436) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1261056277933621256) (lf 878307492667850806) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1024061) (lf 7822239241346715402292) (lf 1024061) (lf 1024061)) (node (lf 123159866671304) (lf 137999849750566) (lf 123159866671304) (lf 123159866671304)) (node (lf 3219847) (lf 129752305074196) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 15838576688) (lf 10000343173)) (node (lf 15772000427) (lf 7527046280379342618640) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 698136016694919176) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1130538760896692312) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787531) (lf 3449251) (lf 9076770951952484466724) (lf 112709673787531)) (node (lf 12148170899) (lf 7822203200455068467230) (lf 12148170899) (lf 12148170899)) (node (lf 909383) (lf 738675560569667598) (lf 909383) (lf 909383)) (node (lf 909419) (lf 8707745983091911983112) (lf 909419) (lf 909419))) (node (node (lf 696341) (lf 918841537910636588) (lf 696341) (lf 696341)) (node (lf 1515577) (lf 7527172396562072010796) (lf 1515577) (lf 1515577)) (node (lf 12617969311018801217558) (lf 11007123492) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 135805928259766) (lf 9003074034455920082956) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 122606218043535) (lf 900827140743299136) (lf 122606218043535) (lf 122606218043535)) (node (lf 516143) (lf 7896125296833490157620) (lf 516143) (lf 516143)) (node (lf 1663131) (lf 1130538757541249062) (lf 1663131) (lf 1663131)) (node (lf 3490059) (lf 1153022669609173012) (lf 3490059) (lf 3490059)))) (node (node (node (lf 2617368583) (lf 3211601) (lf 127556503011396) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 7379508356586416799760) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166948361) (lf 1130512367248523272) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1130538762373087342) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080497675) (lf 3506559) (lf 1098986069003108400) (lf 2080497675)) (node (lf 101716973740197) (lf 7896026205547059920926) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1098963530759962638) (lf 1728595) (lf 1728595)) (node (lf 17181819112) (lf 1153051256106614792) (lf 17181819112) (lf 17181819112))) (node (node (lf 2080563207) (lf 878307492130979886) (lf 2080563207) (lf 2080563207)) (node (lf 516157) (lf 7527082325669036064814) (lf 516157) (lf 516157)) (node (lf 135804653068439) (lf 15838961772) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693418338862694456) (lf 127552879132686) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10773348927599370608674) (lf 918844280247222307) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197744825) (lf 7822320307239519846454) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709958095064) (lf 135250333057072) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359007) (lf 10066722838) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1140924421) (lf 3391835) (lf 134154915053656) (lf 1140924421)) (node (lf 26941189316623) (lf 7896071233846752313360) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 1130484879725854732) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 1153002877594271752) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 963877532305375248) (lf 8781541999571487998020) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 8265060166213724373022) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1130511268542185492) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 675616913140924428) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 963870386419851410) (lf 878307492533633076) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 9298023799943902789678) (lf 1466523) (lf 1466523)) (node (lf 6510288981) (lf 891802896575283236) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345000124) (lf 8781623034677966864398) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10847144907794593103878) (lf 1008918479804039244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 9298059838636526469184) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1130512371275055172) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 1153022669743390742) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 1106053) (lf 3506479) (lf 1153049058022850582) (lf 1106053)) (node (lf 12282290311) (lf 1008922877850550356) (lf 12282290311) (lf 12282290311)) (node (lf 97926681079912863791333380) (lf 7896161332227578953792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1130533261996294212) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 3375457) (lf 135255500439656) (lf 13490004103)) (node (lf 91276186993368266130636814) (lf 7896107262643771342864) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874296242312) (lf 1130493675819008012) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234301610) (lf 8707538817509052563464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 783715955963707422) (lf 8781623064364780814404) (lf 26939175854089)) (node (lf 31339772796951) (lf 8265105202209998159902) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530437) (lf 1044920335634071572) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852433461) (lf 107761535320076) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972877333) (lf 954862082686615587) (lf 5972877333) (lf 5972877333)) (node (lf 9224227824150015983770) (lf 9298059828740921819182) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288969) (lf 1130531060825522212) (lf 6510288969) (lf 6510288969)) (node (lf 25636552766) (lf 1153056754067488782) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 872488965) (lf 3391803) (lf 118758396592166) (lf 872488965)) (node (lf 101166211170440) (lf 7379409277394614468624) (lf 101166211170440) (lf 101166211170440)) (node (lf 1630279) (lf 8265096220299510841420) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1130534361642156102) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 1107975676205858852) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 7084324430306089467934) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871693) (lf 1130534357749841932) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484325) (lf 8707601867903835865096) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 1153049062452035672) (lf 10134659219)) (node (lf 135802102669479) (lf 7084369473998944649260) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1130512368188047382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1107962482066325516) (lf 2023543) (lf 2023543))) (node (node (lf 19059081228) (lf 963870386754863158) (lf 19059081228) (lf 19059081228)) (node (lf 16980091061) (lf 7527136372163099492404) (lf 16980091061) (lf 16980091061)) (node (lf 1810635) (lf 1130512369261789222) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 738671705970737172) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 107764488110136) (lf 13221601413)) (node (lf 26941055131685) (lf 6641611572038928285712) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 738675560167014408) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1130534363923857512) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 3391869) (lf 9076626837863919976486) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 7084360459103108497438) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504262753647902734) (lf 1130504671069667342) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16040943791) (lf 8707754990291166740488) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283283) (lf 1008900880973791267) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543159) (lf 7822338316140471222316) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415315) (lf 2056240) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913385) (lf 7305586271203111387150) (lf 7986913385) (lf 7986913385))) (node (node (lf 8191210140077751713934) (lf 954868679756505152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 9298113875234985246772) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 138001997414448) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 8560262109091584475156) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3342675) (lf 17181474884) (lf 10134560903)) (node (lf 130304812884133) (lf 9297969740255699828752) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 1062934733338279944) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 878296495001272336) (lf 140751984590896) (lf 96216999387275)) (node (lf 103916265447573) (lf 7822284265248361283614) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309199059) (lf 1130485979774369812) (lf 16309199059) (lf 16309199059)) (node (lf 7986896947) (lf 78074720927756) (lf 7986896947) (lf 7986896947))) (node (node (lf 30238650327059) (lf 954858789453594670) (lf 30238650327059) (lf 30238650327059)) (node (lf 1414164371881738282) (lf 7084369475098456277038) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 9076770979996205891734) (lf 16510050422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 7969732108252646506510) (lf 2056427) (lf 2056427))) (node (node (lf 15369347237) (lf 963880284506996808) (lf 15369347237) (lf 15369347237)) (node (lf 140750441922748) (lf 7896125297933001785398) (lf 140750441922748) (lf 140750441922748)) (node (lf 843877) (lf 1130512370469748792) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 127553416003606) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 101166076067876) (lf 1597573)) (node (lf 127005875364007) (lf 1008923970718318659) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 9298122889031309770816) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1130537660042870852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490069641) (lf 3514795) (lf 135255768875116) (lf 13490069641)) (node (lf 131403384971407) (lf 7896125277042280857616) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 828747552983023628) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 9127198728) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1140957193) (lf 864777994370547742) (lf 1153049061109858372) (lf 1140957193)) (node (lf 30239992635415) (lf 7084333445201925619756) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007239381) (lf 1130537656821645332) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664576213) (lf 129751768203276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825377289) (lf 963869287243235380) (lf 3825377289) (lf 3825377289)) (node (lf 532541) (lf 8265096203806836424750) (lf 532541) (lf 532541)) (node (lf 123709622509781) (lf 1130534359360454692) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249050817) (lf 91269397528596) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 135251071254566) (lf 1409392645)) (node (lf 127555698196616) (lf 8264852992934283558928) (lf 127555698196616) (lf 127555698196616)) (node (lf 127008023060679) (lf 9298167931624653324364) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020038157) (lf 3482023) (lf 9002893903664964468772) (lf 3020038157)) (node (lf 1369129474381430800) (lf 7895981169550786134046) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1062970472097464516) (lf 1130538755796418572) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980484269) (lf 140746615554056) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 1153056759033544792) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 9297978762848117375020) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 1130531059885998102) (lf 48934106488855) (lf 48934106488855)) (node (lf 974903) (lf 1153029266142167052) (lf 974903) (lf 974903))) (node (node (lf 1302559) (lf 1008906383028650038) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 9298023803242437673012) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 1130531060959739942) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 828743699055116308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 129754720993336) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 7527055287578597376016) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745223) (lf 85221278351368) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 1130538761970434152) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648401546) (lf 3506557) (lf 9076770953051996094502) (lf 918828891648401546)) (node (lf 64325255864357) (lf 7896017198347805163550) (lf 64325255864357) (lf 64325255864357)) (node (lf 794697) (lf 972862741193359374) (lf 794697) (lf 794697)) (node (lf 17248936173) (lf 8781623031379431981064) (lf 17248936173) (lf 17248936173))) (node (node (lf 116560313360530) (lf 1135001675037114412) (lf 116560313360530) (lf 116560313360530)) (node (lf 466997) (lf 8265096202707324796972) (lf 466997) (lf 466997)) (node (lf 135804250415303) (lf 16845930564) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815033) (lf 90169483231246) (lf 7986815033) (lf 7986815033))) (node (node (lf 417827) (lf 963877535526600768) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 138004279394352) (lf 15101321375) (lf 15101321375)) (node (lf 3522841) (lf 8707908119275567382548) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 130855172161606) (lf 11208351879)) (node (lf 1062952877763674276) (lf 7822239221555506102288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 110514274869385) (lf 1098963530357309448) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 7969633025762309292040) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911371) (lf 864780748316999696) (lf 140753863868464) (lf 96217938911371)) (node (lf 134702591025301) (lf 7527172388865490616350) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 1130493676355878932) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 8559928838321111941132) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 1008901984982138926) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 8264961095818015064110) (lf 1548443) (lf 1548443)) (node (lf 5973401685) (lf 747687708499165220) (lf 5973401685) (lf 5973401685)) (node (lf 1711436585663037500) (lf 972855590743572494) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 99517413499013) (lf 1135017070347386952) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1130534360702631992) (lf 843843) (lf 843843)) (node (lf 3309861) (lf 135249997512726) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 127554355527716) (lf 1597575)) (node (lf 15637733541) (lf 1135024766928781398) (lf 15637733541) (lf 15637733541)) (node (lf 125907571875973) (lf 8265060189303468556360) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 140754334285892) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033271307) (lf 3228003) (lf 17181818990) (lf 5033271307)) (node (lf 855780147877691534) (lf 8265096187314162008080) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551710733) (lf 1130512367516958732) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 118756383326216) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 79724190736521) (lf 918821190502998046) (lf 1153040265150922822) (lf 79724190736521)) (node (lf 65424633159703) (lf 9297942734051098345516) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 738675561106538518) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 6789140486433576091660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1261056275651919880) (lf 1008913530995081268) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389107765) (lf 7084369478396991160372) (lf 8389107765) (lf 8389107765)) (node (lf 123159866687700) (lf 1130538757407031332) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162371) (lf 108861583835156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 13288128560) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 6715389541134645952528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 963880284776317062) (lf 9298167937122211463254) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 1071975468972752984) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167751181) (lf 3375481) (lf 8707755005684329529380) (lf 5167751181)) (node (lf 7717969971) (lf 6715398556030482104350) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 1130485979371716622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 7305793433487435923464) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704425491) (lf 900814494413422636) (lf 1153056760912593012) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 7896071249239915102252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 1130537656955863062) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805995245751) (lf 9076770938758344933388) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 157234323775502) (lf 1135007172595253302) (lf 157234323775502) (lf 157234323775502)) (node (lf 4228309023) (lf 8265042163909842763828) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 1098969578946330662) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 8707691946493453205524) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 17181376568) (lf 2617319431)) (node (lf 59926672416781) (lf 9297942718657935556624) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028805) (lf 882790748243132424) (lf 7047028805) (lf 7047028805)) (node (lf 15638257831) (lf 1099009161364930670) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3408255) (lf 1044936275599491120) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 7379517371482252951582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5167980561) (lf 1130533258372415502) (lf 5167980561) (lf 5167980561)) (node (lf 140753462198504) (lf 1153049057083326472) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1237015) (lf 819750793317302307) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 6715425586424339398702) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 16846094424) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852466233) (lf 107761669537806) (lf 7852466233) (lf 7852466233))) (node (node (lf 1466531) (lf 1135012670153392192) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702576) (lf 8265006136212335362102) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345490649) (lf 138004682096688) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473693) (lf 1153055654958497812) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 127557845188696) (lf 13356032135)) (node (lf 1062952877763625100) (lf 7379562399781945344016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906181) (lf 140747891343368) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908937) (lf 7231790284410349322248) (lf 1908937) (lf 1908937))) (node (node (lf 783705509597364358) (lf 954842291477438480) (lf 9076770962947600744504) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 9298059819944828796958) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 828747553519894548) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 7305577262904345001996) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 1135014320159031342) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 7822284274044454305838) (lf 1564827) (lf 1564827)) (node (lf 5973401673) (lf 828752501791981604) (lf 5973401673) (lf 5973401673)) (node (lf 139104664527037) (lf 9076689875064563744782) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 56628540203047) (lf 963882483530252364) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 7822320312737077985344) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 140749837656120) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 7305658333195195957270) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 17181212708) (lf 1335443)) (node (lf 12416491657) (lf 6420178585559972954128) (lf 12416491657) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 8265105225299742343240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1130531063107223622) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3178857) (lf 828752495148138532) (lf 13624254603)) (node (lf 1071961176664227982) (lf 9298167898639304491024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 1130531059214909452) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 134149546344456) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731948680) (lf 954849988058832926) (lf 1153055658313941062) (lf 9731948680)) (node (lf 93696104730989123407757334) (lf 7822230229749414133804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 1130504671606538262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980596) (lf 828739301008605196) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302683) (lf 900819985864613942) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 7896026217641687826484) (lf 12953559221) (lf 12953559221)) (node (lf 680011) (lf 1130504672680280102) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 130851816718356) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 15972810800) (lf 11074084997)) (node (lf 11745452171) (lf 7822194185559232315408) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 1130481580922486792) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 140751985139800) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835723) (lf 3539321) (lf 8707908128071660404772) (lf 112711552835723)) (node (lf 16308936883) (lf 7895990176750040891422) (lf 16308936883) (lf 16308936883)) (node (lf 581647) (lf 1130493675953225742) (lf 581647) (lf 581647)) (node (lf 7449960495) (lf 8781532959386884407304) (lf 7449960495) (lf 7449960495))) (node (node (lf 5704425477) (lf 954857689941966892) (lf 5704425477) (lf 5704425477)) (node (lf 35737953558581) (lf 7822320301741961707564) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419557713788950) (lf 16845668388) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 135805928128694) (lf 81373390077966) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 855771350710796430) (lf 918839888039215168) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516127) (lf 8265060178308352278580) (lf 516127) (lf 516127)) (node (lf 9224371956932425629850) (lf 140748629696550) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 7305793440084505690132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3244369) (lf 129755526299716) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 7527082309176361648144) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 972862740790706184) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 140753461534830) (lf 16577781959) (lf 16577781959))) (node (node (lf 2080497671) (lf 3539327) (lf 1062958370958917680) (lf 2080497671)) (node (lf 101716973740181) (lf 8264961087021922041886) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 1107970730014720014) (lf 5839167571) (lf 5839167571)) (node (lf 17181802728) (lf 1153052355618258952) (lf 17181802728) (lf 17181802728))) (node (node (lf 3691241495) (lf 900815593925050414) (lf 3691241495) (lf 3691241495)) (node (lf 499763) (lf 7822230230848925761582) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 16846258284) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338057388088) (lf 129751902421006) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10773348923200854310916) (lf 918844286085726280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197728441) (lf 7896107283534492270646) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942040) (lf 138005219033136) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 101165136543766) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4899086345) (lf 3440987) (lf 135254426697816) (lf 4899086345)) (node (lf 61026184060967) (lf 8265006115321614434320) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874296258756) (lf 698140415009931276) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726059) (lf 82472499068936) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 1008885487811190800) (lf 9076689904751377694788) (lf 1187857)) (node (lf 9002857884217955877012) (lf 9298077834343338311710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063486623812) (lf 891797948303196180) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 64329148440629) (lf 90169349013516) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 963870385950048390) (lf 900818892459933748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 7527172397661583638574) (lf 2056371) (lf 2056371)) (node (lf 6510288981) (lf 1130512369127571492) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513899808129212) (lf 9076770939857856561166) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10847144912192639614982) (lf 1135019267223158860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 7822338327135587500096) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 972885282054144068) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 8707745990788493377558) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p37549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10b2964c8850f710ce632f806b08750cde19b837306714b1e01d8117252548f60e4923ca57f072c95f52c58aa210ea961c00b000e05e2960c00702f54afe322805f03fd10d61fc8434a57b01c421c430183d2052417ec30106d60bf295dc787257345540da52b78b824ad62e685dca567153c21a418183023e4c0c8904a8303063c0ca8f9882fb0604009817ca563426c80f82d31f494abe73a8e9f05a63a2a956d2ad1f32412c0c28fe4a55b4ab47c9818d1f114ab60c981871fbd4aae093814a8e4b17042ca85dc8e431c942fb8720a55317143c685e0900322bc40052a78e0a1c1c60552a58c7207ca951c50d0b7d4a8604d80c8a53f1b2c36c529d85fe0d6a108c3c90796084294dc3c706614a66093817a914f20bc45341df839200c412c81dea52f026c07b5295813603ca949c09b01991d0e3b187948e7f1cfc2ff8742a30b067c8c285bea523074c947c66104214a361e191e4a51703dc11d809b04e917961fb85c10b8610922f1c5e50b46178a416c8df06ce20f4416528986362364410c8bd10414a1e13782770476032a942c73d0e760cbc2b152838b9e1772940c09b019549fe0d180caa4fb139c37a527b813603d293cc1d50476008a93bd14d029549d618581fea4e70f0c1f05271802a183a937c3f100c610b2459c8ad116549b615d8386a4d7012c0a6526983a61974307526790761eca932d26514ce1c0c53052658e0a1c1c54c526381021fa63f4926191861ed2406c8b51019497e33481fd24bb20ec44f4861910a218292dc8c11011234e46988d510d14966009801901e9495e232844b18b9495611c8296a4a737cc1668d0ea4a3232c436c8bd10d9493e1fb84790082108a926c60f0eca1bbc2df524b86920d445e7524986924152463c3af07a51e9e46387a7248f22242ea48bb91961d743d4c7a91175101e1f784069deb00c401c8ef49093230442452458b5616f425852438392077a920c06701211bae3b286eaa47f0fbc30b8457080d1bae37585bea47b0b3430c803503c148ee11c80a101e548e6088810b1dcd48de38c877c81a7049c0a640cf819e00240695229a452175291ac5c7081a12c2919c3b72463057c0da522f877603840db5213875e484a38ac7150e1e183a916c72d0f0548ae1cd86930ed948a61eb9227911a223c41c41c3833e070a3bfc53f238a1f821f5c5cb0efd05563b1877d0efe1ba4317860e829f053c005815487d30fac1b483e88f3b012c20f479b800a1e743cd52258d02124a21ec0750879488e3c49221a2a6221a3e5c8bd0f9510f61fc855f0cbe10f290fc62b0839487630c81de8a33145c2cb450b8a1614642df521b865e47fa90cc65f0dd20ca43a0521785860e1a863c5c709694316862874d218d433e3ac874f219d485615d8332a4270e441eb5211803205ea907c12702fd48361fb81d1009a008a905c46d23f5482631884a90849481e11c826c99b3336c66c85bea40b480445052038c7201342104845910a2112900c8c30fd147fe3748740a3fb0b241ad51fb8caa47d2094c129070d47e609387f180920bd40a847a58f4a1fc2053c1a3014d47de05180f4886f0fe421b51f587f210e28f9c65b0cc60a628f6c3f923d947c68dd8cc4a3cf079401147dda3ce1f728f7c6bb053947b63318438a3d7074c108412b825605e28f4c12702f1479e46a8886a3cb08e414e51e38b8e14828f0c65f23bf0fe421e51dd87f2198c21e51db83a6198c10851d98d6212ca8ebc4e50a4d1f0645a87c0a3ab0e8c1f3485591aa2152455c8b51155474e374871ca3a31ab43588b54a39f170c25851cd8b8a0e9c8e5c7630efd4726461884090e3235443848598fa622223d5c7ab10b11ffe46487fea38f45844444879911e21e28e2c7a910e9470e42288850fdd47061d0919ea37f206445e87d4a37b210446188a0a377067c0d180f4a28f0ecc1de8b72915317c48a388a8a37308e414c46b584721ad40f3826ea36f17cc39e51b5a36a1d4c3aa904aa36b41343ab9076a367414c83e8759210946c61ed88cea35f06ac3b680a90d12467a8d6c6590e791ec63d888d30f1146ae1df8ad6a353454c46251a7a2c246428d2c3a107c146461ca9190a3470cec1bd82a0a34307540eb8386a33b46741ea519f847209ca8ced1430f11466e24885bea3331d8c1d486b70f01465e3a4874720ed465603680f4a3271ec440e831aa3231c143b5518fa2e20f528c6c8330fa723243e9518b86b640ca8c4c1e3074a09b28c3c391071a2d128c2c12d0385460e41988179192205a8c0c3fb07fa16fa8bfc2b505b145f62b784df0a0545ee06381ef04e945e616e9172a2ef06a43b581310dee148a8bac2bb22e708e41d28386a2e34584419516f81c2289a8b6c2b5063545ae31a842291271f9c41dc8c10fe503ee3c3914307b103e607c801101f51ebe3d7883a8f331e6444985f0a2d31e248b3c28911b620164578804900723544015165824e008a0e2c19f0389458e2728522a2c32324463515f80ca03d28aec1b722b720c48acc8d50fb9455e0db915591ba1f8e44787e2a2a723544695151815209ca8a7c3e106d60cca8a6c35922970e7c1f05149874a09ba8a3c8c1112545161eb914391a623544185141875e0e3c151913f87ae02bc3d6c83903560f6e3d687d887b30f6c1ae83d8a27b0e3c0d4513b876206d289cc48f095d) (ReplayFast.packedGroup 6 0x3fd48589219215d4e562e184aea72719ec4425391860605fa9c7c147025d4876019921ca71b1ba49a7538b8c4210229c4d38915e6057c5ef538982ca058456b51b5a36a3d3a9c3c1ff25be10b29c2c515084546d69b591b4a7070da419d538180824dfe3158420a6fb16bc2f0537b878a06fa9bcc65325e94dde160812ea6eb404c2209010a5c34b8421653738a424dc62da84b0a6df16bc2ee485f90be210a9b6c7e50b4107062e781c0a2d714748b5536b80d610da9a1c06b11794cee24880a6a64335f46bf85bea3470f1c8d1525d8936101a85ad1bd250942b692e9284a15742b485a84572155489604f84a524494c569428617006e22848e48408a5a70c0c90752d180ba4cea965c64503f9218643088a4a50b185c334525f8cb610ea91bd2df25e5487624d923ea36b12fc80950ad8896110485651b38c621082867d0170896404a862c79307d13da61e488d58b9e0712464c4bf097a3da2461c30302f92306331843a917b195421d48b5a3024d0a457c661250922b6322925e913b184c334489ba19e431244cd1b52365225e029933a911f015c975488d80be4c52442c3f725a5220e1f892ca9103018c990487f8392487243ec763246d07760e481dc83b707240ed41e183920782201c3ef080510161f7840488170fbc20541f9839607e2216c3f1085907f60e581fc83f7072c0fd483d88b64b423f2c83d0fc91f6e41e87da8f9f20f43e74829911e20a204cc88f013120be447888c8f9b223c3e642b9905e0ae23d1c82f0f451eee41787ba9023221440847a1910a1e82426c8851099214e45788528f8b22bc3e24819917a2062413c8c9104d1ef646487bc90572354415481d91aa20723cfc8ad0f3d08de45a823690bf22d442f47bf91861efa3cbc8c10f2d17c644e85f090f7226c2f84867913217c2432c8970be1168644185a090c721fc2d0482b90f61682414c8810b41209e43e85a089c7219c271481390c6138a408c86509c50d9e41583668ff720a41b347bd904e0d9a15cc81305711e7e40882b8846f1fec11b40998f7a0262002c79f00091e5e3cb80048f431e8400247a38f46001295bc58f256d4bce03192f2a57b0fe495e421183a60842952c1d1254949f63b2927c83bf187c0ef4ef5806a3bd2912c3fb24490fae3b183ea8f3b0fdc3ce536987864692904c3f72411487e1fb921e825f068409746f58eca1bd2121c1d50485124e1fd849283e707440f9441f87ee107a212c3f708491a1e3b386868efb1d8c3be477b8ec61dea3bcc7630ef110ee1fc843a858f075c16344f187fa13c20e0c19f0381071e0cf81c6837f067c0df47818ec61e029b3c39d0ed510861fb8420883b0fdc20e532f8cbe4cba8edc07723b5480e1fb9202a333172c8cc536586f60dd4199427781ca008a138c27106da09da9b1c46f23e94d8603591dea5a300dc968535f82964d7600c80c8a6b7196c8fa433988e60fe42a78338a53b0dcc1b4929ca60b18c49825359878e45d23ecc7d906ce223c4155357859205429aac49109694d4e30686030e754d4632c854d23594d3e32c873aa4bf072c13f925ea69b4974334534b82fe006407b5349814603da959c65f256521ae464886aa5a30fbc30b92d0a68f46341e8533f87e24cfa9a2c661064e47fa8eec07523b94d0e37585bf025a13c2951c07723b9146e28d92a288130fbc20441ff839607fa989c1cb0c8a4c4a9a0c3a7070d04060808080a51f01cc0e9832f251d4bfe31792fea67f14bc21652d983964b6299ec5150b3121d62d08875117a21fa99dc64525d54ce603891dea66f185c31f8668a5e30ca497847f391821fcc95f53358dd24cce330873a914f012c069480f8f76229c3344559914e1eea196c55906591ee63dc82ad110a203a998c655087e47d2962c0752589142628485bea65f0fe403a855f08754cb62e38522a657195421cc3f900d610e23e1c8c10f85496e92d82aca65303f4993c27905594c760e5931ca5df18ac9775325847e0a5a977c51525dd209646a882506cd4c8e1d282fea5d7072c975532186124bca98fc03d012114a61fc865508ea10e2292c5250b4a14a2325c0630c95108e1fb8422a63b07f4157925ba4b61fca98dc36d052d4c662fb873aa62f0f04198836b07c14c562f585e726270c240ff530587ee011c98253118aa64c3e194817c85bf0b9c16f83868c97192c96f9275839649d2986c6790d2d4c2e177814ea58b19541fc847125894c26300860300454c1e13c80f6a5bf4b7c4265305895a10822aac4ab094a16fa196c5550b7d0cae195832d070d225646188950be14c0e0e5805724eb193493a530187de00b420452ef87ee4bba97fc6e90ee21c7297ec7d30fbd498612083869083498442052fb805a15a297cc1cb0c9a0c5c0ff52f78caa0fe42388438a5eb1ba439d52ef80964bba979c1cb0c9e07fa978c5530e7d4bbe23b8422a5db145406952eb84fa07f2974c27901f94b9e02180d28c970fc4325852d08594b96295873ea53b0f2494e52e3800e005c31a851308454b868e4884aa5bf22143fc52dd8b5e12ba96dc6590e8a153630286ca8a9315342a485bea5b309fc0fe52d78c0a1c722b4c3ef0c4213dc20445678ace16b42b451ed80ee47b296ac4e50ac94b4e37486350c1d4b4627c8408a59f18d4289924ea2d70fdc8b552cd862e4afa965c64b0a72)) (q (ReplayFast.packedGroup 6 0xf242e88175038554562ff85f30e45544e24384810caa477a43bc7ab10ed45a615283bd0d8a45a2a88c3c902e206faa87c6ad096d5436a8288590ba9542e335842f08fd54262da85af0ac9541e0db87dd8fba1752a82c399015e06aaa81c201053554061038336a9ff17cc2fe86b90db153f605480d5023953ee33e8492a9f3020c08f548386da0da41019482853f18dc0f9429b853e0dd414d54f78d5a12baa7ac201066d53ce3938332a9e30d341a38b98a9df08049b2d365053153b639694bea9d721cc8b09440a9d3450c3c354e78e0a1c1c60e54d98b8a53628b3c6c522ce1e2aa72c6bb03ea0f0c14c54e389da04baa70c3a32395537e1d194dd8f220f9aa6dc3bf0f1151ae098946aa9b31e448e554d785de1c7a416c72f056a20b43c354d5848e0b52a69c32500e647a2a68c39f285d533e38294cd8e5a22ee45d9366a9971cb4a64c75d286e1e1a8f7c0d523dd201e3f18806a98f46a4a21541b8b82506aa62c2010531530e3c783e8a9830d8416c54bf89be15bc29f54bd8b9a1782a5dc20d253552e635586a10c1d52de37b9366a96b1cb4a59c3b30f0d52c64689440a95f1aec33386d6a95b21e429f54ab86ae0f82a54c72f0eb9529e26f856f0e5a140c4698786a94b0efca3e545f8752517aa51c5c30bb902ee06080baa943078c17b40bb8176008aa4fc1e3044d527615d82faa93716bc25a54998c62108aa4bc72702ae0cdaa4ac2070661524e3859478a82f1d74a0b876aa9230f4ca47d1710ed952362da84b4a91703140905479872e51e2a44c8210fc1517e2e2945ea90f13a40975485841a520e0758296a9031f6c43748bf8f5e22faa2fc78d28bd51fe3c685e2a8fb1cb43c3547b918a46420dcc0e1037151e616c881928ef232c3b55475873a1a243b654738ee209baa38c1e305f151be1d0942ea8db13942b1546b8dee0beaa34c72d0e5e2f7aa33d36f096951961ce876ca8c701bc01154618e061c145d9545f8d5e472aa2ec6b128b7031413954598e5e0c6aa2bc2ef0e4150c639a82b5286151561d1942ea83f0f2ca0f5453877e455c3c354518cbe10d2a27c0a90d1209caa26c6c50f11512e09d81a8a893469c46b40a58b7e09cc05286850925511e17f837b04dd511605481aca8871c0c3b554418e064d9aa1fc3ff02621482a1ec8790f1550ee8d4876aa8731d74a1bc7a911b150d626f878b286720a446e44ff90da13faa18c82d0f1550be1e183e6a85b0f0c14e542b88521502a14c7350f0d509e3978165063550968a9942387721cbc3c3426185960982a0dc5cd283550860a281aca83f03b446a541d8b82177aa0dc58f0bbd5066076829ca82f1ea4465487990f2237221cc65f087150563938786a8270e5c8c8813b119e0f6c0d45411892616faa07c7d30f9150360ab87270669502e1a78f049fef080414b4eab80ea10da740cff71d56018c0308e809d573fdc755805f1d053fde02a805700b23fdaa04c62527754d0e23a9342a2cb01b48b254078c9e07f29a0c7230e3a0aec9a05405a7760434931540381360342a00c06f267d1fc628b87f0a7ff00ac086926327d94ff62e881c2a7f719149fcc6190cd14fde038935aa71713f49c553878a560c0c9c353db8c724f6a9fac7e903c13fce3128ff2a7e717440e253f1808e107a9c2c46b27094fbe2ad91dea7db18649dd53eb8c72013421253e990660f529f3c64308a600ac9f2c619101d4f8e3418242a7c318142fa8722a7bf186431f93ab27750406013805302014f762a8846b11814f6e0268422901f203c04053d98a9615142df53d78a2a1e728b5c04b22d54b6632492d8a7a30b3c9e853d580ea47ea9e9c625080d4f4631181e0a4bb189492e4687891e1a1a9e7c2bb06694f3632a92bca797192402b8109050a4f2604093c7a4ce07f29e2c44b0cd14f0e1e0914ca783017444992ea8a1f143c2a451bd880e46f4334539980ca045c04d9398a77f01949dec11701214eee018825324854ee601b82cd03c14ede02f830903fd4ed62a8936aa76721b443153b1874a467a9d7c0c509654eb61e1914ca75748044508668a753198c9b153a78b8214849d2c5ad0bb94e8e031864f25b14e8627c8408a73f189492191c308114e765438161144d4e6e0358528a6af00e430c86691142472490084072486125412292c69fe700e420481e109e64d5a25cc6451fe512ce25985a709714e4641d939925e600649c850af806e42ba9ccc64f00c620ec98381fca72f1ac436c533f852619748f54277824e09dc94c50b5a16a487299ac4ef0de204ba288c8a12392133491f45098a22142290dc061267d42c6330921a8eef1ba43bb871e84c7098c33f90b0a6270f041f152d38baa209c44451ff858649f280bc2410c1d1fce3f982190fe6087480790170e9e1d5480e9335203546d628e8424a1630274121500b878a0f9a3f9cf4f097e402c8da87f308ea404a7d3c51f02a11fce8da87f3202a11cc80947f3a36a10fc2b691ff216211fc03590170c8a1d343a98fa70fe64b4441d889f250a404290cc499247d47fe80b8759201d42c68da846f202542be27c8404a15b017c98950a787860f92850c65b23bd3fd62e085208fe7191485090a7214a4a1432f91ff113e0c0c3f94ff3a15a4b427d3c64500ba1d343a98ff50c2e19a4450889f239220ec41e92d103fe3e9c9698ff29feb) (q (ReplayFast.packedGroup 6 0x9e4aa88c4f196931be0898c991a760fe463d8c850c3200ac63f87b52592472490088a503c24fec64481d3195219a4649863f0c8211ac6528c6f0a9e497a654c2c9190a00ac30c836f0b56102499b928509e61c1c652863d0c8232a433d86cf18de05543904c7f8102015463f4c7b9a760fe40d081a303a2008c0248c7b030631feaa88c7e9a7706840d18c951a76190c02c920d192600b4a9a4d3b990a3254658c05927cd32b604080591aa131ce2a791de8ad3153c9a2404f9a8a07b40d081a3009e15a461c8c57241a311c9ef8c6b0d9e31da629c04b255515a66a2856d03da06840d187590ea61d342b4920d18de314c6548df11b224ffc9ef805700a6395c6db8cdd064e4cfa637ccad1b2a4ffc9ef805700a6396c6dd954119bd314e0d181a1241a0fdc62992ff196236649ff93df00ae36fa629c51d18de314c6fb4c6f8a3a1ba40d181a1241a18c41b7837d0ee21c7c17b8c538342067c0c5819119ca0ca40bc45698b5616e46f08e0d1c2a15a4708404f8ada07b41ff87590ea61d3402785ab0b72314c6378c7718e615a631792ff0dd21dc4a6b8520809f07b46a287591b12013c8e488a1250a35140f687591b12013c8e488a1266e1d343a983ff0ada199c2d585b90c86191469d851f2a4e148471685691cb6397c6f686e90ee2535a716c5b30b7238b46d286e9115d34ee0f68d3b1c6215a62b686cf090e399499785689b1300b43a687530c2e1ed496491c9114a102499b84f31a76362432186451c620fe43678e651b7e398a69dce5b1cbe4bfc72b4d3580b210b22b4c18b1a75013e016861707fe20f4204856909e63524aac810d0102013c02b8db7261633c2027d559021a020402c818b0342068c0e982131a6a33fc02795569a6b067c69a555998f64c2c6544d35a9a6053c1778d34aaaf0fe40114dbf8c5e1ba497f8e5f1b7e555633d92689c6338b471892ff1c51554e193873caaa306840cf855102f5553e30b86191b8601346b953098342068c984554d8bfa1ae20f6c1ed1a89552e088849b1479551651d80b1167907b60f68d5c994304f45a34c8f812a040c05c41ed86de0e0413981ed2a8a311464780411a9a16ac2de8041096e095c24f8089022228f2647c0250b7a0dbc2d5837d1872010401f803d096e324c6508c852a963274a968225191e0bdc1a78b1caa9721fc3f7884524315516aa28c80aa9301640d1819f01fa0a4c644864f1c81551e70195471b41551624e85bd0b5612d4086825700f20dbc1c082732a89551e02b86451c8155160908a3caa8711342318e18aa83068c0cf953f852603f2a9ed201101554ee6908de11aef0c949614d178342067c0c781831aee345c1928178aa73015c96c553398f6060c63f552f8502040c156552981fa33626c4c559250932866c495291941362612982571b1137466e8828104fa36d26e8c5bd0b6616ac2dc8cc104fe3362627c1a3033e03f20f6c36f070209cc2de85ab03da37446458c4f096a35cc12c849d1c09313e6458dd106de0e0413985bd034216ac0d181d1241a008c25b8dc307f2127c30e80331b8a24f405788f52a662784203808f108e313c3dd952eaa6711142238dcd0446313a633cda104fa33220f6cc670b7a06842d581a303da095412b8c8503a2483401184b719260fe464a952d097e110463c89e1237654ae04792eb8cee120a720c1a3033e03f48dd827901fe4f220f6cc6706de0e0413985bd0b5607b425b952d1c0938861d883d49c0b06840d1893b127a008a6d8c1a1034636c47028023127a132449c4e059276132449b4db18342068c6d88023127a023c26688e69b63381449d41ed86de0e04139952b0b7a06842d581a307ee008c6d884b5127607b4702c08f099a23920f6c6090c0618340d081a303d936c60d181a107ee008c2fd85bd0b563902633c36f070209cca9585bd034216ac0d18ca118ce008c0e885fb1b12094c6d88e051c42390625a84209c4332841b7838104e616f42d58e21096a24ea710c6090c0618340d081a30162239404781ec9b630dbc1c0827303a2362465082530b7a16ac1ff84b7093624ea66ac08f0455319e1b7838104e654ac6d88ca10346067c1fb83f91c0a3884019864f00c6319c6c482530c4a490c66a87e698cf36c41fc8e2100c6193c1fb8e050066068c0cf95331c82088c633810d088e02043d98cd590764bac0fe92e919a954ce6d883f91c420fdc70286172a66211490e55338c9e22949e2552b8b7a06842d581a303a6008c1fb83f9096e54ac6508e051c4200cca998d89042a085c6338e41021a117ca9bc0590c8654d630b880eaa670fdc7028253093624f2a97c059010154ae2d585bd07ee12dca97952aaa634eac43f552f8b5616f41fb84b704aa24f4a96c49d0932324aa95c3f907ee54ac12b849d127954ae0d08c93192a321430e8213042a085c6478c39193a00b422f86430cd222848e4840909e6063c0a68c7aaa53095464241b382c206ca43ec5c9074e21f2354c0b7035507b633b822b03a2008c0f6860e8d3f1a7c354860eaa4f18c4317851eaa4b0814332552383aa074c14b550b82da05cc01151398d5a172c2728591081a542c28f91390e29159e2b3856b09ca1672a90c2f5053d547e11f829caa3b0fdc1fd84ae8d4f1a9c34e860eaa371c4438b860eaa33508c91085d4a2d308cc06d9168aa2f) (ReplayFast.packedGroup 6 0x33223dcc4bf18f117ae0d181a1241a16f42d584b103a2013c01f8023026e351464081a30342074401f8023241a3534088849b088223d4202c08f13c104de1fc8d50809f17ac5bf81371a8a013c447840503da13243dc8c57093632546238c5e8f7304dc2f58b7f09923514089804f111e10140f685bd070206842d983770b5616e40d1819f07ee48343668c5f0f724c84712825318d613044058ccb240203f40ed829903a6008c09d804b19fd1ee62de85b30b5616e40d1819f00b212f425f8d8d19b2094c07e808104f21ee262fcc6319292dfe0d081a318b6483462f47bf8f7e02e209bc1370bd73514447804f16fe101209bc1ed1a8a013c44784050b7a06842d985ab0b72068c0898137089a1164aa18c951bf64bbc9068cff2642094c2f58c6b0d9a3892635c1a3033e54bc15692e9199517ae013880b240204ec0ed41379a8a013c4478405026e17ac64a4c63897a3292623c4bf2a9231e22f5c1ed097a37c209bcd45009e223c20281ed004e17ac623813718af37ec36687b7897a382209bc1371a8a17ac1b7838103b209b4089888f18ae28f47028b3d0236012c20a8b4719421edc67f4c5787ee0dbc1c081d904da351408981a10346315c011812111c9315e1b7838103b209b46a28113111e012c208841b14762cfc08d87b7027a33fa3dbc0270346067c02c84bd280a02042f387b52402076c07e8e41028a33c46858201267d17ae6a2804f111e10140f685bd0b6616ac2dc85eb264212f43db45eb826e009c6a2811303da013c447840518ae085c6d2805701021ed43d987bf1076323c96c85ea98af016409b80271a8a044c027888f080a07b404084bd0f6a1efc64785eb842e1b342de83810b660ddc2d585b90346067c14c9528826f315c3da8d4504a6009c0f6804f111e10146318c6b097a1edc25e83f12392091401381a1034648343668e09080e17ac3108e57187a04dc6854c6ba392094c12281a1034635f49068dfb07de101c2f586211c5230f467f8137815604da631cd45009e223c631840498af3514129804f111e101462b8c6380b2015c6d282171af9315e6a28c4b804e277608980808f6f1b346c644058b7a06842d581a3193a318c70e8027022611341f880590f6e312c1298d8503a2483425884831c0627744f080ab0046012468381370f6a020209bd1c90f3604dc2024c4b993a318c70e81130f6e11342de81a10b56068c6258d8503a248342588483167a2784011804903de341c09d8bb098971edc02c844d004e068c0cf84bd0102501472287b50bce1efc6478cd11c8203f41498dac8f6f016422680270342068c0cf849b1c0648346c2825301021edc40684bf26523342447c04f111e3562623c4591b31223e447821b03da47ec2388b7f0da637dc0ca8e3e96ff2dfc0f64c399a06065467b4b7f8da631da447c88f2662223c0f686cd18de312c61c888f1a8a0e040d0836f06ee068c14c8c6b04fe2dfc906846d04da311c1298b1096ff30e42de85ab0962315c24d867716fd31be6a28113111e07b46378c8900ae37846df8c5f01021ecc41d92d91be31b346524dbf9bc231bc64480571a8a044c0d081a3241a36fc62d8ca50102499c96c4de198de223c22c84631926326497792c52a6531be447933118dd36fe4478d898d9a07b2637cd450226223c0f68c6f0d9a009c1fc81a1034636240e88023009236fc02b80810f6a1ecc8e4883b25b23824685849b215e4bdc71b4dbf9b12068c0d083f903a2008c0248cf10306064468c92c51b5136260138d891b4235bc6ccd409238649726c4c02700ae02043da87b3240220ec96c8d8d28123822637d20b111f013c6a281a1034632746318dad111e380c906822a911f015c08680270936116404087b50f66472441d84070bce223c0fe8c6f19a134ee0d0804905d6052a667c299189d317e013802d1925316e0158027190930f60249520809f07b4667867b009e10fc6a2838103420dbc1be85b9034634841fb8631241a09b469d8c39188e094c01893ed0896118408887eb18b6317c3e0865b27ee497c61e811b0a9e323c47284950c1e107435c870f0de934ee232804e999f013c0d081a3199e4834690c46508ae315a667c04f1a8a068c0cf8465187231ac623825327da04443f5880d2a5e0ab461e8279024203ca63dce37266e37fa639c83b112d31be13c8c4e809f3514622804f03da068c0cf811318de009c6398c7b199e190c02c8cb1097a12fc6c68cbd1c8203f41498d6e999f199c2de85b30b5616e499093ff27be015c02980551c4a36946658d25267e32a6192822e98ff37ec6588d7a98f7009c33385bd034216ac0d1819f241a12c42418c7b1bf612f425f8e09199254fcaa34c7b83a206840d1849b216a2784321802303d201245d8813b19fd31ce62281ed1a8a013c63786670b7a06842d585b903460fe46398c7b1b02074490680231bfe12c4243804909361484681813d182531ee9ff93df00ae014c71b8da92a82333a639c1ed1a8a013c6228c6f022631ec69e81ed1a8a31140278c6f18fe0fe40d081a303a24834011804918e633ecaa881831a4131ce63988a123924872639d337250a18f43208c731cb531fe0898c7b0342068c3678c7f0f6a47246cc920d243a385263fc0270202020402b80552aa23464aa08cb498f7094c9f693ff0fd6014c02a880d055a)))) (q (q (ReplayFast.packedGroup 6 0x5e41928de5031e4b9c67f47b79aba06840d18dfb07ee011c01187b700a24f92639cd5d0346016404087b52592480445284bd191232147048c73095a21fc12280d0990b190c6424c898c86011c7048c858c2e4f1263ccd5d004a00b40158c73097a1ede2de85b30b5616e40d193210f6e37ea639c1a31c121edc6c64c6f834633243db8cbc8f7300943dc420b841631ae6508dd48f7300b40158dc31ae61ede256843184d20342105c20b01c6358402b8d5d03464b644568c470ff2185c12292c90102009406884ad0f6d082e6d284bd1b69038e0718c6f009e0e041bb806f053201e464740e381c6082c6378c891995082e10580e3009e01445bf843108a631ac3dc802701021ecc9648849114a12fc642805100e632d44418cdf0c86357431980170cf649a466e93c498d731ac01387b898d7013c229805116fe35742de85b30b5616e404087b3107612fc6628cc125b233643678ce298b7185c20344319aba33442628e450d9e3942105c0e3009e01445bf8c5b086202043da9201041638746e2888f10fe35f2105cb7f041632c4635420b809e01e4115820b00e62dfc0288c5b1aba038c21880810f6621243da9201002a37346c28c9d19a234b4a049405098a220c70186231c8a39349c98e48886311342328e1c81c7013c03c807701c608aa080cdad1b6a4cdc6d040e380f2013c03b822d06ee01c41c0829700ea2dfc08d8c8b01c611946968d3b1a0d038e038807500ee01440808c9d1a5a33446d68c5701c5040603b807500e2067c63c8dd1143e29342188a530202058465a4101820213043d98c731b6931e600a8d5d0cf618cc00b865b0c1e01c403a807700a2366c6608cb518f2191401380810f664b2441d88a5259a19a466f8cdd8c2a1ba466e4d9b80ee04043d9883b25a23502080c1011901322e027807100ee01d400a8d5d1b3633146e68c8b1a3619140138465279604046ea87b50f664b2433d865b239220ec452921d259a370c6ee88851bb238a630a866898df31bc6ae4d078306341a70ac51d0ea63642702d1bb1bff045c0274df1834637c40274df7800e00ec0274df1a4fe378635880c881c7009c080809501c61eca6dfd26703f136c644992429b330e041b781a30196033c022826e9b13010c06447c38342068c0e98077004517be931924282cf16f42d581a3019e032402384ae81c7072c3e1883b03fa07e407185ef02ce1e5a694c4650c8a4f92681d30923e933de25f8d50989f01c46274ccf90be101a652c06f01f9328625e8dc4992b48bc649d15b07a9323e0cf812101f1322626084bf1c4920de4008836990b16f42d985ab0b72336425e8cca8af315e40b08d2898df1b3c6b54c67a84645549194c63a7da317ea9e82ac988f09fc92d92d896ff013c6a28c810206043465c8065188907b601c8625188e502209bc6432509013e2de85ab009e04dc0e98a4f096235141c081a106de0df40d18c810222087410c821504da2dfc1fc8023007a022404682f71506317c22b81ed19f604ec51a4c5f9c063614129954a96ff2dfc7018d851c3a126c01982530c4a490c2208c47a386101a5bfc5bd0b6616ac2dc88c916fe487485a88470c861e949f6932096ff37ec6bd864312c74fb430c93aa9193112c22b8dfa8f6f1edc6fd4405828a07820f6cc47192504de0f68b7f03da101402781371aa217ae23793f6826f351402785eb06de0e0413684051b1216f42d584b1026e32046a68d5908ae317a447c5bd0b6616ac2dc8c9504a64c820f6c40506de0e042f5826d009e35140f688c9111e374436689630062094c62b93ed0fd61fbc3e0884518c648746334c63822218c40208a4f11ca023c2108495191e332c020930926c5315e668827d1b59258e6b7827d1979223e6a288c906ee0e0414b840506de17ac136804f111e180c4968253016e35f44b193632489223e6a288c902220ddc1c08297080a013c0d081a3026e223c0114a4f8342068c1fb8041004523261bb8381052e10140278d45192a322463c810b04fa0fe40d081a3111e4c2401191f5011e23a2447c5bd0b5601042588089149e13240468a4c880b318c3dc83770702318c14b85bd080a0dbc2f5826d009e35140f685ab1192315c258888f093631bc6358253167a022caa54c6f98de381262bc37707020a5c46481110342068c02093090046182462b86cb1ba131be1298c6b897e32f262bc8e9011e257a464c1a10346110444780410046315c3668dd1125a094c4644c63880a0dbc1c085eb04da013c6a281ed0b7a16ac6408b7f1b12318c2588c5f089611047014c5f8222317c046808915072a0c05b8a3a98bf04440d081a318be008a631c1110342068c020802318ae317e62f8d3d04a6023c4724c5f926e094c69e4c5786de0df421f844b089252646c28e330a2614541298e491a0e0bfc169892e96ff0e041bb8cce880b0dbc2f58d4503da16cc1bb85ab07ee10146498c89190a1104031864f007212f465286cd0d9e327494288a1113e4724900883b247e21fc0fe82a309960f9c2f089d4880b2dfc1b783810bd609b42de85ab07ee12c4007804f1a8a068c0cf80f51b621014623c2531af5101624d844108092dfe1c081ed0b7a16ac1fb84b11a8a0ddc14b87b916fe37443668c471b5a3684321844b2169311e327827d1992110485a8cd096ff259424d888f897e) (ReplayFast.packedGroup 6 0x331635b83ea998302c40d54cbd8d121b6a65ac1e3045d32ce1d682a304660f441b38305050d32b6022826903e512a625184a90b7d32863179554863f190c01686170b0a15ec9708408863b0c7c1b0831c993b198c8ef85d1191f08440e14c8b80ae4b2a644c04b236931ee23d932a98e700e4312840898df019c9074c6b8b1a162c2bd8c1e841706840d1820a98af153c39f4c4f85a6078244bc2c90e41223e00391f48af34d340fe456980da03f2028c051188a15e42b487b780ca37fa2b4cd5d0ad215e43db8083087e37dc0279309260a47d46a68d55088635423dbc5791bee06840d18083011e32e43db802307f233da3dbcd4519720ddc0e9952312be09f46a045799aba37dc6f880870ad216cc2dc87b7009e2dfc03580670ac6223c2bc8dcd1b8a346c6e488970a5e2a1a2bcc5690f6e013c5bf837700d20e0403282970af2223c03585b30b72019c2b1819f18ae225c9ce8d1904fa32d244bc44b08c238622bcc06b0b6616e40338563033e29345298579143d223e3db804f00d616cc2dc856900ce158c6ae86cd112e088c447489780d6225a447c04f00d601941bb806907020a5c5bf8dd118d629345298429111d101631284048f6f35746fb87b68ad3313c2b4806b08e637dc68148c982be344a2b4c051188a15a46a884bf1c0a32e22b4cdf70ad231bc6ae838106de0ddc1be819f00d2019414b8c731912369466592d104fa042c3fb8c7b101a23241568631259e493c9828245111e14540f9821f05f532260328cb918de15a4639837700d20e040328297033e112c0858c7b810631e68b78a4c98e701946e284bf198915a62b48d58880b00e42024c6f80a231146378087009d31be6ae803b011e1eda635cb7f07020dbc519822304d9313e0288c44987300e43129242912f37146ea8065098a33123d2c6b10195014602885699aba1b4c6b54511802e49c2202c4072386490a071c6252771014603c8d5d01c6014421f93051a423562105c1d1008a008a028c0511ab10406083808080a3082c071851100a2001c0238043008a040444b8d45189e55046358617080a4cdc9428d8d1a1619040c78e5b1bda0c9c94882790ad2210c423880d0f4a0abc0f083cf23f915a699b938b107a395c2b48c7a880b001c0cf88a1114a472490092c90812020402a840519ca35dcaa88c38880b101468b4c6b833e35ec67d86191c1218fc33488a1240248f40c1953a989f001c0238897008a010c1fc8d5d18d635ec67d8cc90c32014c04087b52592480445281e10cd20b4c320863f1c1a38446278e0898d7001c44b804500860fe403c8d5d18de48fc24a811f019e091463987b525924804452887f266e4a146768641271631aa639c08100a632e2637c19f108e47243dd88a101024a1402980550c8232d466f832f258531ae6c68d951b22313e33d86e90c5e49a244bc19f01fe044c084927b198904060288007020203fc089810923e1040607180510086001c288820b0202020402b805519e23464aa881911b5104060718051008a010c023800d0a22082c96488a5112e040402b8d2882034b2445287b523920fe46ae8da1020233c433d865b27164a146db86410c5e36ec374860e912f35ec6b7884b8c2e1ee6322866880a3144410583f901c635740d081a30f861ee424a84ad18d6212c02880810f6a1ecc8e4883b18e648fc6bd8da103a2225c011807118dd01460d081a300a2015c01181d11add212e07185110f7231ac10583f90f86313c4254c6b9aba068c07f8113019231ac8e18c72989f357425684950f6a4b248e488a5247e4fec6d047b984160fe43e1851101c6068c068927f048a03fc3dc887f0fde4b24425c08100ae35023dcd27f01fe35740d180d104d20fe43e18d731ade015c32280810f664b2441d88a5112e4b2c94287b88a23082c1fc80e300f235740d18025005a00ac01487c30a2218c42569305084a034423582691b02385467647b998de09e462745119af633ec319826903e60bac116420b81c601e46ae820b0a221ee4012802d005600a442584ad1a99212e0d180d104d235ec6768631260a109428a84848f731ee4089884b0f6a32b2425c1131aba16f42d985ab0b72068c8e492011096353491f849501a20914134887f2a6e4c82425c11300f235742de85b30b5616e40d18631095a4c1421280d1090a144c122826910fe4c846c880590c861854040855927891ee600380470086011463c87b9092a030c42591c918b637ec6bd8c7f822632c263cc0450086001c12280c11096480443f8d3c909731e40d0819f0f6a212c04081071aa2190c216852b237605ec6598183196931e60d1819f00b2015c0298da519960a4c07947b9808a010c023819f019e03fc3dc87b50102016402b805519fe3694692818f1aee37923dccc7f2402472430b84092a6e33fc2028d7c8a2335740d18dc500b2190c28887b901021ed496491c9240222946358c7301a2553c3344c73892a12b491f8dc298d73574122826910fe35ca3dcc1a30f7114466ae81a301fe1444012802d019612b46e1451181fe35740d185110196032424a84ad048a09a46e1923f1ae6211c3d2887e8a23011c6e186430a224a12105c20b022631aa3dbc1a31bc2032a105c0e30342067c10581d318f231cc712863f0f6e4cdc30b88a1114a47249648409010213cc02880551a4a)) (q (ReplayFast.packedGroup 6 0x194caa480670dd218a401e80230c1e068c9e55581874a0f845bd81e30452089c07f83492066408c13e827f1eaa4144366867700ca54bcabfc03b012155f68a98784aaf70e1c2dd80a6aaf3194c39e54b1873a06a43ed94b0aaef13c42df55758fc623746aa5573877e36dc0b492b8aae30ef4a3e53e5873a1a24358876f27ca300aab7c7871a82235aab6c06702fd55ae5eb834920ad4f4e1ce93d2aad300ec136555b84720a5c8dc80d50d76556c0db5567878a0f82ab2c1f10d8e1b24ab28de4aac31a8460893c32ac22c2cab18bf2aacb1d9493355638e5e0364a2955618d423044aafc3c52299557609882feaab74554a6d549582e25252aacc35120651a861e786a0a2e70f2c8b941f18d5607c2a44c17506694e160af831aa70346241bd82f6a56701fc2c6819ca463055c19d4ce3893a1db2350d46b0d42338c68dc3c704720e940f18355040209bc8dc86cd0451338e15d82a7074a2e540f1835507220be417b86f702624aca350c3a5270208e46718a1914362fcca44838f075a078c660826f0fa21a2435586a122b2014468d83cb2461338e9c08239074a338c1c886890d621db446788d107b61ebc9c29557875a0d141ea555181521a24a035381a8d60a9c8d58b9516de0d141c881e3074a0f5441987d322c24e04aa786b119c948c69188b0aaa9f06a49b3923d826248f2aa5c1650e6a0c72aa4c2bd024e0bdaaa3c38f07ad550e1bd82feaa830e443b5553f8f2a415aa9ec7431ad954ee55890af162954de11c83a70d5e1e04a9ac2ed04dd1a6e3938d548d334d1c0d245e98d3617a434c55338d5e3392141c2830f0954be0f18270aa53078ca93c6b104e10c3e06b830eaa434cfc660550fa5fa3302a7cc0af1e0553660f482f6a9af07a417e549b9062456471b5489874a30bc3588ce287d71ab41f55471871e3302a35c7952089518e1d88e36a89f508c596540d9aaa50340da544baa060a6411f80f4a853076417e527183ae49c29e2c3b3278947bea6d91ef036d505e1ed8db4a80f1db4a02d1b11b694fbe8b087d31b6a1db4054868927614f9e2d1949aa7cb233c1ed8cc0a7bb1ac494053d3a2c21f4c1d28d411b6a1db41bd944ea7971d9c11e8386861f4564401830f10494f1646288d1061a38629dcd50515614eaea828b1486cb5414596428386ca0a0c18c53a183420af48b9539f873a4ace9c981a881e303c4959539d8e061614a0b5393a3624d9a9c5c8010fad4e166608be8a70333045c55363838a026c72f53619a821f7a9a6c71d05f94d168ad81b0a67f46341eb53318b8e3902994d15b07ad4c2e1d883511926341a97fc40d09654bee1a88f04a5ef05940cc52e980860532973c0a91b694b861bd836d0702405a965c37b06da0be2959c0ef00454a960e1918502fd4a665f7816115bd4a5615f86f490731f3441c527f868a2cb2938c2bd0045499e1d2917323420afc30752638aa611fa92fc5c7081a380c28f523fa47e1f7a187c287061e06c292ec39b2a0a46c43b65245906648fe3e99504a47b1bdc17f523b8b5616f40b384b4a473011c2435017a342405c1c3522187620eb456f5213854e0aa458a51ab875e46aa905d18d07b147f6a44831ca3e3078c11551d5a4723c0c0828f52a36b48ec94a9188a3570eb45b75179821e3c0a8b7c09b231142d615f8386a1630fdc1fc847ea15f035c0db4ff79982309a6fbcdf705fd3d2645587ea9c630e947184e6581b603645604e63847603da72fc1c3038a01b407b4e5b808e109272bc01902fd3936377860e9c93121c9b0847e9c8b08e41d2805122f209b2720c40d095d38fe05082429c6f03640db4e3383de09c2718c26f1c5b0b741c34e25854e484a059c6930165387611e86869c331ebc1ea4e15876206da708c3c9070d38360f18ce505ed38261a883d49c0b0e940f194469c0716d42574dff83d608ba6fdc239229137de1bd8274816702cc12f4df183b208ba0f8c3a503e237b611c826e9bcb1b1c364860e863f111418f4ddd8c8a22726ecc6432789375622b90b48973115c25c4c9d80ee3272627c623189d374607594f89b9b172ca874dc9872a512a6e2c3a528e1370e01c939e9b7700dc9d0481187ea2042409c3f51025138e1fa84e28573073c15c479f839e1e7a11bc1cd046d1aa61cc86a89b6f0ee4a144db5873a06aa6d6c03927a536a603194069b4b117497d4da1806e4e2a6cdc65b27dd365603392989b23154c8584d8d80964e126c2c07527b9220e1fc92b280c301844414d81878a2352656c6331959322631a8c888f870fe43e14d7d874653626bdc47b2701230603b88c09aef01349524d73877e45648a98d55036a1c9c0ab85649adf0f548c686a89ab30e542c585d510b2512a6aac3bf0f0d35061ce87d322c206a4a3593669a7704f4696c39d035134a6100929a99370ecc39694e9193534962e185da9a430e3415483d0861b45648a981b5061a1e1a68dcd190c1e1d9415f91729a33081436491b89a2f221c2ea4c9b86a20f6264ccc9b193216fa3bfc77f03690c468a9878506222092685c37506d209ba683c1610369340e1dc91aa99ff1e3c8ea4cfb8b9e1e4c2f04cf78baa48843c34cf1878e3fda676c48b0b4133961bd836b19c7078c1374cdf85320a7404d946299bb0e44a214cd986ea0da4358827299a314b47a44ccb81622fd2664c06f2521) (q (ReplayFast.packedGroup 6 0x17440e3428781fe0c440678b39169602c497d4115850e1c64182831105920adc3e293b9228202bc1cc8c09022a56329dcc0db056d44fe0578cb386a23fda401c0db02291f1618882b716722d3c1c79213075e0f5c8c6958c856f2dec144cb15071e484c1d9913e850f0c1437b8311277254cc9f780af07320b24a828115877a08cc15287d10fae1f4c1ed8803104a1f14400883305120a1c0e7811504be096c36186bf00ae187c01581e10fce20ec0ff82b71966274c3cc53ef86221bdc06d9532a7732ce45aa8b15071e484c1d7939387ae45c68b89366a6c304f42c28504a50f0f140e2516f8b8e12ba8a5c2bb17e53c9e09e94b09e3b17440ba81c69cc70f148a5430f8cbe1cf2183d15328990c161cf9567061e45bc731839f06221e3c1f583e3078203fc06783bd04660a941cc80af1e0a0c1ca8287d110060a1c9438adf060a2092183c3bd01ae2b7c9dc872f0fa2209418283071e3a3c9c9478efc9cc745bca8287d122b22b041df8e62a2df0c441cf878f162a2ac41dd83e30782513a187c39f2ace0c3a732d505100f0f6c46e430f873e1bdcac083bd1cca0c3c15d83c122de0a94119929716164f9485781f5100d4a5e9c99504a2df0c445aa93612a750c3eac086f706220ef494b8e65289e45bc9f7839b04660a9418788c5296d45be8b78b0aab0b4e2c12d544faa761f8c46e944eab031bdc18895328edf1f6c3b75533972a4e4c9d553efa7264ee2934c31124d1201e4038286a5d302bc5aa526995820efc934529786ca2b7c3e883bd250f4564857526995824eac3e891591cc739940db45e982ae0662188c3110d5e03fc2f483112332078c1d28e052b2e54ba2f4c3110d5e0e940f18ded0bd2398c1aa91ab067a54bc0548ff7871e1eb63d683d49cc70c441d281e31bda3fdc07f87170e221c640f183a52a6654bc17b826f018e4ba40ea823d0042004ca8d95850cda49a49cb45e9874a078c6f68ff7092a0c4438c93ef0ed2091416495931cc60bbc7ce8f8d0c3e07743f588ab0bd1398e9f789d113aa0e940f18ded062209bc1ba823d1cc65604104951a9fef4a1c94b835523560cf41888719071e3fdcaccd18d07a94a5e18880ff2b314a1e188871901fe4fbc0f183a51812564c60185850a321f543e5952f2b3209bc943833d06aa0dd4003819917ae055c0af929715d556660f183a52a6654bc17b959780864a1aa07d40f0339565617787191f22564e09e8c08ab2319ac36c4ff7871e56347fb558f871e563609e81a8ab1701940348296ab0b08a4113866f012155ae3b183a51c6209bc2d582ed0f014fbe9f78cff062154d609e917ca7df4fbc188837507ba1abc1d295350ef5559600780210299558e1e283e4aac30e9438b86b30ef54fbea618310a7cb0efc15d833325224aee393815725751a863c786af0dad146605881a686231a8428c831107860f2c57583c72ac62f5a6e1c39d19810c86ac287e0862314643508dc306224f941908bd704321e5439790451d4642740838cc91ec94f961d2851906e6078c1ba826f1b8a1bdc3508dc327ca55828dac6c51ec10c466e191b50f2a0c428dac6a11b8614648da83c90f2a55aa8dac3a50d4214646e181e304520dd4137822716f603fc57591b501ae3d4c7a8827f0d9a3d826e1c3590a320f049f791db078a0dd41b983a5048a03fc0f18dc504de0bdc358862f19120fa4369822f00d246d48f585ff1cca1c747ae8f591e9e3d5c279844b1b854fbe28c8375074a078c137822927971b4c1f451b580ca46d23bfc4df0efd1466ab2851904024f2c35085192ac24fbc5eb55658d424f2c28c95652ab62baaab2c6a1279627544e885192372067cab252b9877e4ae4a6d55898e5a2fba9f7c39d07721cbc9f788d70f0d4f2e1ac93caaab70efcaad554f873a4fba9e5d3690a314a4615d83308a331a8428c83592522562457552918d4214649e5835906aa2f5c3978795213a553c948558986aa319c5eb55878fc201fc2c695858f96066aaa7c6a10a320d545eb95830ba21cbc39f909c86231a8418853cbab0e5614350851906230d545eb8b7b2ac20e741da81e3074a40c482293cb04f609fc18887d1118a553aac3d5850f29501e1ce9406a82f02a4a0b476f91a21dbaac2c3590a311e963d2826cab07070c03681c4a04323148a98db6850b40847a98285207d554613f9094a52f4a5c0df55498e3a0be29e5c39d06f63394aa89188a70319b4307516f8e5e514a7a1c7d31b69146635083a501fe0f844ea89d116f656040f18e630576081c1048dc505ee3d0c11786290a322bac8da80d71cda32e47a98cbb021a4f2c1c38ee70c1e010c3749279024e0cd228cc2bb1b8a078c1178629074a0bdc35083e113a227540cf95172796303428c860f0af61ba4396907e9e871a841d28e632b02081c1f08b7b01fe08747a18aeb236a035c7ae8f550e9e514a7a1c1e3074a0aec17b8dc50d420f84a8b8c0d0a3215ec3ca90809cc7078cac083a507c22dec731822f0cae47ac0378073037e2bac06b8e6d02263d4a731c3a507c22f5c0f1958116f627444ea80ff00d2398c57591b501ae057c7a1954902f1398e8b781bf252e398c8c4516fa702078c1d295492ada17448b781c4a703078c1d2803d00764e028b7d50b24f245baac0c3a507c227444ea81e3044e08a4ac08bd705760ccc1988dc505ee) (ReplayFast.packedGroup 6 0x4bea80bd5b3291239941b283a7062256ac78280932b86568c81947c59cca1f141b24e65ab66522407f831128d6033c03d8e6507960d941d38763033e468404986ad0dee1c6438887172ade3794ad1958905c256a480b5589ab665224819553b8e5e5622732c3112a763992ae2d23325fa1aa2ae1c0af167157060848e8eab7f2bac0af8bd69ccb56cca448e652b7b48847fb48a9915220c2732d5b31cc954ee057953aab770f0c67f4e6595d62f5c1db872f06222ce47328786ab7319dc11755a98cda1b62ad1c2a9165a1cbc97d88b72b2f454ca5952fb965a1cbc97d556f98122f5c2c29559a8461cbca1c40fb875a1cbc07d53e5800e0532492d3e51249535e14e829900de49ea87cc73f21f151ae00e800f0191513ea0680c903460e1a186c3b9061a1f42a14c3bf036949fe1d387190b921e024a6c3bf036d0d96188836516aa2534a358c1086cb0d941aa927f129a1e5482282a92b722f5a93fc36506aa25341888365067a565a4a6c35906c912de2e384b70b6a149a1b2c3652b4630441888b55055255621b2d5a3129a51acad1894d252e1bdca8287d122a601ec1b289d113aa49fc15d83cb040234a4199816b0e4e1e0c35d95030532513c078494d80f60d9418895a316720ecc1c88949129a49fc15d83cb040234a4199816b0e4e52ccab788d706da1f4c8b08cf103524d9c07881310dee535a93fd5a3062249fcad1942929130d24ad45429ab4601ec1b283cb062203fc81982a917ae0ee40579505252e3c143e886f72852454c06492a129121e2293fd27f2b2d56e6a8295b7a84a1f421b2c3652b663044585831116aa56d6154838d07620d44a4d83d0ab670d64ad155ada7ca2baa1b2c36506aa56b2ad8c43f1b5956b6ad68365062256c45588aeb28d70aa4a3555b180f60f1c10093e4ab5b4f0c1b2523f8b1a161460d4365ab5a48fc19e83112b622cb45eb95b306c956c6ad683112b6156ce910918d1a4156c6a9d946b055256be6338aeaab5b0d6491f55ab81fe033ca268f04a47f568c91f8adf15d60d14a9f55a986a22f5a91fd5a3062248fc596836517ae0ecc3e982a91066551a91fd5a9247e48caad4c3b7167249fc1c895a787aa56968ad9232ab4701ecad0c39f24e5567e2178484ab3b0eb41e8559b84460bf2acbcb39165a0e44acac3b307aa564e8a19422a2bf0a6414d823f22bd56160b2815f160d560635d80d5053555ee2c884e523c710348f15567804603c411f957aa97705c4a5d556383aa074c14c544b8402512a84fc20d297601b414d4f1fa1b2427c12c8f1ea2af536c1df9156aa4703d4a91553b9562319c5965533840a0a6aa6cc7350f1549863b39260a96f0a3494d54b189ca16442e3840d0a3d52560b8816b0045522635d951ea89f07a496543138772355418981b4a16b1d9485a54298086011417e540d86f608fc064877f8086536203dc07b06aa1dfa58ac00701ed1f161d3831107d6513478a477f80f65034a1483a706221dfca278f03289a024c35682ed2b2a40f480682590f8a2c52a27c31100f61dfc054940d28520e9c19e80ff019e024caca91ab1fed513605780b116954f8e05093e2a8530c4403d877f28d650361ac807a8eff0d643bf53ef8b0a30c29dcc6e9236e1c729d5c4e50a4e148c2c89304a71713b42df52fb8dee1c643ae8585169d49fe93f8b38a5d30e341eb52698fc2484e3e58198a2971cd46db857109be0594a565141877e45648a9940c9ddf0f241994e11904a0ae42f84803857638423bfd2131dde2dea270c5710efd0a1e46e878a822b08a4117806923d501f61df8e3680f7200c08a807b09c20c4477783a7012601f414340938b96024a777c2a7054a2ce2270c80306222dec909955881271ab43c0407d873202bc119807d09c2024a4b6c8dd0fc6341a454d1531aa9200e03d83a7022a1e3c3bd8689100622a41cc80af054a08cca828947a716097a454c07b074e1e3c1f58311099a2d2a401c07b074e1e3c1f584cd17151ff63c79562851319dc116407b80f60a2418892130f8b0ebc1c7830784b60c1c418428986220a2212dc3b307ad01ee18882c900f630445bd8b39073a02bc401950483ef01b40bc407b80f60e7c08a831103ee2d549748399054a08cc04982b300fa452c5aa8233076a209203ec3990fa21ff40d2807d04b5024e1cc82f905f60764098809283ef01ec1cf8115073a07dc05782a5046654143e887d71002096c0ec82f909c30acc1de882483ef01ec1cf811503ee0aec17d839d026206a4195c7d1060b454c11ac3bd289907de188807b073e04545968349076a0c444a3894b073a1cbc18281a91b8604c417d82b3050623149b3876d0e021be4a2688d711b21ef4410823506321a5c0fb88a885070ed48a9881d05062092182c3b5060e1f4204ec23304b5024eac281a480fb04c4a14407b873e04541888b95162a4eac1cd80af0fa21f5c3ea87db22a621c440088d124d20f14a99925d288648ac38086f90d121a34a118b6f05760be40ec807b04b60d8c182407b971e045415d82fb028e0be402481311716171c3e5897312de0c4407f949500461244085807b254212d203dc09312e225b478e8b910af61cb491686c10be202740ab81970a7e01f403d84e10f45027615d819f038e0cd494885b10656085c04e8ee90eaa3bba182d47d0f0e2e443939488856f))))) (q (q (q (ReplayFast.packedGroup 6 0x5a161d99392accb15fc2ba8c32acc7471c3b5404d809a5992abbc3a72a361e028bcd66322f10af615e837f057e55dab39c1d12ce523a6b4288e905462392b42c2a9054e24b2b41c6a9154d5a060618022a71f0af49c7567f8bf6182435c554d8be65532b3ec17d025d59ee08595c0acf31c4c93e4f5ba072409c83b8f5b0972416ab3bc0d1023959d6047811eace7074c113567181a20482b37c7d30d5159b61aa822ea88f0e94a23566b8c62107272dc6311cb559a615e82feaccf599c08281091ccd599e773810f1cd95706ae08f528fbb1f740da4e2d87624572172c2e51c5959961d28047009637dab31c1110226399ab30c37b06da0bfa8bcd1791d1d597e036806f25215976035811ea05b0a0413e902cacb715f42c38a84acb317fc2f9871caa9307440eb9548a7270e449c955498c1a17ecaa44cdd99ba0e448c75657a2c248aab2ac58b0ebd594e1a48a689caf004472b51efa2a6456411c83c723dd054e009800702a54636354918d25d1594626e856aac9f172438a877cac9b06643e387c9103a1f4c18d835f2b19587e1ce87d322c236d43b680a92c3d1dbe383876eac971c14a3c563b89ca35ca4b6c6f712d9561615a963aa533561494c52bb876e4aeab1fc6370e3d5886b1f9621179958fe382963e9edb01b40bd41f78a5e3db2079c0f303ed59261a783511759591e00f817e962b002458a56458012001c07a40f38032004c0794e4da30239342df5421872a5082b21c73f21e10e5e1cb947aa86f50dc3af558987420f0cac4564189be33b2a6cc3b929b142be1de90aea5ab174496a55a3878e568ab1fc703178958f61c5838d16450e5e1cb8282a49b197c9265385a70a48ca95dc7e110424aea9c2c7e110424e12b1dc23307261ef29c2c72f25770ad41a093848a9b17fc2a6496d82620b623ffc3bf12da51f2165c3c704020efc69492bb066509763ff87bd05960972662c3a9198958e61d88c931c6d58de2e48c08ac6b04ec1a58f92aa1f543c71b552380360054a91563387520e1aae4c3952b9158c609685beac5f469c419834d07b158b60f38270a13f02a484f562b8ce64e023b7c3950ede512ab14c01b002a03cab13c019002603dab12c3410635588e2e385bf094a149ab10c7071869587e3448270a5ef15ec97b47fb82760e543fd82d4a37f46fc6e447d99b920ed415a87d8924b0e5409d89251b911bce021814a858f1bcc27682c6ab7f56fc09d8fdf2c3e3e4aaead6212baa2eb2b10c34d06862f5ab0fd2c32555569e1df95a6ac3b0b0c199561b84020f1caad5619840246761e391b89e530ecc8ce44ef89de1bd2735ce6b1d5e043c7944e6b8222044c7355617a08a3d940838ea2ac2b1d941628386ac2738643c456118032002c065560f8032032ab06d15922a647ba3c1c6bb0f05582e1a082d4ac130e2caf65607878252aa141c2b5050558161539521871e5482b01d51718191b5e33b86d6ab970e3cae55601a89e512a70cc39d1c3157fe1a595991b9157f68d88dc29c33235c46f93e31c3157ee0e881d304511dbe0a2876eabf307940638270abef00ec065414382ca050aafac2c1066957ce1e295f187420f9a141c72f050557be41d8da8ab5356a441855ed8766571a2f4c56d0bd157ae3568778abd320c48a9947c854345648a9894d29b603541504d21a2b23482af3c6770dbd0a8635d82a0abcb04ec0d255e38dee0b6aaf0d1bf0349577e1e0835707c557761528f02abb7051438382d8abb3195430742d78dee0b5aaebc4df0a0157561a38ba09e3b0f2478e55d38dd2545439e55d1878a33fa3fdc8190ff534864188d20ab9f0f1c10083572b9e1f8c46e8d5529b61c9c35d9364ab9f0d5c1df894d036a03540ab95cd99e20dec6945213a4261f52ae5c3b32b93469c41995c7869a0f52a26cf9326bf010c9af53e3873a5132147c28f27c5570e1ab83e8a5131f640d2514f84020f148a7414387721cd49448db6826b04d40a187a286cf091c1b355b3841a0a5aad6c2c1070d56ae35d922cab5345644a655a3a2b2454c8a0837b23dd562611c91af11ae1f7c8f755678cce1b7a16bc1d905ad52ee8c891a928f9524e34484b2a89f1f6c4689190a89b1f4c8b081a905a24d9aa25c395028a06a2a06c14529254de61d683d4a35f0e743e99161235d47be1df91eea5f70ad446b88d9102e20843d482d90636061c3ae52618e0a4a5a8ddc5f30e3d427e1188272a02f1f4c0d449258faa206416a47c58c521c7a3b7d1bf05b10d961ce876f1b690c4600d800d019506f62d784b080f71f141aa836500f61f141e382bb074e1d8c18880ff237606f404986ad0e221c5c1008b7f06664684492951726f24e3436c492584020f1c15d89251bca427ca2541bd81fe0c4403d83650f8a405c8dd95bb078e0aec1d38763289a56ac64091a124c20e1c6948201047e0ccc97d9517297605ac24981bd05f207a4ab3877386a227520dec7630e321dcc9c688b5037a540a97dc3512b5946ee1e382bb074e1d8c06780930e321c4438b944f281a001c9a091bb19e1405e1888365074e0faca2680ff1ccb033c78a47c5ab6652247328365074e0c443e28093289a3c0c80b838f05522d2c1d995991981405e59c8bd71806508c40386a88f8b56cc80b87c5291239941b283110dee1c643b882ed2ade568c1ec8f03207a403441a82590f52) (ReplayFast.packedGroup 6 0x13da325c21f03f213dc44d864b1aa5226e21f803f196e4f6c9208515113532de22584571bf9226e21f803f07060dc41bf863908424b3c17d945d03e5212eb858de88c97113c6ab44f78446356a0fcc22309ee07e43258e1e83f313dc11197111076087c6f582151b5e373c0fc8d2f1092018c6d492f324de4b6413c830324ea14ac96d8e468c97088c10a821f09ee373c1fc9711107637ac6d781f91a5e1d9c2dd83850b6216a40e8971b1c8e192413f81fb0c960c2c9268e4e8c9718cc36c41f98ece017c9db830925b218f40fc889d1c8d13deb8888491076087c10a876706f20dfcb79884b1142472444d83311f4e191496892cd19e61d942d885b71a3e32dc69580650c9634e427b8d270ac6018c3a292d90cb234ca27bc7670b760e142d885a903a20fe432f924d190a18cc31b8d231a6213dc69b464b9a5616c42db87270616192c2b281fb1a4e09fc8508d32a59b4b4432292cd1a3e32dcb878d3906164bcc0fd8d2704fe11cc9fb8d32ae1f0ce469380631b5249bc96c82790a564b6c69952cd8c8a1d9c679c05f276e4b340fe92d91bde37d413c8e169137085410f884b1142472444d863d0c8a33ccb89489b842a087cb8896f310761d9444d8fa703fe0c0c93a970f0cbe157c3a2570f909220ec96c81ff060607f413c873f0ece14ac216970ea4eb5c4441d92d91092087c93a8df51bde5c6c6f393b58e6a49ba93ad711107649d46b44fa7842a350a679c37f06f2085410f93b506660fe401f87670eca16a42db81d1190a183c6d1863703d636e46d08cf318de049c2a88fa6a76b0fe43b385bb070a16c42d481d10cbe0ce49268c851b5618cc31b8da31b6613dc6dc489b913610f49da570f9c2e389a9dac2152e2d226e10a821f11364ed4b8780630e9e38bab8bcd5300c6350a9dacde700c6367a44dc215043e5c5c9da971911355c6e1bc821f276a0fe411187670eca0dc42d885a903a2196c30786330dbe0f843a1c5dd0e855c669da97192e2a37d2b8cd3b506161d6471e5717842a5c4441d971703f6350ab8bc215043e5c44b79876704f25c5c6de827f1cba196c3655717843e4ed4b8ac74f0e9a37a2b79c83b2de636729dac47327695bce6e090ad1a3a1d3c6ef87591b960ce42a98dc72de61cfab88c223042a087c44f884b1ab55c262f9873a9c2f19643654c858ece1d940e883f70c72183a27bc61b09ee1264201489d84f21b2a425c7670b760e142d885a903a232141fc884b0c724934b84484b913a367c4258de2913b0fe43b385bb0eca0e142d885a903a22274926860f0cb6385c3a78e129c2f4cdc3a78e5c913b18cc31b889d0c8a1d546dc489d913a1d5472a4c85990a5c4470b97138c8619146d34e17913a4a1470386cf1c2d5c463b3876503a20fdc31c860f0cb25c22b87c74f1b795c26b84970d8eb21d346fa5709ae1237a46fa92cf0e8e37cab84c7552e125c2e3a78e3cae134b3c3a78e60990b32146f38e27266e1d543ac8dfd1c564b3c70d4c85897a37bc3aa8e59190a382c96787591c715c1e30b86151c1d333e24c861d199e136ab6ec3a32db95c160318578ae070954921570180ba09f42bc56ff8c6a458a647c325191d5bf6328865d04554dc62e393710a4d15e63228578adf70ef491786c50fc60a1ab7cc13d24265632b6bc3b32dad5bde2e783c503855bd6016861d08115bce18192f2a217442c8808455222d442e224844122155bc60328090addf00ac04056ed80ae0202937c64f24dd5bae22a844922015ba646b916128c95b9e99f913ca9d30ecca74825aadcb170428f56e38b6a169c28f56e18b5a176a9f2c01327c94f469e891c3a386102ab6fc15f076e1f72b6ec7910ef9458e2e0858f22c537de1d281e31bed5b6e44487d322c236d4a3294938152524a97ecd2d25fa06d2b6cc2b5028556a6ad483d8adaf0e442ea8cf7111222448b087af2a821d2c1ea56d587461e3c1f546a38caa10d2343c6a30d0d571e1c595c68ae715cc2ea56d3872a06a2b68c72d0a815b3e1de8cf6a29f0d5c8a7431f80b20c7ab53c38f2d4d313e01a8c4e89df0b142774d9b80ea366ab66c38100a21a241b78272a72301b49c84cdfaac6337aa18c3b9286120b61dc882c84ef01b413b4415882a4e3c011561583425852911d2230ba910ee2a8843aad970de42df56c9ad8e034275cceb908ae3b2ab63c01902995b161cc81aaad870eac1c356c1900e44f2b5fc36906695a9e1cc96a6ad7b004400380d0964f1aa459347ad871e0ecc3d656a18c565a82b5dc63508495ae68d8922aad6f0ec468356b58fa636d405483a504e60dec6a051519a8236d41bd9150ad672a0453c922b147110ee03a843aad63004400380c8acf7198c30755c1808e108272dc4ad1cb539b6ae0967b022639b2737c10b022639ba026c04d083d5abe2da85a70a455ab61d38780ad570dcc1b482f8819b006400580ccad370744b4d56a981420e1ab53c39d167559e6a8c8a22a71f13a49c742bf857e59e226ac4d52a3229aa401c19f100535be1cc8d6ead4b1abc93f56a39a822222b47c27f2d1d5a860238422ad3f1cf42b5569d871e06aab4dc1d504dd096e1c8825aad334f6c25956978afe29eab4ac68900a1135626a9693aa3229b296bc62f25ae1ae2b48c1570ac55a3e324931cad1b18ac211568b86b21e52b44d15b25d15a1e2bf8575180d)) (q (ReplayFast.packedGroup 6 0x495a030c099042e084c0308deb084e1d942d885b7063e392c3a58e4f088622bc2a981891a5d0c7e04c8217042637ac3b287632c7e0bd40c78d0880c302640308c850cc20c7c3aa87590e9e38f46938e60863f02640308c850cc2084c65b8df480c3114c32180590132084c030831f1b82378c6f986fb03d2078c942802d114222948e492c918b6020424a80ff021a041c6489293198d0c7e0308099070a0c7c3cd8e3b031234dc3a78e610aa6110a3cdc0990df60bd418f818f031234146738d910e9e344237dc7650ec658fa1c2c0611c1e06540c781891c0233f4691851723f104de17a8cac80c3026410980610eaa378a030c09904260e14229802d063e0a1c62d8da109ea04dc44f84530c86212469a852b08861d546fa8ced00c21f3c0cc44438eca4cca1c2c4530c861d9441f88491a6a1d1c3aa852b266637d213dc76504f5026604c8d42861f32b4090430b8ece1b2a0adc765061d02660ad889f107607e4185809918a2110c4d58c710e8e1d4c63a8c61070a0c0c19492bf18850e163b28c57235a31749d18c6c82b707e41858099088619143b385bb070a16c42d481d102b631641fb8639135631c430a87470cd231d4926925682b707e404c84430c8a056c638875318c21d943a38c75250a111462e827b8cbe153c39d415b93560c2a04cc30b1356110c04c883b113e056c2298cdb0886056c22980991076227c322830b135609ec7148dda84f70c2c22180990ff24b2441d889f02b6114c4d5805718963774221827b08860c2c69c86151bb109ee6ec8615195632b472a415b813220ec44f84430c8a0c2c3b2876302b61bec4d0863907ee1d9c2dd83850b6216a40e8827b0c2a38ac71d924d0e9a398237dc9ab0c8a1bec22f92848df7383c3a98e00850f185c22f930082b7026441d889f0ff24b242218645061626ac0ad828704f512363a3908e850f015c30986151bb638ac72a8465189611ac9828caa84f71194334415b861626ac04c883b113e110cb8384650f710266221846506161d943b189a11aca0c2c221884b1a8e015c66d88a52592312c45091c9113e5c1c645827b25b24b4432281ff06060ed40e5833d0e8e1d4c4ee83ef005a316c9808da10df61e6424682870f9a02640cc815b0f35336eb8387b893bb1d9470991ad1c1526ae3b287631341212e6a380570886191418592d91356044c42582ed05d6396468686150052156633485592dd9212e02b92d925a2336c31c83f70c8a07fc18187670b760e142d885a903a2212c72e924d1c4e33846258ca7195a394c6ee889f109249bc0b28d3300da2772670c7b310924b94937484b80ae4b643b287630e8e212a4eec057195a026c729920d1bba049c4528d0d259200a404049ab88864b44642864500ae07fc18587650ec619644d589dd189633846988ddd0e8e34e46cf8cad2c7e32aa6cfc7650ec658fc72a4d398c721d9c3b182ed03c6395465584ad0d7134c6221830b0c8a015c0ff92d1190a19644d589dd19c2227c42493b499c3015c625830319c232bc0898081005234441758cad211e377444f884924de14ac0b28d3900da483a4eec6450eca1d8c3d992c91092229493786690e6618544d08e609357321432c865b0eca1d8c71787471c562686176963e909758fc72c462d8cb6387a221c30b0442356a185c30b03f208b2185c66d061510e6a788bcf06862e92185c1d10c5a34ac18589ab087207e43b38765190a183c2218dfd005a11646e3876510961cec2a981951c35212e6d380571c5e4c0c3fc92c913b9110e1bc837f0886111c42583330cee0d244d0484b8886111c3b2873b0e7a14ac2a98303109606546d5484ba46e49ba221c7651b46193c4258e130e761cf429585530606110c97992df1a69212e6d1864f26061fe442680590e5a1134216430b909626ac21c81f903a23194316866d190a31641ff8d2b18ba31343b387650c1e0c2c63a8d310886355e2a9873a9a63193c03187650e764e1c39e430b989a0de41bf872706160ccc6988677134134c62208c5c9a571d9c3b283f92bb1349e31c87650ec6192a68fc75518e134063a78c74996f1d8c3a397151be6144cb2c49ab9356378c642884b0cda37aa4d5c1f9045a07e462a89ab1bce111c0e8862d0cda37046cf876707061d941bc860f196e0a646f7827f0cee258265bc6d11bf126ae3b3876503a20fe44258deb0c5a5762425c1f90cce08b224fc49f080d192e289871c887307e4116866d087111463968b6c887307441bf8379066207e4116862d08721d9c3b28c850c1e08b42d885b707f215ac1bf8379066219dc228864b109631d471784471c25212e27b830b062e347a325cc4d1b4e111c6d144f78e5a26aa228c5b10b6e0fe42b5837f06f20cc44d089e70e6a37d46de83091a71110e2218c611c36111c7004443888631642288dfc8887110c22e8c5c88731d94abc41f9842a087c0fc843f09ee192c4258439196e0dfc1bc83310b6216dc2b1873e996f0ce468092cf089632dc6f34d0186fe0de41988d01088a348c6f187650ec61d5439e8e0f0be61c740c2851719f934061bf837906621d943b18de71a4e061468087550e7a38ac2f98cf38a2e1c7265bc7551c55212e27b821f1a961d3c6b4464b83f210fc325884b11371544755484b843e07e421f864b265e13dc425864b03f210fc10f932f2e1a) (q (ReplayFast.packedGroup 6 0x25cca618a1a92e727f44cb8d5112e636868c88d9f860a23126a8cd5113fa265c68f85f90042003c3058d9f14361c7c382814b1fad367e6a894549b231abc6f64d5193fa35444d983c31a3e1804010800f0c161cf439792771f4535461e185f9001e0d5c10083e126d20db40f982990da208a24fec9fd06b2530a6a6c78f10f934e61ac83e89a630ecc6984d3786a64c4a68fcd1f0276265a68fc1311a3e34dc4fe42fb873e0bea69bc3f707fa1c6469ac5c90a4d34ce2238e989a630e2caf495ec9a5f1cf48214ce599ca371217dc2bb06a60bea693c3912aad348e1d486af0ef5347e09e8a069a2304f44fa4a0d812e04f45064d0d812e2832682c3fb07ee53da421c8430cee341250bc0971256285c39690950982514a421c8430bc61e346804cb78b8a1d8c1fd83fd196d34262e28d00996f067c65b4d058bc61e3485888431a03025c4f74cfd8a5a3f92676c5cd0ac5339e1db938499c70f149f94a11a1be428c12c8f2093ef0f0c92a484393ee11241fb884307f241624fec097143527de1fc83f71422442c4fe86d1097a27da66dc5c50b9a176a65bc5cf0b7d28461fc906893fb112c220910293ef110488349eba0b641a42238e9693cf04f41fd83f72b1a069c1cc80a923b225424c2c3cb038924562e78915097e12f48ab48e18b8654721f6c3f907da261447084411aa126161fc84411aa5238642a83ed07f60ff442185d70bb216fa421c3f910850fb61fc83f71a9e419c82c8d4d08920fb482d484388aa11048344097812e238442a83f907ee1b44369898508b231d4220906d1d2a40dc837861d04464dd401c825510865c0a4c2c3f907ee259682c84bd20c123861fc83f711c24164225905c91c3110422b906a90ab0fe41fb9067088241d2421cf4926191f0622a84491d6d1cc61d281e32a86462229ac9e71a5914ce15d83a5294113f6b5c86a8885707340e787bc83670f2c0e14163873e0aec1a98d4081730fe41fb952a812f13f404b816301723c9c4f540b98172058c0d989fc82c702e465b83f70366058c5038d4f20ce35341f6c5d90bae46020b1ccb70172058c2ca893911ae284430083f90c160fdc39d872d245a12f487f41b38ed217e430584f30e3a0fdc381906282c7164c2c88f27140d02e62658cb70172222466d40b9996e0fdc3e991611b6a519405486890966336c443915322b237244c280b909a623d205cc3f70fa636d4054916128ca1a242598cb7288227d42c889f726ce0fe430580b9098212fc87e91010da24d3c87d874721fd02e634480a907ee06cc48c957112ca03b49d88f6b04ae24f2055c39f07cd025e27e8cb70ada31d479389eb13fa336c443888922c251949b3862107ee1f4c6da80a90d1212cc24f8843115627d42c889f709a61be4696813311c21f0441f803711161ea43e5887107da02ac9868096815702ac34687970f32058c21587310a81025e1fb87d31b6a02a48b094650d1212cc6e4898510aa32dc2b683f9127a02e404a80972d6a131c415833d0a6614d4b2a819b0cce01e42414cdb8ada17524f5ccb70b2a27ac4fa49fd940e27f42e38cda99c30ecc1ea4cb787ee0fe433b847e93d7170c66d49e5893a417a4b0c58b0ba924e61ce87d322c2338c6da44fd92c227ac49c84fd13ca32dc26589e098eb126c24c940693cf46c4a3244fd92c227ac49c83f713ce416c92387d322c234b427e936693cf25842be89ea92c324e44b089e50e0624e44b089e50ed217e430583f726ce233c1ed8d2d0e3a31d483e496187ee0ff42e089610a42260637b8131273d25861fb83fd2dc924e61ce800f07ee00742b68ce113c224e447980cb016233043e987db111223442ea946513d625842ec85d72a5a320c8c0496187ee12647974939927225844f2852b0ed218042fc860b0e3a1cec381872d213125864c089390b82279c46b87ff2ae22454a0f896093cf0fdc1fe87d322c234b49b381310dee149a4c0c9390a56166a49cc56d19c227844f38ce713d6175444487d322c234b46da86a926ce519409880a912721bdc3448dc91bee2602673c58f1e4e2792670c3f719b6170c4f596db0ba9336e1fd83f72a3a12c43448cc78152501a65bc3fb07ee0ff42e3851f22de12c437b868901520d92205c4fd081532be01d92388213014c0848465010117be02c802b0bdd3216737903883db126c0f6449f8c3a127a62acc5520ee112c834452d8a5a3f8c29890728a5b14bc2968fee98eb13ec27c906298e3187cb814c598cba1b6262ac461089241aa625c5c10bb9310e30c8dd8988300e42044c3f8b8a5b724eec39d231e51924d5c46f26d51d0e2d885a90e85268602b8113188d22be2c596d69083210420345598c8a044c2ac484b84fe322a420c8412dd91f3e086805727911f363678d6c8f731974365479b99561d1c657449f8066127a37dc4df276645f21c2c7650cc2554a0fcc7491bb5026672e87471cb1018603080990426085c0e881f90c6e356c6b287551a9501860308d52863f00b490c41f98ece1d941fc967a80c301840fc838518b20c7c04c821718ca190c1098c550eca1d8c37d875518e258fc38e82f509e64c54620474f8d8a2de237dc099042e07e40308c650426315431b8d1e888719743b384bf0d960a4c61f43858132085c0fc806118ca084c62a8c850cc2340218fc099042e07e40308c65084e) (ReplayFast.packedGroup 6 0x2efc6988c2a91c31ba4b0e47738ee6127424c8f2c8ee73cd424d910487f730242b88c0c87ef08d48aa922e832f14e483440b985524ba2010c38f2aad007615d9140802f1c0ca53400f832e00843b980b9002e00740078cb701ea23b2007c00f07f60fdc00e84cd1232473c6f088e0832f00843b980b9032e238c4784097876637e2010c8f90042162c2ea88890fa6541404b81971b92278449a96a512f9025e0cb858b012e27844ed48f9832e02e44f388f0804302e42c58021071e175444487d3141a2444ac688f892230e3c0d580a903520fec1fb8cc11b9a3442010c58b0ba60084007814d032e02e44e488f1027a33a47cc8597032e025c4ed87632a3217546ac950d133a221c4be89352a2e4d648ac8911215e2572501c0ed079647924fac3bd13df1b1491149bd8796506242ac5d113090fe642c958c817302e40cb83f90ee621544de89e78b1627861a889b38baa22443d7897690ab215405c83f90ee6065c3ca89b313c125de1c78ce087f302e44bb83f8938716a42d885e093730e740d6428581aa0a1247ac58b2d9d23ce1e088f28bf30f0c8dc4285a05a0a120cbc1970bf20ff61d09606832f065c1fe87730b16546404b89b8832f17e40cb86af0f1e1b6a479c353279d181e1df8d068bf3181c2fc83fd0ee60fec1fb88f3096212cc91a85cb0d1234342be85d511121f4c8b0946513cd23cea3580b90c0d23b60cb88f513850fe60cb83f920ea1e9e25e90968c0f181c1fe84cf0ee5182e1cc958c8c0f17e4b6a8d008bf30ff43b989e10cee065c30385f90dba1b643c786b88c031e9c3b643fd8f260ff227bc3831c350ff630083f90042005c30583fd09ee168c47983a12be60f9c1e0873d02f215ac47648f389ee17142fc81970b86181c35c86da89ef17842e688f309ee273e1e094de89ef1804305873b09ee42724e1c19707f23d64481c4c120dd23d625f84bd1ec123ce0cb86010c1617842e685cf0e76285a476c6010c161cec1d0946f07ce0f0427b8017003a03f40cb83f9226a44842628f8691cf46a491548438b9e0fb61e481c2832f0fb40cb877311c21ac44d983f707f6170c258946b11e602a435d8dbc87db0fb447389c3032e1dcc3c986070c02003c00e88f511da17044fa8843139e0342421c1970ee61e4c1f4833d14060e74421856d1a3e048247ac3ed11ce23d400e800f0196270c501839d032e1dcc3c988430ada23b41f491790b820cf403c8def13e9239e0cb877307da1e4c3038601139e065c3b988ed0b82270c1f686070bf2003c00e80d10d7227bc0cb87730f2617e430583e90dbe089438e91791206239c47c80b70d261c0c79e49ef832e1dcc3c9812107d223f611286de91db270c0cb877307da1e4c421856d0c0e18042fc800f003a33ec2f086cb0b9a50bca3783e9073e034435c833d0dbe23b4112812091db005c00e80f523aa23f448194cf11d9273ea3786ca9387065c3b983ed0f26181c30083a31b9d0fb60cb877310861804007860b003a0fb44e189ef019623c405884d7137a16542c989c92aca273c39d813d0e5a3be2684c875297d27be1f688f31222065c3b989c313de38a4a2f8ddc93df0efc0cb877310861aec3e887db22b2454c0da878b0992122c4de85a10b2614dc4e748f3832e1dcc3038601283e1b2a1f6c3ed11e52456030826c87db065c3b989ef01720fb4684891493df065c3b988430ada0fe41fb878d0da20fb404b89ef071e165424183511a1a347e03c8dee92ef1e341f68d00922b17841fc83ed122a41d248cc097140523ce0cb87731232238e1c78843012e0fb448188f3196e164c471930b11f924664958097123124f6058892b876632ca48cc1970ee602c450180af28be24f20cbc92b1c9e246435d86010c0e1b2c1e580ed13c2162c9f985d30bf20fe401080170c160fdc1fe8977037e047c2d1815702fe01e472c8d1f2b76379c9e186d10e3e175423f888b0b2e1f2c2938131032d39661d9922293c3132c26789e0923324ac35d858b12320efc911491989962462727c92b09a6132c47a4cf399e60bda71ec39f201538ee1cf8d369b9f50bc365440584aa10124a8c617007246f2495c3fb07ee26cc49584af096625449d789510152168c35d86070c0236f4365898581da26124bbc0ed0389254604b8dce92571b3435889b31256025c35d895107320fe41fb84cf13de11fc2b685d52a1a488c4448903077a1f4c4bb81ab01da02a408e492b8d9a1b3c4d986bb07f20fdc04b892b077e488c2b696eb216227ba6decdbd29b6025c46b89510fa65b12715c49b09323c3a714c9350d52270a27bc72f09ed386e030826e9c2704f428c4e0b8732095c0d54e01827a3f326fec06107060dc41374a0d941a44f26fcc391245137ceb5b915b1c4137beac6813d281d37ae91383d49bd302dc78a4de7801e0074af896769bc7469c4444ddd812e276a6e7c4d31205371e2e385269b7b025c4954da3856a249268fc4cb13852756383917c92e7052c293477393aa25cc3b949d59a3e25cc4ea8d51871e34160d487d3140f20cc67049fd8cce1d824d9c5cb1a09265ea2594810a0525ce4fe8021001e052c4b989fd132e0d5c4d982b5140d34d62e48a1b8f1e1abca704a0792e60cf44fe8997072a347c50d8a0705b1286e40d83db13fa37244cb4a0787ee0ff437b87050e0e286c69a8a0692e7)))) (q (q (ReplayFast.packedGroup 6 0x1d9c3b2866d0ce6183c1c2c01f02950c2e1bc837107c21d0a155c061055635e46c982d119dd0aae92982cf05a633e20fcc06103f235d464682591ba509ee02b96ee839701846ba41c98eca1d8c31a864a8007000c6a34099acae20ca001c1cb1ada072427b838500820c2c344930523661254367849d043216ec2d885a90b6e000c64f863b08c2326413d92cf0f35000e1c18379053201842dd85b10b5216dc04c80031b0e11842258d8308864c82001c03104a60aac6d7811104fe311c15680030f7e202a155c33d0ec6350c9f687eb101a1f9c41d863f04a609fc58b81fb05560eb44ee40999c8e11842258e391c4e09ec96780988c77327c2258c96893b072c0e4830b260a35b4367849c8bdf4fb490293fa893b18ec6b18d5b27be320a185c1c9070a0c2c37f85ef043212722f7c0410b620de404881c5001e010427b87670b761d942d883790b5203b408b80e5096a07e40e18421126e2c44a4a85f32a161b1459486cb16821d1439a8e5c893b0c2c0e581c90c7613dc1c18379093a09e414c82970d7603549fb85ef04aa390c7118db30c325c122f7d157155112760e581c9070a18ec37f830b008213dc24e87610bde1f3c13e84bf1622095471147cf897e369a3b0c5ef0ec112762dd85a9277a12d40fc8b3d1abe1274641476199a6330c66b8ccd0c320954031857907ee2aa237fc30b070a0e0c2d8837900d2019c03281c7052e020c65d810b18f10c2e0e581c9070a18ec27b83830b620de4185806900d6019c0328761038e0a5c04186ff04fa1f3c12a84bf1c451f3e51980d915411bfe3e78cd28617072c0e483850c7601042f786ff01221b6444b8e431c3e187c18584bf19a5225e0e581c909ee0e1431d85ef04321bfc020806101221d8436c92cf0ece0e0c1b883790ec60dfc30c830b052e1b2c2f984230a2a0bfc3e7827d112e09542258e22912f2c5ca098b0c8f9f112c666430b81fe4b3c02085bb0b52045c25a81f90842107c2f985150f9e1fac406932706151f3e9dd81dd19560b4c63e47619b5e112c6d346ff98aa17be9ad86d8888709ec9678d970e8e364a1c2c1c9039635b403086ff0ec2225c1c28d7f0f9e1b621c2c0610bde495c11583851142480443f802b18ba12f42218c6c933f190c9fc438598864fe439583851c5d17be7218c651c3e044c30f844d0bdd225e3b084f70ece1d8c31893050d721b3c44b8e1f097a391a44bc00f112e01843b29257126e1a7c115863d040a4fe458888a10d8a48049f68ca6912f01844cf476180c21d8498286cf112e267e6bf84bd1b1d225e1298c9f187631fc64b476180c21d8408988971b16390c6588e22912f018412a8d7f097a27843e7c4bf197e08ac3b3865d05261b2a3b0c0611892095463446ff839647b4030822a83f3018437f81f91b151bfe12a8253194518b613f80270f9d13de030838306e209b498284f68393072c6ad862d1ada353c3678d630c7618fc22b86170ece1d8c4a893f9092a228444f92011872091435c862f1aca00e490081e1239231040e483ef0dfe1af43cc463b80c234fa316cd4f0b5216ec25781cb00c2225c3b0863b133e003c31680610ece1d9424c845712be277c36c8d930c1e19643a38d968c5b003c030838306e209bc3b387651b0e095424c8b3d1276110436c862d0c1d267e00785a90b7612bc030838306e209bc3b387650c7a183c4cf8d8704aa126449d499f88ae12644ef47618396225c2d485bb095e01841c1837104de1d844cf86410c8a115c24c8b3d04aa365c1c28d708ec31bdc030838306e209bc0e5833d0b620de46c3825509322cf422084550db21d8470f86bb27ee22dc0e2915329b62aaa4cfc4570c3a257c24c80610ec619a48de88a1006e4724677840305de13cc390495f8c3a00e412a9530912f01843b18d8b1c8600e4312845712be267c94288a12392480462081e109e6225a4cfc6410c8a423c1c28db292bf003c72180610ece1d9431d8e5512be18f4322860f03a636ca4afc0611b16189401c9285114247249008c410e0e07820e5c21b039507e612b8c86839735b450686d118c601841c1837106f20894369829904de072c0fc8c6d1c7227842318937142d07e603081f91b0636ac63089a11c6907e603081f9189a3124634827f04aa24b450b41f980c2118c08981f91b66362c44ac27f0c92015c9e396ee83f3285c030893712be095413f8d70839708940308dcb1b3a35d46eb8c511ba6192402b84630cf2187c65b932f1bbe07e439781cb03fe267c3fa8729112907e63b2876306aa1f140fc4cb79b96062c68e4c6387060de413d82991a8e0dfc1bc92c50676350c65b8c631ad132de9628d1498c7358c13f831712b2285e3398d2a934309544d04a0d9ada003c6a980610ece0e0c3b2837106f2089436886d30cda19cc14c826f0c1e2834226893712be1b144f08dd6941b12f463649e180c2363c12a8e528ca7194c39d49db8e5e2ca24e4c103122126763b2837906fe0ccc19886531aad18a6030876506e21d8c1bf862919e61f124bed4e728c22ee24aec4e50b1e147a49ac00f04e609bc04d91e68eff003c1e3823905764d649d081a32d9a1dfc011965f2b6524661bd836d05ed24461298c6291f3003c05e968091e33f7c74881831f250feeb4383fa8c67003c31995548417003c105804e91db002c96048e39806) (q (ReplayFast.packedGroup 6 0x4fdc86782532076112c81b4d758bf6183438f81d1256135c61cf83cf0bf6074c006801f0c1a074411592770e3e35e46b88d7511d535e61e79407133235d60e981d1255e04ec7c88f8f1f3a015c366968f1f3d35c60548120997701448d08cbb001a006c07f80c922f132ee65d800d003603fc0648d712bf60f7c0888f149ae3003400d80ff01920e7c1128d6587d21b4c30681d11e1e413c80c8d1f0f8a24bc167908c997740f465d83df2089356e07a91d49aaf07540eb83a12d365a541c34d5393261c1450c4d4f8d6e0ea4b4d4d4b874200340ea81d100361e963d2969a9a93074c00a801f03ae05ec777817e93d70a8c11a9143118d0c2e18589ea9a7f170ca334d218e6a3432641c6f705b123a6a59961f11ad145e28b844d08b23efa28bce79088239da0efcd211c6d043e1ca95fe81c703fc00680150036043c0ef80e30a2e032478288e90121320612a8f0291d319dc3aa8f0c8a2f077cb39440992fe1c144f640e3821e038c1e083c9078e03fcb1481d3001a006c0648f011dce23a478140e39a7e077c08780ff0bf6074c00681d50c1a075c0e8801b06060ccc19880c919063bfc7808c811e0a4d042798d490a2e144c7788f071dea189407187e70fde20ec42292f308123c2421f932e9a93043c07f800d003634fc0648c8103aa320c0ef81d703a60cc41c38f051e1635240c98ef09a930bcc9554d3f821e03fc006801b01923c42474c8e904fa256a0efc0ff001a006c087835506ae03240ef4cb9925e1c144a741df801a007c0a58ef10eee04ec0ef897a8eef04ec49741df85523c0a087c0af197203fc087835506ae24bc49981df0eee34fca9147779972043c1ab893306aa24bc1c580ff125a23a41d783d1106245643bb8d3faa2e34c44a24777926624b41d78e371209077e07f83c9078e241449688e901ae56a2087ccb901fe043c49681df07922414b1480d71ea9077e0e98cb9204607448078d491a9617ec0eb830306660cc48d081df0fce480441d88a125e64124997843f0cee4fec82641df8062077c0ed9243209e0b24311877720a5043e0e88cb9201e074c81181d7060609e41e38d290666043c3fa920103be34fc827410fa5e607ec8248645021e4cbc82684751d2132e619e8d4f19720f1c69fc1d303aa57ec366829899774f2cafd4cb9815e0cf40e981d719722414a8b83c926a60cca65cc0af125a03fc0d780d72c5234fc65c8cbb001a007c1e091a1073e052c497813b1e7d353e057833d001a007c0eb81d11a7e0d3c497839f05ee0be409886f7029a4e7c93f894e9a7f0d444994d1f9a3a4064129903c9a3b096412b900c9a2b26643838a089a231c0c4c44d0d856a5892683c65526713406100921499f31cbc5394cf3853a1efc14b4cef899628a2670c07b1511337e14e956301e1335e0088007019533369098d2c99870f14a6f4cbf82d20d0c39983b722d9324e64981b4996f02c47fb4ca78b9e2832651c3b1054e4ca48574ca187962352343cc510fa1040e1d8838f11ae237446f87d30fc61ebc0d5894d02060f5a120c2410d0d327e0b085750fb932661e580ed037d325e0488e90992313b40b68564991b0ecc1a88c87a8fa450c4bb4c7d8722523c1eb46338472479414b919f0c6609b263cc7d31a59314e2918c530a3d20e60ce883907a931b635d928c98cb49a40da4c6386a20e446f94c618fa645848bb4c5d874e1df2628d159245d31361c7835118935664ac64c47876633da4cbc145132d13860b084e0988300ac02b8db103fd21060168459108130ee04d8043001d2aae38c93ab24fd055632c91cb0cf60552550c13b0696482c0d2405d80ba4b623cdc79b0cf61c3c35c410180a6040250bc071086d28362e185e093c319f404f8492801f003c8b24415801e10524efc00f2aed276e00792709343003cb27499d801e5252078c00f01e1225e00792668f9f003c97047c1801e337a3dfc00f2aa91e6e0078ca08ec3003ca5c4745801e37923a1c00f2a151a9e00786a68e2b003c89c469f801e1a7a37fc00f2a3502ee00780ba84ef003c13b464b801e49e2314c00f0e29055600781548c1f003c3074023801e008a27bd1f50bfa124a24ec49d1efa12fc889449d897a13047ba430b88c61f02155ccf70baa0d74b314003861647b40018d53097a358a001c003055510e601d93be85571d9c3dc400388720aac333800300c208ba21cc003055647b4030837106f20dfc034849d07c213dc98f82f700d201841c1876506e20244102820100761cf421c826d1af237d46e08c9104a6276a27bc27900c203fc6a38d531a7e244425f8c83022e32ea24ed1ed0896354a221c041083d0c2e00180610556199c11442ab9ab60aac0018673001e1d9c3b2967327010aae6ad80031ada01841b8837906fe0f8415582f90c521d0a155c00f1ada000c6ad82ab06f20dc41f087670b761d942d48763093a0c2c3ca86d309ee12bc22144f7801e019c3b387650c560104211821d0cda163c4ce96470c1d12766b6800306f20dc41f08743001e16c41bc81c30ec61d946b687c500060aac1b883e10ece1e5427b849d0c560104211821d22c62674336860f12f2263cab98908893b35b400182ab093918ee1a295a689ef0aac977849d801e1b4c2d485bb095e1d943b38443ac5625fc264898285571d943b182c90f8a003c16482ab007a) (ReplayFast.packedGroup 6 0xf5441887ed0e4e173448e84e51ae6249c48582e705d2458a48ec38f07aa20c48ac89890bf6074c006801f0c1a075c0e8814d0e3a247417f942906d248c44aa47ed91d2354c19e95170fda0ecc4c4872f1345354e1d9833d071e35261ea8d45ab2e20c24b3c6f712cd27c64f884fd127d34be38f814b22c61d6c6a84d15a50635cc493493b815e02c449d4d0183aa075c6b08d63070d321e3ad939e94273c9c48e49a783ae0744991498f86aa340217cc2f913020bda485c3b3071e075c0e88c49247a3542474c8e90c1a180c39d81d312160cf46a4833692170ecc4858c871425242e1d9838f03a2242c6248d510dee1c14098898f12b30d5417e490b8766321a474c60d0c061cec1d988e912ee20c48a9890a91d30ecc0e88347136e269c396947d29d223a446b89310fa640741298db4921751f4a1189a69167170c94147ed8b82163c94142f3801a007c20691e32dc60bcc0a54741906245648a9898287b3471c2b9424f9a2a0d5419e81d703a204c417f8389074e093c80683d910661f4c8b087ed14321d044db47ed9b6a519412c893112921d062c583ad2451093e0eb81d102620bfc1c48d1506aa0cf4164900d20820f64627883110661fb43e99161116641040e8900d0c4604c4301860d027a1d0412794650e1a1b84697424f8c4600340e8801b04b2093c4ac8db501921c3448586e310491d06301860d126224fc8b18741128a1ccc8214d3d8b26178a68ad0452bf6074417e8d1525de40cc820875720713456afd86d303a20bf400f800d029a13cc8069033208240f481a861f007212649e84cbb8fa63722640cd1f1e1e256668e8c8092170eb41d7890b126e2562640cc811dfd32e615a940c995758ec4184c49a2e20f524d9c58b2a3126be2c589b293130e3c6244983929a5604a6d49739262319c482490b87620eb448549678262458a4aace21106220cc8ac87d32b1e48cc4d149518b0a5be249bc1d303aa0f2c65d490987160e3449749079b92260a47ec0af034922fe2bf85d48f8b057c0cc94250f8d0d9e1ed83668eb704f409d89888b7757ec33b893688130f5445f875e870b10241ac81d1070a0da420481d705f21bdc2dd83ab0f8a199c397878711b21ea41a4875a8b7710241c283c106d2075c0e8835905f20bdca6181310dee4e7c4db440988120e141e183c1078a0eac47e89051212242c4838233056a0e4c1a08825102a16ea47ec409070a0f0c1fb892d07820f0c4ac8955056a0eac0af834111fa207ca2c48fd87820f0c4ac8341056a0e4c40b85bb82760b62204c6f7070a0da420485bb125e1c1c49f85c90f1e1df22ddc409070a1bdc61f83c307820eac1b488fd0f1e1df42e485bb12f22624397857d19ed16ee1c9870712ce16ec4d148fd935e25bc416899288130e141e183c1197223f4204868907823454b74942288130f041e18951081223f46558d5312e6345638289789957182430187930d961b6a4bfc5070aa925ce2c3951892a3344437b89730c1a180c39e88fd12a21a4c84787050e5e25e24a8c705130523f64cc89b712ea20b61c985bb846620b21c2c5fb0c1a0e143b185a906e216ec8a6871f11fa25fc1f083e7000634544a88d11195634f472084cb13fd34f68a683850ec632ac4cc85fb0c1a1c7c47e837107ce2544688800307c20cf42dd85a90b6e59fc91a84ad0a3e16441ab8a132db226da655c385229a17ec30687630e3e23f41b883e712a21c141f0839b1a22000c2dd85a90b6e34f4b3f8cab246934f6382839b0ec6344400185bb0b5234f43498e41130534f6382876d118a454ca11835712f132ae0e981d50d1259fc367876d095a0a64462851f12aa454c2c89571131d2546001843f0ec6074c0e88d931b72376c129825519563954b3f86d3092a12b47258e0f0c8a254268ac5fb0c1a1d8c38f86031aa60d5c39e89af0e5e39824bfc38506e21e4c1f348fda29a0e143b1894f000624bc33b91912bf623141ab9153284624c2464c72f136d1f161ac95fa870b00340ea801503ae006c1c283a3070e013cb6a80d0870b1f146b8897f070a0f7c34488fc870b0e143e281d503ae0e1c0e88d3d04aa35121c2c1d5002a007c0eb838527860e7c4988387033e24140bc88c8870b17ec306871f19723454006838492ff0f844bf839f125e253cafd81d303aa075c1f486d123220a64462892d22a60ef4a11878729e624c24bfc3e10f8a0e7c6bc95fb0cee43140e88d7f132625fc2c38d1d0baa21646da4d7f801a007c0a58d7e9b0704ec7dc4d7f83a235fa6bcc999218a356450c4d759aea096412b90a49aeb3c6c12a8f249ae31f146b88d79073e35d26bfc13b1afd35d62fd800d003e18340e892770e3e35d465c904504aa407a6bac1d121de430c6ba8fd69aff3e4412a8f8c9af335c41f34d7584aa1dda6b8c7c503aa075c6b8838703a217ec006801f0c1a34f46a28255229a49dc65c871f1a2b1ddc7d04d119a2234524b9c00d003e171c20684af0b6a25ca688c7051a2135c61ef9672997703b414b47c580a2468465d87c49acb42a486c82531e551f163e28d7091d73edc7e982cf1f551f161cf88eb03a600340ea860d03a2006cafd83e91aca1f1436980c9022e40f482790192056423414b8f5f059e09f44aa48eb873e003400f83df044a49dc6ba88eb133224bc047897f280e0744054811d0dba))) (q (ReplayFast.packedGroup 6 0x9ee13d89d5089a3a824eac27b13aa110483249d584f627c43278063089241fc96792ef21323e8c62787e7107607fc1129248937f3fbc82a81851f4509ee13d89d51d4109ee01589f1097a044c84a827b0f6a48044df49f1a10e18644f889ff1d4200ac2ac49ff93aa27c6225908693db186444f866893c320ec9cc92d11ec5275632784bf1ec6275484386191bb2258c44f93991e25275625e90950da242724dfcc71136f1b348474309a656490483982251fde07d482a833711020c243fa8a6b239213346d649a780d611bc0484895822622524d1c63f03a6044c23284bd101e41cc02a8fef18763e8c0c891dd0aa241fa02ec21504d2410c81792c700ba3d8a4ccc75520a91d663ac907e93271d6482a49758016001c0bf4973834202ecb66496f9b9221642b9495d8766584a319c3c704720a5c1068763075218cc05d81a12b5918ce1d48763078e08e4b6692170c650c461d8858b0baa1f7444487d312ba0e3c188495d830a44f24a7c38f106220cc8ac87d32276061c0d449498b922aaa0a2c14513a9102e0cf9172806f00dc205494586825b6249dc5d1192124ce1d090a6926317044ae47a586ea1e92497c4a713c11a963528e1c84bb0e4c12e492d86864bea1bed58325490136b35804c857b0df415e48c98692509a3e7c34925ed03ee1a380fa81670e6c05947cd877a459a172c06105c91e961c187ce8dfb0f0467f43119bd61752179c3a90d6e516a13ac7932be5075e1d486fc83ab0314a934015802a09d40eb83a12d361abc0ea81d1074209b4054969b0d120c44179940712e90bce1d0969b0d1207540e8826d0152501c0ea81d1074209b40548d4b0f4a069c098835905e50c4618889751a9626641ca81d503a20e8413680a903561e963e8915303aa07441d0826d018a27fcb4d84cb14321e4c3d2893b07560f044648784862307540e883a104da02a4b4d8689280d075e13a801503aa07440eb969b04e245241d480a905d20c443e689d686230ba40548311075e24261a68ff686231f344ba41d784ea005418881d706d20eac0ea81d104da02a465941d78d1201440ea81d703a223944848975280e519405488cf04da0f6c1d28dc905d124260eb81d50d120144472838f075e1e941d295ff05d123963b196328bf302c4a0343118d12005418880a90d5e17e23d2c68900a246840e98d431ada09fc3678d008bf3501c4eb4311802a07540e8826d002a1a241d489d7074a25eca3288cf07b6372213ac0150f4a17e447281d503a223bc13a89d7062209c48a480a912f61f36a278db4862323bc0ea81d10d121ac44df87cd062209b23e6c27513ae0e24afe876c8bf300540e985f9129e1f346fe48e5926e243447289d703a60744b0f88d70fbe260a3d2c01506a21e92472c1d10be11e96472800d03aa074400d890906d21e92484c8e504f2074c0ea8299121207443588271124f02a43d6490983a20c4413886cd0d9e422480f8f15120b044448848e583a60e3c1a885bb03aa075c0e888e50ec60ea4b4d826d0d1202a402896c31fed23961c781d1126e249cb0f8a068e83587c9f44609876627722ddc7411c4100564a481d3001a075400a860920ae57ecb3990230b7610fc04886d120a209fc496893705320f1c4b9460992920e1449981d50c1224c41aa80e3121223944978cf1126e035448283b122ba3882497c60912620d544978385126624244a4892d075e0f54418915922a634c44a29517120a25564a6828129b518261c2830306b6255449683030c12180c0e9860d0e7a1cbc817827f0d9642524aac303070a24cc30181d50c1a075c4b9873d0e5e067c1e58d69213a0e1c1d382e70f2925261a88385126524ee0e9903104fe411248ec28512391c266ab83848dfb1abcb4d42758dfa1c2413a81d10be2134c07f800d003603244e88949055253e22f8c3a91b2109d607f800d003617c437e827509a6036c4b7427584ea03fc00a801b12aa24ec07b8ee692ab09d407f86090c0600540e8801b0d5a03dc7af8f4f1dce096436591b5125909d60ea81d107521abc13a494f8786355a48ecf511ec209fc7a9490b871e5b9a474c39519811fb6177835a8eb70e3c55046fd8f1a1bf42e280ff002a006c2f085cf1ab51c2637e81d503a20e8c13683848dfb03fc006801b0be303246a780ca85d30ba44bd42f78e121bf42f842f383ae07441d282f685d30b9c4c988af13310b9e006801f11d20b9c2c7814d05d21d6c2c78d110bf6183438e8fa085d30ba447482e70b1e1fb419e85fb0c1a1c7400f800d029a269c2c9842305e60ecc66e42f393e20bcc4ee94931fed0bce1d883ad1426545c4d142e991d20b9c2c787ed067a0ecc17442e791d20b9c17992b70fdb17ec006801f0c1a07440a6934c85e70bcc47485fb001a007c306871f0296458c6888c8685e70b9c47483510fda0bccaa485c109ca0ecc2e6838f07aa345441842f391d20b9c1a887ed07660e3c0e981d706d20e944a782f307aa26dc41892910666454c0ba87271aaa249a3f6c5fb001a007c306871f029626648b1813b1a223ee2179c37106de0d4447483b305ce17341c78603002a4de46b78989106a27fc50487cb0b8613942df82f323ea27b4a3685610b1a055c39384090336114c87942e7867a23a42fd800d003e18341738d2e85d3262450442e7876623a46a9838f067a) (q (ReplayFast.packedGroup 6 0xc2422c906481e707b481780570612419401680f3107e211c42487bb032a020483f818901fe03dc7f792c520e649bc295939081e7119c80e81ed205e015c1849065005a03cc83981071fde4b1483f8da5213204dc2f3861d0a5207f209bc30920ca101c6dd849909363e8c84781371e25041e0f6902f0612419401693b7111a19244db840681e7119c80e81ed205e015c1849065005a359c6b488811b524bcc7f78279060614fc42787bb032a063c040907f1f4603fc02481270fe24264310930109e6054417182f101e603de7b18107208503ce03680f701e514fe0f6902f1b522204937853f0a5314a4847453f86124194016861d2dea101c26f848b10c647140ca853e8a5307b481786cd2aa2410a233c46703db0c24832821d1d4211641849065043a3a840169043042e40740f687b5240231c429441ed8bd63e8c1849065043a3a84016821b20aa410c10b901d03a604040c48f631fde30ec0f68f128bd70874750821b10fd14a684786d321390c262f58ea10612421c294821d205d14a618490870bd63a84286c2230f7d0c26294901d0bd63a84286847920fe10fc2f690730c860c24375889f1092486c25f8fef1ec609fc81781d31876410c4b18f128dd714a480e85ed108114a618485292132147417a814e8a5314342f58ea108f214a22f6c5eb1d4231ec237850d210d17ae18485eb210e4bbc83f85ed203a08840ca90548bdb119c18485eb210e4bbc83f8195043641522f5c759205e17ac80e85ed042601cc37590548bd71d6481785eb20e631fc82147598eb21efe13f901c8eb31d64286830905d61efc206814e8f7f0c2464493eb0fee42623acc7590f7d17ae03b85ea8f7f199c03c822c8eb341543ac85ed00e61baa3acc66700f208ba2f6c5eb042641542f686eb83123fba2f6c309009617b4976907e8bdb01e428686670ada12122f5c50d0bd611ac83f866303a60c240258195031641547f7812729a60c94011821123d603c4a8f45eb8a1a11ac83f83090bda14742f545ed8a1a11ac83f85eb0eb24154821850d087e0c240258d670c6a322424a85ed211e1efc256920909461bac7898d9b1fde01549ff901d0d6230f22f6c6130426407401585ec8eb31d64286c30922d642643aa830922d64264286901d27b61fde28a85288a1b4154184916b2132185402587f704fe40bc10c90431d4200ac28685150f3a526424a908f0bdb31c412a87eb240222ac45086970bda19a2286c2191d420c2483f850d03163fba286c12729a601cc192817f0ba2229c28691ed0ac11fde23382191d42114c3fb45298ea641fa233c27f205d0c261849042887747b481743098612421c2338529259e426421d901d043e266207bc0f703765aa2294c30908ce10ec80e821f0a52421a2f5c7532131119e18490871f463a8401484670bd641cc2328ea1205e015c84385590226184c040908f0f6620ec4258c8b212a09e432d89a68bd73a84233902f0612421c7d1802908a612f42ac90950c2617ac847487f831e41523acc46b0eb11e6e84a85eb8d9e4272233c43b203a3e8c0c7821320a910ee21d8f630612421c7d1803504f6186481784671d42267c84786310bd6228490093ed10fe313c7898245213212b472d879b134642522f5cea1210e24442f59072922309ec81790870cc6264c48886630526269e33d86ca933f3a8413d902f210e00d40ec8c71240222842f590730cc6264c9fc81830c7e3fbc84a8ca92801264e21f92bc8bd7114c4cf446784f640bc8438467240222842f58841988641ca2f5c06f2751119e9f6887f18e23c4c122908f095a4b1a21dc84108ce3a84237843a88cf210421f85eb203a09ec8178309210e3e8c01a8053020e04049ff84670f6a4b24789908f2402229431884ad1cb621fc627824521321e6c488d0950c7e4fe2233c309210e17ac80e8fa3006a31c43f792c904f640bc08081831962119c7f790731b0a41fa420c5eb1082407244acc7104aa317a420c27b205e12fc3fbd1ed20e517ae7d185eb00521fda2f5c5eb0fef3a8421d8309210e087c82a89bf0eb211bc44d45eb8612421c7d1818f20aa084c81792d10ff24b240844529932641fa21dc4bf20e50c2621d901d044608841848ea0887709fc817821d1d42086c184d055032a063c83f92ef1f4509fe821827b84f641cc21d8ea10612419463d90870a523d8c2f5909504fe1fdc07f811712223c4a3fbc30920ca10ec750827b20e6189602089a68a5310ec750827b20e60c248328c7b210e11bc13e92d11392042c3fb8f13101a4c141568255211d0c262948f6308763a8413d9073061242549fb843f08ea07b48438f130c8a4d5a184c5291ec610ec750827b20e6192431281ed1e2600ec08b9357210e11d4184462584f641cc21d8ea100d610fc22b91fb210d14a621d8ea104f641cc03584b90a52421a21dc43b20ca11644ea9087087641943128113112a21044dbd095093226da4eac43b20ca1894015845f0ab110ee015805704f641cc21d90870c3219144ea92d925a242547b193f7087e15624eac02b0fea20ec90089ed27da31c421f8f13260a423a21dc02b00ae09ec839846d087627547b1827d02021ed43d99201107631c40fe908f0bce4c149dd8f1293ab09ec83993f7112a425221dc43b08c641fa21dc27b20e611b431586551b1a10ec7d181831fdd) (ReplayFast.packedGroup 6 0x11bc74b453d87ea0fcc2bd882710e614f23fcc35119b91fde9b681b48fe31e4c2f147bf8f76178a3a1c8270e851eee2c985950f7621ac3df856d0a7a471446c94a48f7f1ec450247bb8b2a164c439856d07ea0fcc29e8a0527661ec62b683ef07ea04f428044ff87de0fd41f9870309fe218a29ec3f507e2058429e474390e61d0a3cdc5d128d90c5e18b8c408f0703c40e3477f80f62a7a3bbc23906d60b04137919f008a008a3b0c3c704020a642dd837b067a0b2a3acd15922a625523a2c3f307ea209a3a1c72d0a751c56acc81a48e13171c9cf93670262233ca0b93728dff4644375c8cf105e22fa218c071117910162028430829b010cb07814c8d4f173c34fc3dd038519eea2494228c930f1c1ab94ee8c670f0469494f504020dec3938783053118b61d983912dae0f543a88757287652ca1b1c36304a2092c99f81aa8c531ac48e0460fa9fa2532306cce1176d180e076829a8bf704ec09e8bb2801b003431945ed801a25ca2f5c00d1875055600681548bcf00343bf4579801a24d22b2c00d11f1003e006800e8ab300346954415801a105229fc00d13bd14a60068e4c8a1b00344d043dd801a2672078c00d01e10e160068760862b00343a242f1801a293a174c00d0e850b9e00686a6850f003438a4277801a1a7a134c00d0dfd02ee00680ba849f003413b41d7801a22120e9c00d0c510746006860e80470034011405f80be4be2071c6490c59007e99885b523c5006e2e595ea802b19dc66a400d83a60744006838507420914b4d80151a8e411438483dd0da608a2006c26901c6006c1438351071e0b9c1eb88330fa6075c006801f03a2093c0a58f910eee46341748906849f0b9c1c783d710661f4c82281d705e21dc412796e685e3075c006801f03a249fc0a68f912d3a04f468f893e85cf074400a83511ade0b9c174c6ad1a3e3fda173c9af13f10b4e1c783d510661f4caf2428784d2038c00d879503a2411480f801504a632ca134c0e3003627440e9858b19ee54646ac85d50e5a266c4bd888713960d54a8b82691219006e00d82d313ae180c3068f27138a4adc14342d38c06183495485cd050f0bc44e5401b85ce1e340eb800d03a2006c822901f002a094c12a8f1521221ab406841cb8e660002071c1cb01c60ecc1c2850c81c70e1407183b311de0efc1de890d126e256a0e5c1d70766072c4eb83b913360ef44ad8d1b05d21c1414341cb83ae09141d586030bf6074c006801f0c1a1c248a683a107c20d5c93b871f002a1cf467a8ddb039636746ef82d3062a25e2286c3b9133512e62e792a8893f0f5c4a7922888cf587c419443b860a20c2218ce2b1e0d101671589e4863f1aec3d84269a2a6456413481b486131cbc00042f18e760b8e3968000850f17ec006801f0c1a1c7c4bd814b02763e8213dd43b294909a6a4b8d5483fb13942c7856483cf079c6f641ef831a062474b41ed8b961e020a8c6dd0cf61b7a09bc593256903ce396947d0af650da03bc1ef13b50176116803f0451000607990870612419422b9043026e40bc0008ea1061241940168077114a4b240808f6300de01740798483090e044c33181ec80ef01dc84780f3210e0c2483293370f3501de0a8907f026e40bc07990870612419499b90950cba0004750802d0c2e19a4321907300ee0c7c08988470f7607b6040805523be15447f7415181e60c24000805d0ada121a09bc0011d420c24832802d01e6421c30b8558800300048479043026e40bc13d901d007e03cc8438645061241946ea84b91e263d8c08b8269254100060799087026e40bc32290430612419430b86692e0222847b191c900ca127c78981170136486400093070af104de821830920ca04dc8478499080a054209bc0f3210e04dc31f879a826f07b402e830920ca03cc8438617237a125424c8dd5211e3c4c09b847320e612fc7b19357258e09a480e413786124194079908703da185c3348dd51e2646f445091c92402125402e907f0ea636ec84c8fa3026e407461c824500763fcc04780cc83db0c24832803902a3085480e405da13a0174750830920ca03cc843802d02a2472462d849b1e2648648478495050e185c0fe90950c7e19a445292c902123d8c04d81ed203a09fe022843083db4804184906501e6421c30b81e10e0e42643b881ec83fb0c24832805d1d4200b40a891c901e6421c90c86cf211d054682188a10f6a0c24832805d1d4200b407990870c2e4cdc08090951ec64fdc6ec907280bb0174817815120e6410c07990870c860c248328215203a257c847821920aa1d5484c909d0ee207b44508c4283db47249008dad18e630e424a84f3048a4b5a0a8c05d0875041e16094e280bb410c02e907301e6421c322830920ca185c6ec889f1baa2784789405da086041c02e8f62820f0c2483280f30972421a02ec27f203a041c847904301e6421c322830920ca185c9fb9095115a4cdc000889f237a20ec24a805d1baa3c4a083c27f203a00fc07990870c8a0c2483286170cd2228444f91c91076127c789821f2086415496890ad1ec63fbc08b924081e703cc75081ed0a1a40ba07bc81f1a1903ce0f6902f0f7e03cc110905481e707b4817830920ca00b4233901d01ee03cc3fa87f9239221340ca907f031e06247d18fef024e4b143f89073213249bc31084072602122c27a8d0881ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35043a142cb85760a861aa82ca80b70a8402d430d8722508c8a1955685ef08e41e393592ab642d46fe820f07090a861df82a114fa0bdc53188ad22b2454c4c1878704021cbc53842f785ee2a741508a7d071e0e9c4258a41061a2a3c1f586ad01261e3493f87110e2e2a6c54a83150afa1d84a8c8a70861b0efc6b786a9016e0c3419e87d12b4629c21f8ca8f019e37a217bc2a114fa0e3c1df82f7148208e44258a631c321e2435d83f1235e4f8c1b489772c1a20c21f8c3bf0fbe20cc4a683d501aa0cfc14e83c714e10bde1508a7d071e0efc09a915922a6260c1008a71278a0c4ca32836310490a8649087e52826298a09ac7d1118a382ca32405b91fe298c1df88fb072a127c54d891314fa0f5c418883322b2454c3e99429129a1e1c3c4944b00b6191c54a8135153a0efc8a987890d76517c3c68a41231a2a3c35683eb04821b541b4836d07e2195c150413587ca0e541eb88330fa64e4c63e8db51a5a19e404a813505ed244e24f8a9b0f26411224fc8ff14c60e541df8913093e29f2489c8ff14c6244c490d5bb1539247e39f830892270efc4898a7d12164e4c4ae82d1098256a2489d589148213f45479191238e161a47fc3bf0fca29f41c783d7106245648a9894d09821e22442d45f235e2a723f2d5a106a61f92425c2392c36462453880a9061a4eb453e430d877e3fdc186969c8fcb319c538474586ea45023a1c7df11ae3554a1486718e4e055c4794587917e175454a856d0b0e1c2454343f58f1e38ea00ec3c106a600721f9c2fb14c50f961f283f507e6162c96945a18ce21b7a1f8c5c903a61de21f7c6ad24fd0f961fa83f310960f941f787bb13a50fbe3a183e507ea0fcc49b85a10fa21f941f78a0f07e2248c9198dc90e8921d61a995a087df15ec1f7474387ca23fc1f283f307ea20ac3e8807b2a0a26544a5839511d206ac4fd80a90c5222144b843f187ca0fc41f98ce310aa03544b886c50e8521a634d81c490af0354263484f875e5812426c13b069e45fa0efc34b0762077a414c5d105d2071a3dfc3150db11ec66f185d48e8b26c49e189948e871d1442b84c68d3703a407280228a870f2c07881be8a3b03a4a8843d987b24642282c6b7233214749d744ff8e5a13fa0a0c1410a0914f609d85168a031b143c544ff869e1d721f2c5010a7a13fc1f2884d139a150c4908cc3142a504c4c883f507e6209c41485a111ae233c3ed942326ce34b44d486f702620bea2a1c3e5109a27341df83f507e6209c2d087bf11ae1f6c0ab815f1b9226a44c8869b11e513fe1fa83f307de13fc413857702ae235cb7b94a5122514061f2884d0a7a26ec4e6857707dd13fe1fa83f310ea150a1f7c3f507e20fcc3a143e58a7a0fbc1f884ff0b1e213c49f849507ca5bdca8b89350aa2154caf987b1134a250439780b721fe4fc479943e587ca04f41f2884f09fe163c48f813b13160efc3df815f278626921f2c84f09fe163c1fa83f30a02247c1df882b0f7e1f440af96d31a5a06a44d2898b14160e241e083530f220f92280c4ff0ada0fbc1fa8501126e21a24a7c5cd0b8a178249bc3f5126d24fe27f858f0ada17341f783f507e624d450689f3027a4ecc280493787e620aa49ac793109d1ec61fa83f327661ec427f484f909a13fc2c789c711ee213c4ec48f78b9a4aa23f8d4db0982253227fc7f1109a173447b89d90bba213429e89bb0b8213fc4e34581891e074227fc58109fd14163838504925345843e98d2d12ce4d9a43bc877098d245e3c6887c83fb17340fe49118e324662487c78d1a492436098913c920f10d421b85f3000e1082480c421126123e632f92bc910b0fd41f9888491ef1714477c78d0bbd072e18181ca918f1cfc00048ad90625822453c707132d072e39f81ca914b1f4c9734709881a1c2437b925f2dc61a246639234911b0a9c4634841904e210243fc3b307220d44af483d48a7b14f4426c3f507e61eec425c82b10611fde1a883b3072235444b38c488a7b21fc29e8cc30fee212c48085cf0e4a213447b484b90fe212c2b687f0909714f42e7887f0e4a2614b7b81571986212c3c98d3c90970fd41f9884b09fe25a4442d4330469212e1fa83f107e6221229ec53d111a24a4425887e911b14f443f83ef07ea0fc42e28791187e04dc2f186f712421cb42b685950a76247c439886b26c121fe29e890f10fe12e44ec487f8a7a243c2e78725138e213609e83ef07ea1614a2092510a0120be37b876d0d12497a3fbc53d0fee20bc42689292dee055c43f853d1252173c1fa83f107e6170ca5181370ada221650a88752da121fe3fb882f109a14f449483c501fe218c500484d909a1fc4427c56d09fd213642685cf0e4a5bdc0ab83c501fe213c4f9886381621e4caf88e64909f1c941f885c3294604dc2b68a052da21d14439484d8a7a212e1fa83f31096247ca20882b1189212e2ca87f0908f1e4caf8482f8fee276441784cd138120be29e890f0b9e170c2ee87250ada13fc4e347f78fee14f425c890e8fef14f466196d5099a245a2a1c3f507e21cb42a147bb86a225da29ec53d0f7651fa3dfc3f507e61fda29ec7bf105e211c29e8a14908f20bc423879313b1211e41785cd0f760d441df898912ee32ac505484191ae51f241fc3911c4120be3dd83f507e620ac41387d10fbe34b4a1483ef07e2061c0c1905b20d2) (ReplayFast.packedGroup 6 0x7c03d8bc912f225ec49f8b0692f701ec5e4897b17221a945a883b3015e24224bdc07b17920e2c49149799216303400f8c2b28e21f4c419807b2c122f22376c58b00b51a968cc85f10c6e08e40cf83cb11ca346437683150d4a07424a5c58b0b2e439a4a1c8a9004124d63978bd492670f1ca6248fb856a0d0c3b7486587224f8c7104863819e040c78a47a1847224d45ea4697882212ca31dc7a110f511463e9915087cb1cbc59542d38e5e11420d8c72f17cd040e05880af1691035e00f894b02060f9434b80d7172606c460782a916a60e3c169863b16110b4e1c786b107660f2c4b88bcb06960b4c79480a90d7609c49cb8217237106c606b8b930f261bac584807d0fbe1f4c4998b53073202bc0d2813b2b9e2f2c5f8817d0e7e0d640af872f06923fea06bc2a7054a303c5a987930dd60e8435895df16121b7c5f883bb01ae19dc0af8c2103620d24ac34697803e040c34b8c0f10c62c241d9949b2a8d218e081801f10c61344610486382061a5c607894b07660d444c48c330e83173c3924697803e252c08183e50f261bac58480d900fa1f8c46e8f7129b612f435d90e11a0e1b721f2c103003e0f94607893d18590f960818c2d07ca252c00f86970786218a34bc8fb16110f960818c2d1296007c1e2886282070f940818683003e096c24a894307661eec418883322a64584a3293670c361e24a5986bd0d824c34370886487cb040c341801f076644fc49e8b4882071a0c1f283910206586435d83511e51040e00f868307ca1d0435d869712f2349c56e810329b51a5e3a086bb0d060f9434b83b3072225c40878b9f068a3ca23a0c68307ca0ecc00f83910e8238244bcc3b3021e20c4419915900fa553c56747418d060f9434b83b307220f2c8dc939706a2085c3a049738eca485a4b4c1e3229124d61e3960c90970ec449a469787ca1a0c00f83b3021e24f45de8d1b10950f96341801f07ca25a4589825b8552491412d43e587ca1a0c1228495072225a44b583b306a23ca462489dd0d7a1b0438086f90d2e2196455886492d3007c4b1c43b1c490f964b18682800b0f9400247a387ca1e8a3cbc3e50f2d21961f2886490f70f9443d486787ca219a3ccc3e50f311e861f287a092c7007c1c889791712248e1d782a7060d212e1868be68d07252c00f896912f61e4c37586831246262c42589631321248e4a5868312f61bac3c9801f1266265c425c9232a0a25cc71d884a932f13445794993a6ba05ea4b9cdc92a0a2c82499c3a10d6224cc11c86df12bf0884137468392f6252c375868312c626443758793003e03e406c894d1ee21f7c0888f428d071bac00f868312be03644a687df0fa654142688b408d071bac3c9801f07421ac436d86df0ca203e4365868304de577c0f1822302fa25cc4c94995846a2c4a4b9c0d912e5262eac483a1235e235c4c994231315264ea098ace93233c9c580497b92961e4c4bd8979282653445de498b90ea2b724bdc979171225ec57d879318ce504c5f38e3b177925ee3c9801f078a57c40678b49015e57724bcc4cd003d25ce7a68e7300fe4e2212fc233054a097a4b4c969129502ce15282330165248e49187d092d3007c4b48f27180e13444b18bf892e30f2c0cf86b1074a08e40f893b1216a37f406383152742337a4b4c01f099a30024b3c3b702be04f497e49638b2a1c224afcabf22d22aba4aec6bb1e5108161d2823903e242d418a91b9040a078c1c28dec9297242c4a58c3692b71c8483e494b803e01eca098bc892270e844894941881a166cb57491f923e2fc249fc3b1126f526cae34935875a2b72417c82f0ed5248e8ac807c8c7718ecb0d8bf092430e3c6514913a35e491a485c4d3003d23fe2c58597207123ee1fb8b92893f0d4c24f4885910e2582425cc6716551ec62c587b08eef0f24353809b11a91d461c287768dab4aec91942f9874a078c15d82f880b7165c840401f8ea2007c54d945f14821e3402d8a2d198629f41c783b30b8a173c3dd8351106a35bc79487a9151e1aec3568d250ef21b542b686f713f91d4654e875114fa212c520801f1536572c47d87bb14c6294c41983a5110923ee4258a412b96298c1d2839d046a1b1446b8f29067a0d146a082bb14e1212e1f283b3073a23ecae5830d0f760d444188c4913ba354479487010df21a341b181330d8238423a8c01f15361d4402d827514591d4654e8a4100b628b400f8a9b09fa2a3c375c5c319f5161e3628f2887e70ecc1c68235054645121f8c6eb2885007e1f8801f0f1e279c53e43f18ea22a7400f85d30f2a161c443888922a61f4c8b094231a5a4d9c8c88a7102621bdc1f9401f87e22a7400f8cc50ea3132c547462d815254ba1f8c3f114fa1d445478939106618b23a8c3f114fa161c913862c87e3007c02d95f31459007e1f88a7d14820ecc00f8a8f1ade1aa43e887d322a62224a5987510ba9007e1f88a7d0766290400f8a9d07d61ab41d38a63115a454c3c484fb8d761b6a1f8ca4107e2007cb6a8a9c87e30fc4520431f873e025e15d83532d45007e27e8a8f109629f41d984cf150e007c33b831e803f0eccb42890b18fa025c27d81310d1215b400f8a94863f04d418f86dc9097161c443888922a64584a11919114e238ec53147e587620a8cb44922e80b7016c1fb8a5286270efc8ac91530626209224fc39f0576)) (q (ReplayFast.packedGroup 6 0x192c2b041418b0605024d1c04b140921361ca884c8d071da434146a787921a9a0e5c52b0395266e1dc89a2931f0ea44cd497b81c625ea310c3c7131d00de3108036943703fc50d4a3d86b21c824fbc38f189127361d88c92936f37f471849a382ca34822f3c3a50bcd23d61d486af0f01228e0718a3c8e471534391468f93ce1a3a37fc8f515711a3e2658b7508030ef43628a08816b36d4a3280b5015a1a2c347863a828310040a046d7847608f424946b583c6587a33dcdc9158d193605b8a388b23508c5934579875e0a8c97444d5aa2e2d9a158c13d1751083617481c2821b043474841d7ad4e06aa08ac229045a00fc04840e383ae038c08a946e840708e4106411583ae038c52081d701c64eb40eb84d301c6045410183a104721ac41378dfd0c52031c3c783c309aa15e4a6b82b10526556c33d457989ca067c2e880f1070e0b14094963f2c4513562c589d72a3249949cf8a7484070e8431480c707864a3410189f6822b075c07184d3022a545cae78cee822b134c2c584cb2d25038e0eb84d3022a038c9e1858b149e0fdcb3c4451a2c2114208ac1d7022a34d426980e30b161754444916105560fdc52b9191148d0ac65188c6714e9038ea8b81d7078a0e841f084d303ae04542e886d7078a0e842c592230af24d8c72f86b1047609b410f821309aa10fc2c89039204e3c2c0718e96822b04540eb8d39022a075c26983a105621abc69186b5139a4f8432642b183ae0454af883c509a60ac236bc3b914910ac6390858b056217549328887111243bc8b087590555193636586d68563295c52886ff148d0aae4db8a30822b075c3c783a105560d640f1914d27860dd4b55826f2cb21b4c08a42ab89a6075c2c5878f0c9a17544439153079e09142e9872114c64994820907d05560ac42ce872b101a10fc33b89a31146421499b93f920c64fac80d4a63a446536c1de8a1e8c9b075c3c784d3078a4534390864c85575b3c1558a5694a7053c7d24451a8ea1142524c3bd1491293e50f8c671491268e26994b10c9b275c0a7864c92bf1cdcb0e464da4ca3e8218bc64d062d242e4858ffc8ef7023420884828d430e84357895f0d411d4633981d087c737f41d08e3107c51ad68e5877b0b925452106c20d0ea2082c1c3420384721ad410183152c2a268a520c35726d128b611c83a1251a27dc367821304dd286e0288b7f0d1236623a8c2c3041e1d4250cc20d13ed28563838b049427168c96e44eb89d612a2507c5f7236d09ce13986d9047a385a505c5f70be65a7a504c58b2445281e0f29568940b46cc8b587809403010401e8520927f2b0c8c88ab48c974a3c2b1416f83c624fa083c16f020d15e61d085d119c6560c0e1816d162a192c2bc49f584565bf48f54997a586335c4cb49f18032002cb138828932f583c0bc45b780de01941164181830239d474881931d2d0b1e2dc82c682530684094445383c64b2c8c442c78b6e0b1c1c341d783ae279c22989f510fa134c540899713e627c24fac45313ce134c53d8997198a2794540499789a6279c2658a7888a7114c0eb85d3132e1e52229c1d708a6279c2698a4b2d2e27d24f2c8bf10b234ea4ecc0d901b62ae2335c66b0db926be1d2917a8e731694701457da586034a229d6a508a5117e1d28e0c809b107431a804c88a7174c3ca41d78e72134c0eb8a5b08a629ec2658a7913e60a1c540445393fe512a0ebcd5909a6075c39c845f14ce0a1c229445f93e6114e2658a5e83af134c4f289d903ae222444887d30f5e512c22941d793b2134c4f2845f099617542be856d135e0ec41c5834d1fee324c054815703ad276626989d888bf117c4fc49e589a60e3c53083f1117e299c44388890752454c3e9969d015208d44f249ff8fa6222445f49fd9b9227ee3e989f9906658220ebc6b70b964664a8a93e1096a12cc0eb950893e752c44c0957a93e3133c53b473989a627c4267873893e327c465d883293e3133c52e49ed847233c24f2c99b148d27863628ab893b3053c4eb951706b626fc7c949cd8ba616744ec49b1808246ca22fc7d322c226c44e68a992896299a229ca7b14c22744515444588a6117c2228d3288bf41ac22f8e9488a7416482e84531d25277e0d0938a93b3053cb2d89d71f31268e4d180bf0045275e09e813b14c127562fd8fa493a71214240862b084927461d895c6939b4994aa049cb89962a4a4e4c3512ca5012613982710092192a340c681138f028c24949bf86a20d244df49c582ee05bc01149c186b6415a4dfc34f172d26ee9538baf0e062ea22bec57d151926de8c88a2093632a048c88a5a935f15f451549a985760cea4d3cc472d9e292a4d1c9a300451ce653b960914b9144639c87370a21269638185028f070f2c3c149a38c964cea4d0c2c10661267e27586f4933b0064276941093371abc8cf4999858223924cbc1e30be126462e883cb038a070c0b680f08cf7288433d8a2293170d0465c497b81ae040c50d85c912f21abc66283a3003e577caf8837504de078c26c8be7177a23ec612497981ae1e3c081493f923251cc17e490b83063ef23bcc58b27dd12be18a86da8207035c4858103127e1714a2f86ad0f1a1de400f85e30bc216bc9f384af2d624b3c93d8e6c927f035c25c890a8207242c00f80d728be040c067878d1e291a661a5813b0d31242e4858c0d01ae) (q (ReplayFast.packedGroup 6 0xe7435d8ba71b9206ac5e08b9b16ba02a4a32868923822814a8280b5114524fe33880ad063e300418f80ad0b1654646ac85d517ce2ef444482bb06a60e7c6a095d11859245609d834f242519c649f86710aea0c7c05685d3122a252c155c78f055524fe33880ad129624fc0b18ad8927f02b448a839f127e34da4a5c163163924fe15d85731112174c3ca839f06a635040b18afe922b15cc44391590c0e2b2a338c31f015a300418f80ad15f60efc2c595191ab233dc3ee8be70ce22ef2479c0432d91222e4df835b1fbd218e0b2816115a9204e0b28735297d1e8606a8aa08f2f08fc350478387ba1e0a3acc35525210b5e13782d70f011bb62e986ec8e9f0d3c52d46ff869e2eaa347c79701011a2e11f8a9a8cf70e9411c89150815179e41281330b231e7c43344d98ec64d642f385ab2a6d02b64f380ac855721f402d40ad89b20c7c05682ab020615d42ea88871112454c3e985910d5228e226cc31f015a0aac08185750ba6175444391531b6e22243e9953d09b216440cf857514d237241e4872d14b645d44d344d9820615d42ea88890fa6221c8a981630b2228921fac73529590aae05682ab078a33fc1fa85750baa222426c893913950fd618f83f485570c7c15583f48b2333041ae947c855715d42ea888722a636dc0b182ab09b2288a155c5d5111245841e093c319fe136415543f5803e25e44bd886286c7080430140b5993226f4301836d064a49ca056c0b5063e02b41b1858b0baa22243e986a91b92221c8a980ed0796067c1fa867b0b2248b435d95028cf756ac8f24451a16a0c521facbab166e54640f883a5047247945ea897306290d8e05680b505723264076831f06c60fd4171c73f05c50fd62b9888722a61cb491680010d760cbc14d4363863e162c6ac85d511121f4c35483632b422c8215cc0ed2be628b49b440ad816a0c7c056858b0baa221c44487d31b921aa43e985d32a7a162c15c81cb02c62b545639683078e08e42f388130cf50ae65748b372a321e82056c0ad0ae622243e986a9110e454c0b18db705722a9434582bb073e0d4c71d8d410f1e2aca15cc3a1235e0ae2056c31f2b7602b21b1cdc90d52162c590951906a62caa056c27906c6162c2ea88890fa61aa455780ad16a50d8e1e1823906c6162c2ea9519110e583456e4363874221d44b08887111247bc8d78a7082c70efc64f40b5816a0c7c0b1858b0baa221c44491530fa61aa46e495d106c655c4a3e8b0f16b20d74357927f2b1a2dda1b1d5d1046a2de20b1c3630b1635642ea888722a6162ca8c81630ba62f545b68add08a22e7a1b1c58b0baa22243e986a90b16175444391531ab20d8c3ff872d2ae21bfc1fa8ab486c7174c1b18aaf16422c4c59b84519a9a1d643c7894a86c7174c357836315d22de45d5875924fe23fa1b1c78f1a6a38ec2cb8bc3029e380205ac31f016a1cfc2c595190baa221c8a982e3046a2db20b1c7ff2ae22ada05ac31f016a162c6ac85d5110e22248a987d30d522654ab88b17161a058c58740b5863e02d42e9858b1ab2175444388891116454c8b087a906c60d741de868f0f2a2df45ac8b790eda0e94228872d245a1a2419e94af2ca91a3e1e483a129550d8e2c585d5110e454c6ac8a0928fa1d3c9e186c516c102d618f80b512c2221c44491530fa645846e4868f2ae22ae45618363127d1a3e5748b0906c62b3a05ac3bf193e162c5048d590baa33dc3ee864711121c9c394815702b205743e99161127202d44798c0e86c70d4c9e940b59796263405a43138766132c1c893c506260d8ca3244cb906204d4974431f93ce0c7c34784cb09a629e25b5cdc9174d2c9e599885917fd22464d98bd08d1f1a3c265831f16d603b478e896111221ebc2c59519164d2dae34784cb063e2c744b08887112245643d79233151e2c9e3dd8bd0963b279c572431f8d1e132c58e885509a60c7a58ec4cb164e2c7456cc9b315b12c9e9e18acb163b0efc2c58b0794121304a8348a39b92297a18fc31f11452b2e6ac8aca958b13744154abb86920e4c15a95da8c670d5c3194aab8176263a551c08f02412a863649532953b053c7784a9b878e49b2335c6c90cd51e5e3cb87b2952b039c075802284070184101467b8fa62bb4aa7867a951f454c8ac820113052a1ea8c8ada94fb086c36e4a719ab22b4a359d3a12ad61a2435980511c8a42d405d80eb19e51a2e6e486a915450ae61e1823912c2221c44491530fa6372415c868b2b42204ca118ae090271abcab5468ba8462b1215cd5bb10ea2b4a11bc359214d02b6a098f27073a13f42c589612dbe221c44487d322c236d40d4936728ca02b424b81330df21a2c969881309c608dc15c83bf10491c8eb06947a8d43047408f803b01a118de3c783a31a461abc69a826f0c6e0bb439186a094c7057c4a3c34918c90d9635480b7128d09861cd86930d5202dc3e887d706ca2094400826094a302241154a4f8fa6182a524c3bd2b09291e1ba8cfe940b372458e4859917e216430548a39146162c54985d51ab2222452f87d31a9a281218fc58b2d26504c2ea831f14bd28163058a8c8d1f132c3478a0508022e34ae88abb0f1e319c5b58e3b1ab22d72502c4cb0d1e10043b4858b0baa5464443888916d645648a99161140a50a46aa919102ae1c9c4798b5c940b4584a8b93c3127d192e04481208b07) (ReplayFast.packedGroup 6 0x2f5c39783b929121cfc606857b028605946db80f305560acc46c86670e3249fc93e8821238a1b3c173954b0a8207d4213866484c70b54a8b831b05aa00e43b183a71006300c606826316f603b43cb4263807209e41de8a71181249fc34e82631c7e047218dc31b29120e341d983d51062454c559872f29650c6e16a83b30d1e0c6c0768f1d07660e341a883d5106220cc8a987d328fa1aa4615468f85460ecc1a88c9b2a2e35bc6154615843a047a286c8730916209a16ac2d50a1a56bc5eb450d85aa300c57586a90fa214345478b7a8a1b0b545758c030d0e1aa2270c3bf0e5a13821b2c8d70fbe255216ac2d529124884559838d07aa319c419966f15f90b5616a83b306360d443c0431b95fe2e2a16ac03907660e34164876904660a8c16a84f310fa49fc34486cf0da615e4586903f207620c441986c30d7e1854412842b0dc61e64458870c85ab15e441987d316250a7e119839906c906de4548976833327eca25414193be159201cc1992ba200e45588141165a339c591403980720664b6a83a30f1e57440db85c90efa1bdc14f8ad12b8a2efa14fc84d102a206c8ac83db24661aa457e41b7adaa57440db8ad1178a0e643bc41b796261f443ea9159103248cc4268707160500e60cc814117420e4cb6a8be92ba22b7c1d1878f162e04ec35487d10faa456440c80390b9253843be869d0dee074c16c8361245e06dc3d08b6e80731aa43ea886d10321f448ac8b1717420e4c4d680ff17da25443b7815d02b20d8401c80dd036d06660a0819916722cb41d6810f164506660a08199175a2e84125c7bb048f1cbc6a24199833204ec0a08bd7048e0d6c14f8b7b10aa092a14fc72f077204ec15a8341072608cc5248825103e1f4440a88c90636229c4268c0d02ae300c37b85d103860da4049424b97ae1cbc1dc82b506821cfc60690db1336092440f4199848e05041ad824b05aa0d2c09d829f01da0f2c1d98ab31a6258245f78835050e0adc3e58be102ae16340cc429f87261a3a125c34b029e04ec12583ad056a3ebc12489f8849704ec0a7839317da1c1c2c2944b1bde3ed43ea80790b3a206433b8df105b509261c9881729aa1ef2123c14129120d6cadf81410a1a52241ad8715206627ac2e484e5048e092414386ad209e095c12a8f05201e030c6bb81f3053e284c2938dd10bee17cc8f4873d132a15aa124d22107262acc15a88251159091e124824b048e3c148278cad201d2ace6b78be893d7053c09d8f928e2b0504a448714911754ec87b468f93d62dba286d2991115050637e850c807304ec383858526c2050416d8def00721a3a2ddc0ed0a3a3264678816b047e008c044811e8a1b2c9c10085bb172e03b43018aa119e23c74363836d0a1a2aca5cbcb270b762eb459c813b07262bac54787d10d52069460180a916ff1ab42598d77190116ee1c78b27040259242dd895d0c0516ee5938201071e59243c08b7f0d5a0ecc1c785bb156224245c6c0a916ba347a3c0c20107660e3c2dd8ab11ade2bf2286c5c90a1a074c3678780971348fc7ad4b7f8b762b42593d649164d2dae2b2825c96570f2428e81bf16560472453c8a703592c9e5938b7b16fe545c5b54b278e2a545c5c483f317191c561d9838f164e2d8c5609609027620c438a860fa2b2183a593c3f3164d2e365b18d3117212e265918d3116a12dfe5d683bd181a1cb4362878b1976235a5b6cb7b16d70fdc5754ab3975a2acc6064b5d9aee12ca5a9c341162d0fee2bb942a8557302460683fb09be0aaa595c16b0ac92c9e1fb8ab0963b2dbc6738b62962f0d3c5d04b138c161aa46134b0da0821dc481e435f86be464a3bcc15f069225421e8c57b0ef10b561a282b5049a0ecc1c687bb121220c41248824849b0eb41c683d1106604ec15a824c84bb12cc25a841b0922008a126c8170fa6069416a82d904b2093412e4aff86a235ba16bc8170f7a08c416b4add8e5a50e4ab84ad98e7e54ec000474586f61d12565c3952bb50516a10948102890b5e1d482d69567073c60448a7816e2ce20e7c4df0ade229a0e6c1cd039e20921cbc343072d29c624586c514e12a9639694eb297d29c63969434939717143c885e0934b026c07e48e789160efc420485789be26922cfc8e728f900163cf80048a7710a436296d10a76055c2cf88570381234ea3e88d3139508362e8820c94d30d5c86249818b82148a17bc3a505ed24661ce8c6088a7078c8c484531302246248ac9150869210626f8840945b5694b0448078d52201ca3e46b58d6a20ca511d18305b528163e888e8939715bcaeb49a785760bfa4a1c72f12852666000919720fa1d348424995a3ea4af4b2e4915942e24524a5c239078e266249fc3b32a41245632d91ed0535228e0ab81fc911705f44454891922a3722338c13b027a2eea205c57507721cd467b43f582fa4ab2155cdb702ca0fd205ac9e7015a19c449f80b5063e228c1d387630ae6221c44491530fa60aac448947d2ae20aec1ae8b75081606a459381310e320d54a4e42ab863e174c2ba82aa914702d42e98573110e22248a9916111461e54602922d28ca1aec65e48a38ae62224443915322c21f4c6db872d28fa55c41ae81a90262228c5f588751719228e9b386f705f6231a05ac0b50ae622243e995d116d502d62b988871112454c3e991611b922f046db9571245a)))) (q (q (ReplayFast.packedGroup 6 0xfaa26ac4d506221d762698a1e89ab134c52540ad815a2dd20f6c4010ba607b4ae8955f16ca02d44f28b5f0b1626cc2ea8b571112545c35941ed8802279c5ac80b509aa2de42b9888910d61d745be83a70d5a07b41f786f72a6a2dda3aecb790ae622242e989e50d662dda26ac58b2a3213523acc5ff23751c562b2864a8e1b543459247079216063c0c48f8a8dc72c54b7846c39d123ad40c28e7c8d7f587c3e446b38b8e1f4c8b08d2d1b6a4d9ca32813101521bdc344869f896a16d434f43f987f222fa34fc5c71282149a34eca3f1e4e291234bcf2714f51a56463868f8e5a24d2343c565024119961a494a88c6f59942ea950d1112293c54c4623815a2f02307c5890ba9160606286b10afb5a640ea450d83c60752282c3472ab11406074869b0aca1a5a26fc16b271d02761c682a301390f369118f290f12064cb604125824a20921ddc573110e454ca5a403b80764a821dbc5d30b16166c84042f38e0a1d748d388b883730eec0dc42e187921a7a16bc4b3218e10642c042d584e63ae2155c36b270509ce22a846108c63aea11ed0791d3606447ce41db80da48442b441d39f323e240c58e7482df012c210403981160214011400d801a5b5400680390d6e0314a978039001a0bcc11d823d06ea0dec06286b704e20aac1d4919f0b964664b2493af27ce12d4afc85b505aa4bfc0e985050a2619b40ed816f04e631ac1ee835b11150b56a8a93db0d9619dc9cb42ab80720034123c3a928ba08ec06286b7233e0836090811d010603f20eec81310f253620edc19f11ca05bc11d82e882df04bc34d81c682870304719400d807200340f1814305aa1abc4b4952f1a1608ec060820d15b1050e006803907521d8c0a1816f047256841e186b282df050c123803882870aaca44800d055605bc01c898f2d4a02a416b814282df0aac006948902de21f40a18039001a0aac0ed952f0152522416b41db80720034155816f15b20f3443e95612912078c16482450ec61a24028904520ae407c0ee877505c21fb44728fa5006a076c3f387ef107621141db8ff12586109483384df2112089410d86cd1d4640c4a9c909689bf20f484086d70a910ede0af8183030e2f5c5f6838f1bdd077643e948903c60ea40ee82ff06f6462405482d798ce0eda0eec1310afa3fc40af8d5117ad05be1559489007200340f182c909be1abcb5289692a5e08f405483b702be05bc0ee944704d219b462c82d683bb1abc12287690fda15f47f68fe91fb2188c0ee87eb11561a5433c92b889bf078c1d48aeb15be488401089891fee20cc58180a90fa61c648c4913d06f655721dbd5bd17ad0b5e01c800d03c608ac08b808f009a16745c4416f875205bc2be8fde85ab1abc16a8968855700e400682ab05ab08f41ba96a50d5e54bc0f183550182117c96580d304d208243ac42ab801a00e4357896882872bac58183b31311003600695bb007200341558d352ba2050c5b18ba1178a2b441de83490b0a04f40af8c6482871e3c01c8d231a6a574c0a795d116a60b5401c95d10276050c26f8ade82871cbc0a18fba85ab2c7456042ab807200341e0878f2be10296003814a801b02941558bad007259242f8800d03b2368c5eb42ab807202944c79649124d02961db80a516f62eb45eb839500721abc15a83b506821cbc362878b11ae205c16b8acb2c6d02961db82d500721abc5d0834507521d8c6338c8d12560aac5688bc9015217240cf85d109ca029216ac3b723560b5421d95c6876f00e43579649076e14045bd8bad18062bac1ca813b077a1b1428681ad0152545c1388c0d03b21cb4538878b1812235c2e488172bc623d2286c6c5077a1f448a9878b0e5a580a280c3b305aa10ec3dd43b7876e2dec5d684df872a04ec34381a8876f0ec41fb82d486370e2c51195c685ab043c5b142ab978a2d8c1d78988801b00340758aab0bda252a123c78f07d2050e5238636807300e40a196d50d5a49fc1238b39046e2d3a123c039074e050c04986f70d5a49fcb6a82ab291255bc01c81430d5a5b54155948924fe0e341d9898907aa091c5f642ab80720e9c0a180930dee1ab493f85cb2daa0aac60482d52a2e30341cc813d22fa1bec43784890fb6511425a42d582865b5401c86ad24fe0aac6048aeb0c161f448ac8a8f129a03845bd42ab8072050c356927f05aa545c15542d5828600e41d986ad24fe0d443dd898910622c0c8ac8a8f129a03845c742ab87660d4464689891861098e0618120828700e40a182631a9a57443c78b4f156238ec596813d02be0edc2c2894684c7050c59c826304962cb2131c143167200e41d98351074e0aec1318c8d131235445a88b4f02623c742e4871909ca041c29382ff01ca03a4906426382862ce41d9835115621eec7fb860f106108de1d98c4c828700e40a1878f1a9a0e9c58987d122b2098c3979233046e0ee48a981432ba2140456042638072050c6a6878f16261f44ae88e3b074e2b7c628823716dd050e01c82d50636300c0a1887d1812098c5eb83b90e5e0aac1cc813d114e1f448a988550a022dea155cbd70e5e3024606816509be1434a5f4263807221f46048399027a229c3ed96412c05050e18d803905aa300c0cf876304c62f5c1dc872f028617441cc82ab114e04c409e8c090b9249fc27289490d3a16fc4e3811c85571f448a987868287) (q (ReplayFast.packedGroup 6 0xd3c95941eda3f61b6200ec01d1ab207b200ec01d0ba6180c12e80b50afe0cac33a811b159e27cc26746758f620cae2e9825d06562b4c05689e7158d133e2678ac88aff174c12e857f06562794566432b865637222bfc3bd0ba6097405a8675159a15fc4f74675877a372408787d3111222fc57396d51609183e443860e8c07180c2e9875c8c07174c12e860309a619be51080b51b9227944b787d31456007c44489f30baa162451346038ba609741de84d314622884056810f1449174e1fb801d9ab200721ecc0b116650cfe19f838b2b390eee1e293fc85cf0dacb5f42b78e1e0b9a158c13b056106fe21b8eab00e206fa10ac005175d072e06286b70752467a092c0ed1655046e08d8575039617544448005016a14ac2e986b313ca04941ec41cb92de046c00281cb015a058c56941cb92de046c00283bb02c62b1a08dc96f03da03b42ba82b7016a25bc0f6800501da046c0568b2b03962e8a08dc3bb016a25bc0f68215000a03b45d78b190d5a15cc1cc88871112454c3e9922d03561aec054811b0c05085607683cb047203140ea8215052d138e074937b00ce047a06fc5c90a46268c28f40dd8986037c06e882b0f4614dc37284e28cd717cc2fa929e8cb7109cb4846478b8e2daa31bc3c726c918be2c5923e82930e8c0a445cb803a2d8a12ec2c904b916860d0899c8b3b10a4508459195922bdcb008af08b0718bc38f43d987b22b322bccd310205136635d876088672b1448c411b8db2087408d442b8fa210068ac91530fe10fd632f933887df1a3c00042ed85c6007a16ed517020502762bc88370139091e3448051095107c628384a882931e3c85340e383461a2a049c0ed023d001605a8005074a0b2412e82390292174ca2e86b112f6038c4d7919f229237f404981f10f2a091a0f8c1f104720f0cad0887527420b9417682dd0e7e1f042dc86f50629024e11c86b122920e94049891109b20bb417a859707e9091e1348d6b1535001600280b4824b17544439159077e488c67b894d285214dc26192d2800b162c00283bf160d001609280050baa22243e987690292174cb6b8795154e0e6c3008e0b208904960028149024a0fbc4f38aec824b175444487d313ce10ca002c58b059209741e18005024a175444391531aaa536c323915928520564b068231077e2224b6f872922c20e74a3293670856209430d86790b2104962c593c3000a04942e98401000a04942ea888722a60524002942313e6133c56b4125824a0aec1a9839f2d461752092c1491e4e2a1a002d3c3048e5b54002858b0b050016164825d2daa0f0c2c596df0baa26d44438889073258341df87d304621f74a838cf70a0a0494412815d01ba1ca409c8004848f5b540a4858b2a32091a053c23f01ce124405e80a68b075b7c5974567a4b23db22a1c26901ad085610a811a895f47cc99c43b7889a4442120c5a5291905ce38386c2829305cc29582c904ba09041db86ed016a09a426f840d0b8e0f2c257871309ce0afc29381490a8603c41ee832f264914fe7d2818f1d4511461e5819f047207c41d28451140512be33582770b4212ba120c241016909a629582e2848309042e9826907de1e52120c5d3059209742b38795074e1ab404985cb0e2e1c4418a82410db219b429f45678ba605cc29588ff059209742c180ed0b1625c43c785d511121f4c8b084d30ace5194705869c8b070b2412e83cb0ba609a43ca83a701261c5c3888315053a2a843d245678c6e2912282c39903511356337867503a10f36039822a856f175408e88a5111105ce0b9826985924eb412e41779b6a5b145224173816a0b2412e817701da174c4b8817304d21e542c596a70baa22243e981a9035604c4054811b056e3e04217806b07990ade2cb859b08f219ac97f93710e2609da134c3a70d5a024c38b8711062a090414d86d90cae09a20b9c0ed07960adc0b9816d0aca0c7c08d808910510f361e691de885f3e0425f9116879b130425f91290cb6445a18fc23f267505de081858b0ba60b2412e831f085e26442e883cb03861e54840855120ea05dc2e381490836475c38d8713062a1e9a0bbc5d30f2a17441e581c32102154483a951702ee134c25e922313ca0ee4537417781c605dc1c783b3097a0f32217d5170b160c7c1d380930592097438b8711062a090413486f70ba60fbc35684d520f6134c26784bd20d210bc53b850514d51356ac8859c88672a9c3058ae688031acc923425d88020072123d3c315c108ee8ed8582841b5174062823b041905de59d8859181502b6b6a80b4803b00740f68ab5015a1ffc5b040ad803a07b455a80ad016a5b545b2896111121f4c44391590b16254c29583bf141233dca14894d0e5205740ac80dd09864b4c4f28d2d09c604e43d140ad803a07b455a831116b1025e0c9818d25f900760f680ad0b1602d4b6a80972dbe1754443888922b2454c3e99161003a2dc44ab894d2852536c6aa8db51a5a4d9ca32809502ba056433c87290e5600bc380863a812f162c1cf8ac31366175404b8ab6815b07b426a89e70ba62ae4056858b048e2df44b096df11122d9c3e99161288236d4a3293671a5a2ddc05486890dee04c42e386b325fe431c25b93e7020e123c20c825d0a2205dc8ff856708660b5a123c0ad048e1ab493f8b7713fe2c3c3058b7689ab07b426a43eb874e) (ReplayFast.packedGroup 6 0x5ea07ac9ed2c3206ac1018315078e0b0c01b8011003203bc10080f483cf0b0c10083c7044203d64af817b253500de0d5827103ca58641018315058627b410080370442088c94d8121044d00de0d5827103ca0f1cb6682392c32080c18a897307420b0c8c489ed0402091413c830301ea5874470929b045a10f41ee800f044e03fc04786df24061e540f385c10bb200da0f3c3c703565b3411c961904060c544b983a11a321b1c36f879504e2480c100961d0dde0b0c94d843d11c215cc8c489ed0d02091413c83030a52149c2eb8037806e05deb0d8590806f16343b98037055a05dc2054037901620248e4883b03ce43347d680372191079e6d481fb0c8a444207ac1ab04e207941e396cd04725864101831512e60e84363918913da080410f86df0f2a1a9c8bc8121044e03d4155851103ce035a113c3dd2329080e355962c83cf15fc698961b144107767518fa5032242020d5d61903ba09941d283a113da026c054820103564a04afb8047008608ac1138677067a4fdc3d681e70406504c5d242038a2e04ec2648ba683cf2ebc29e8bfc8357077413283a507420e244f680a901aa08040768117044e0cf43d680e303561f448ac894d28262b1a0eec9ed0136586411c83c703ba09bc0f38045062a032cb0a8a9483bb1a2435580510655038e00281dd0006304426384f5181e163c605813d0aea2bb429d8c6707ee3724305958d034e2f645be8baf16760e2405483c7240e556c07182028aeb00142638c1109ea303c2c78c0b03ba2ff409e856d283e545c5be8bd9046a0d2439788d90f961ea40ce84650ebd14ee0028c11098e13d4607858f181604f42b683bf14c62f643e89159245e2a3c5be44f5800a30442ba8aed283e2df4263856d03ba2ff4396957111b2236c8e287ab0a75131e27a8aed098e303c2bac1dd17fa10a41df857728fa23648e2858a89eb00142638c0f1822173ca518c050b3a001460885cf1895131e00281dd17fa30442e694a309923012245c5930b9a528a0eec005091630442638aed0b9e4a0ca0f87250b262df4605813d181e1b141de88410aea234c0ee8489180a0ffc5ec91cf01861dda263c589000a122c09b8c108917001460885c30b823014605848b0aea303a245c0051822122c57685930b82302c2d585a90b4616941fb8d7316fa1f44a25958d175e5a9c9ac8c6717b106e646e87e311b61eac07086c50372196c263448b800a3044a0f85d3181e164ca8b800516fa08d446c87a91822170c602848b11ae209c3628bd90e5e1704605813d0b0a199427a85d526a2283c7e49107009617922eac93b221249ac7e545d3800a30442e18c050b8216762ba8c0a8b170584b6845898ffe303a2bac0051822239c57685cf283e2df41de86c503ba2f641e481c302ae1cb4a1e94be8ae71d943b381d08a6f0e3c9a3958e821b40cc0868f0480f7001403d452d800a2b62282c96927ba4622269cd6504aa095c78b44cf8766132c8ac9153285225346aa94db0a6e130c41544a1816e48ac349848b119a233c42983db094250fc0d6445b80e242820cbc52d032e0002215d4c7046902ee05d8120881743a4872845b21b90fe61fc8acd0e062b4a1fcc70514290fc60028a65145e28b453942d5800a2edc57a8a2d17c109ce16a827308ca11648814311800a58f2160c00517f60d345db4283800a2954b7d8a2e84db514c5134215899a2fd20bbc17721ae1d5c87141778eaa1d4c86a4163800a2db209cc72d077e5322092c56f24a2215a08dd0210ed5031e1a18282817f0014a9d40b58ade215a056c2330f9901de27f88b71172454c40b94c10f0d007611c83a50cf601dc1364005800a00746ac80ad016a046c05f8855024a26cc5cf40bf816a35640bb8215017e27cc267817713ca0e7421581a9027204cc06e8884817f007405680b502ee27940b180bf023635645668b1f130e031a10ac177003a02b405a8163017e046c6ac8acf131a031c5904177803a02b405a8163017e5b5408d8d5915a62f2c592839907f210ac5e381a9026204e4099957b01ba183c5dc4163815a00740b18d5910aa046c4f38baa82c705dc4578d59015a05dc4f2839d016a046c0b18ac7175210ac4f981a9174a04e4099858901ba345a0bbc9e7003a02b405a8d59042a2b1c0e586ad08562c645c696c482c72b3c1888baa818f0e6c1df858b12c228241f88cf70fba541c30088870d821af4394815909861a4443d8811105502fe0628628815b134c056839d0ed202fc16083cf1ab2007451a80b513ca2984063868313e629742c485d50c02221c44486890fa645840bb850526ce02a4017813102661bdc4d984b701ba296420d866f0ba63c72063cd59015a279453080b5017e28d41ce8769003a14ac2ba85730c02222434487d322c205dc2828e0b26ce02a409886f725fe12dc52e89151aee1672056c0bf0582356406380ad0b161c32063c2c11ab202b453340bf8582031c6ac82c1003a56ec4bd862302c6102c3588ad3174637f405f46758d765862160c4d31ab2279c52d40c792f615d406340dda2a645641df894d2852536c6aa81cd01b9031e489801c817f067c1e38239074247041c380c7017e0b040788a190045180eabd896d2961174e08380f08aff1ffc512438586ae5732195c239078e25cc18a820f84720f1c4b991b9041e080c1c2826e84bb))) (q (ReplayFast.packedGroup 6 0x15b41b583e9067a02aca6f8279079e1c842cc94e302ae4c4445c817721560c543088267027604f40da8acc84cf240415788091016480413349019f62112c7d94809855e094c4048ef32bde3bda053c3c307ce22dca4188f506d651bc053941f011e34f408f812102fa039c023802301a204bc2d68a0c814f0f0c1f388b7290623d41b5941f0f92240405385c3141a008ca5e85ad2cf924063e488b7078623d41f3836d06d60fa4a0f841f283605f4a438a95052d1f2604487c891ff3f8c0c18f9691eb0f0c1f3836d07d223d414bc2970432047a47ac5e3078602ac0a785150b2a0f0c055814f28360f9c1b684af116e507ca0d817d1fe241d483384412711239e53e82988a13053c284941c91cb17dcb8448e39aaa405c46b48e18c4648ac30748b7ab860d5c10088b727860f0c1f09369262e0db467894c501ce234e32c86d1045201740f989c52631233609d813d178d2326a029366916f0d5c45b48bfa826143a269c4d31e3d22e64cf84ef02f522de1e3927306d6080419948b5878e5212458c59d0c4613f43074713815e02dc38948af848a02bc541449b8936487442f84da915b1954a7f48ab950a313453b48a9809624021ecc0af07b1012e498804b22c5229e0898f90864f08ac117832719911d463368750914b229480090f303123b0a452c8a51ff2062c75848a5831a065474148a38ba619bc363898b0e01222e1d983bd0a2122263978706910f172c15385d2910b04f42f74099871a02641ea453386aa14ca43dd0071dae060c7e8487990ea112c7654875876e11842248ec4876f119423183b690df11cc9b54859a0f63a740c58fea90a716949d24845874a269a420d2b7026e108a41bcfe9106e3a6a41ec5132d7520de0c18f9c90533fac0c18f9e84cb09949014827832a3f920e9c1d3104e060c0c88fe4904f3a5c0c38e7e90371a6c0e045a78b4e4df240ac5a726dd06f62e181bd29450d7e2c2835e8d330e3c34c4433906210cc4194321864251f2409c8792da120461d98d488fe315eca6642f3869e0bca3f6c83109ca163c6b947e78b8a31723eec3dd2bea008a227d121225e113c89947cdaa261f26023812086bf0d241af46658b1200142c842f38e5a15ec179435f8e5e0ee43818665273a0d7c45b432190f253b20dac3bf064206d23e0c5cd0f2628323d3c13b2bc21e9a27fc57b09fd0dbe6748c450306344a105c793285d059e027820b07020dbc028868904de059a3d8d04f1d36063c7ce47ab8b2e0f443c0895a8f4f0ad409d960a8f4b1a4407087108f471e54390878121350fee930853c86c70d441a785d306c601ec38b43638eea00143ca87a32a2e0d8c1a8833d0eea00143d195170d6e0d3c2e982bb01c6055c0c28d290a2255c463c88d686c70d441a785d3067a1adc002857b0e5a0fec8e288d9245a08d435d83630a211e8e1a88683069e174c3ba82cb02c50feea5f83fb0a821b1c3228427011e19dc0a88cb51bfe1b7c241840d0d71111e83a8ea3088e419a2bec0c50af91e8691785108f1711ec02084228d0b11643c5467f8ec60e9c40183c90b9e067c2e282bb0c0a17f433f86850e765ab493f88b506aa0cd2006d1c511b236da002c00500191dfe002877e8c1b00143064799800a33e23cbc00511c51e2e0028cce8f030014b104779800a57523bac00529111dce00292208edf00148d54761800a47423aec00514e51d5e0028a548e530014560471f800a2e5238dc005185d1c5e0028a7e8e27001454844db800a136a388c00516dd1c3e0028ba08e1b00145f44707800a2f82380c00517ad1bd60028bf28ddf001460d46ed800a2a5a372c00516051b1e0028c088d87001461a46bd800a307a35bc00518191ace0028c368d3b001457a4693800a2bf2348c00515bd1a2e0028ad08d070014575467b800a28ba337c0051821196e0028c028c8b00145fd4623800a2c8a307c005177d18060028a648bdf00145e245d5800a2f222e9c005175916760028bcc8b230014521458b800a2cb22c4c00516a915d60028ab08a7f00145a5453d800a2ce229dc005169d14a60028a9e8a4b00145c54521800a2e42288c00516f5143e0028b0a89eb001461144c7800a27a2205c005182d0cae0028a88858700145db42ad800a2e12155c005168509b61df892911ae1f7c6aa81b50e4e228a133cef52485080e0588c0483f703bc1ee41e7890a099424141ab8a7e415a0bbc5fb03cd03d693289d71fad00de0d596cd047258644f68201078e080c18a8973006e1b3c13386cd02ee4fdc8449075089603d20f3cef11f223e344828f9a83bb053c083859882ef10fc07ad01f21123c5482285ef206100de1e381ab2d9a08e4b0c8203062a25cc1d08d190ae60b0c8c489ed040209c40f280370022006407781e701ea087c0a5817703f609b4155817b03ba267c95b872083bb1e540ee426d8e6e4ce424241fb8d0207ec39b93390dbe120c3ca82658b2a4faa113c1831f4905de4f6803701de58640d58203062a039c07a801904e2087c00881e70d024fdc901844502ed07ee16182ab03f605ec390899e82ef58641e38d19040615cc18a82c32d9a08e44b9918904e207940a5821f13da03541008177044e1c842cc8737133d089e0fd872722f209b20fdc2c3055649f4287817a82ef27b4b0c93f7040205dc27385250a421ba42d182ab0ac2) (q (ReplayFast.packedGroup 6 0x26621dad2a30436086424283b5064a0f4ea3488c6876b086c10c8176873701ec1884367917e1a2a19fc5cb28261c7a18ccda10e1d08c6188807b063208c43874319862208c403d80db073a3c9c2f783192846235c3e98cc10c1e27cc268860c863301ec79385ef073a0d241dc85d528fa05942bd811b11ae333437b87d322c204c46608db528ca183c05486890b8e1a7a118d41301b5031e39783b906860ad48a9881d018e20943c283190e5208c4a724311862219ec19f8c670eb90cfe1b3833f07361804a09852907530e8caef439b86ce0cfc71d4367862219ec1b1871712ee1004418433f862219ec19f871706c60ec41c7839b06ce180419f83110cf61c5c4a182cb0eb90d9e19f83110e2e0b241f8833f06c60c4433d871707620e3c1b3839b992a1d5a1b3c33f06c60c4433d871707620e3c1ea8a8f10610cfe19f83670c010cfe19f93c30eb90d9e3c794130a510cfe1888c670cf50c4612683110e2e0e3c1b188110e5a0b72126c24d0623557c300831123221c1446288cb22a61ea4a11875d046a1d5c319817509fe007a188c3110a520e8c3fe4311aabe18041e28cff0a52464438288cb10320d5c426875c854f1bdc45d426f8f1a336a0c3c1871399073606d826f0ed21dd43ca81cd08a2222c0f1828305b2144487893510d8a43b2141c39d08ce0f4a0e6c0db039a1c9c14187690f2a0a9c3ba83110e4e0a0c1dc833f0a7a4e74a1186c711ae23648b087a926ce519491586f70d12196ca5886450b1a559c3af433f8e4e0f4ca4888310d12454c27d87848623204438041cd81b60a0c3b487950eea0b2487882d907660f4c4188833039a45849b394650c361b84397858b12561a343958d5104a2179a16cc72f0e010a9e05f964285070e441cd853c84df01ec3ae8717075a0d141c8959307a509761ca838f0ba5079610c903281ef03dc152858b0686188a058c0ff016103de38883430b95036e06d80f703ca0014126c717071e1d741a287170f3220420f2c1e501ee036c03d826f05060a9c141824d0b1602bc3ad424d85060cfc41a87cb10661f4c1d6834b000a093434c813b0a6e51c4054853b0a7e1ab497f825d07cd0a0e03d80050a7a0ccc2e9426f84de01ec14182a781f61c3a141c07b0696462a0f2c0f701b60a0c16c826f054e0d9c188869103ca1c421b3c07b0d16221c0f2c1e50be10c461d686af07520c440ec836683cb07944c8852c86230eb4357827101522422137c6af075201ec38085d3072a04ec1a082b5062214441da836703b209bc138823101524a221b3c2b506820e543fd909f0f4d0c462f881d912490b6603d82d9087a0d0415a83110a7a0e4c057813b06cd0c4603d83112b2910f62e982a90c450f9e322860d0e0e093415542d98e020aa42c54249819e3c0c058c0b10e2614fa07bc0db0dea03dc33783450efe16741c595950cdd03de06d866f01ee323435940f78506143c42a871f01b619bc1c786f5068a161a06dc28301b61e3c28786f507721cbc07b878711b220841a480010a5a21541dd871f26a2055c3628d0d20a25a2c2ce40f78e5e0d241dc85290efe167409d8395056a2514359878711ae236449687d3102e1f2c12485190e35036e14180db01ee143a124c59d0f02097430184f481ef1bd471e859d2be6162407b882d0e3d03deaf98e3d0dea0ee42c4859d06820ad409d83c50a5a1cbc2e88855038614a41998157049203da06dcd3905060b6469186f701b657cc34582dba37e213206dc00505b20e8c1f4833d1a6a053c69186f72daa56ec35783e70e1a1c3c38888e902760e543ea881905b607641388cd72516036c7a042d9adaa0f9c28b83e72daa0b64266853e85b30f9c16c96d5099a183a16cc399000a5b5438980cf07460ad41a0813b034a1f5440c82d90dee1df42e48a9c87cf0e8c002875d0c020ad41a0813b072a5b4c3ea881905b21bdc691877d0b22172455d86ec850710f41f384b1088e0a0c3b9875d0c021e6436a4773ab760a0cb6a851719ce1cbcb7d85ca8a2f13343864283ab7606bc03d8799050512c600284478dea34e425843e7888e00141f344b199ce1672223cc67087a1c043ae807b0e1e0d2c4e0443d835e10f42238c670e021d743b9807b126e1c3a223c0050f2a10f63c783e798ce1bd21dbc3dd1342008a1b5c0b123850d9e1dc87a706ce0692199c13b015e3e449af8f02862b0deca5b4115822a0dacb03411584020d5c45b83c7062a0ccc036936927860fa4b03836d05321b444698115045210f400c80ef1aee498c0bd431586ae34a2157c701128a1ada14bd6591331099e3c980a6836b4494225911482ef21d41db88791d8502ae396891e814f0f0c1f3836b283e22dc47a9483014e02ac2e18a0d297a169c2d6817d096204bc2b240ab814e0f0c1f3836d0156023c69e811f095e4baa055c0a707860f9c45b948311ea0db405583e928de507c13c80ff079e0a5c07381770242034401292c3008a06d410d91fb05321b3418a941b04ce4e2441b8fe10d0a39fa133c517106e099c30f813b055d0c5622389d4855f07843f5880d055e3f740c18e8e84cf3a2c2269012836b048414b80e701a20114528940111cd05de1e183e907ce0db445b8297014e520c47a836b283e03fc03c821f044a022410c8117152a0a649fb8177283605f4a43417787860f9c1b682990bc6) (ReplayFast.packedGroup 6 0x5824598945f23222ff2163c1fd0fa212541638a3b14ba29dc4868532858f248410a412b858e2dcc0958a4c858f06bc0db81fd0fa20b1c16a947105962e9216ad61b14750b1e0d781fd10620b1cb048a76858f06bc50281fd877e45648a994290f0e52940ab872703fa040a0d7c1b7035e0aac306832b05920b1c32289d107160b54651883123de0ab2163c32b0c1a34d427a9191118a45648a9894d215e536c06a8c6d055906deb3788d70fbe06dc163832b215e0ab4a118983040202ca163c1b7000a13f427a41b7acde1f7c46b80b70d521f6c468922b058e50a40ab83bf294a1e1c39381fd184206dc4958bf8836f48bc0db42c7acde1f7ca14815711ae0efca52878729b61c9c39786bb03fa02cc081801f215e19245c1429d8f22506c4e783d2836f099c3c8941b170505765d8944b182505663ff8b40812b320c61f404d87220ecc1ea883122a6536c8ac8e15139a20cc8b087d31a5a51949b38db50c361be401781b702ba056404a872b0cf218ea01fc5cf130a0f3c09e803f0bf62cfc609804d228e0d44495829d13b900fe2e78985256e312c1e9856d079214740e181c502ae05ac072802306a20e4401f8587162100fe05d8079007e1afc0cd429d81521a2420242138b4a5b820fcceeb1dca14bc77641cb827622120bcc8af2a8904ae1c783b12a1d03c62979070819b055c1af40cb8e5e02ca061c72d01730d4440840b387a61c1c05c8bcf01662b5c1d880cb17c64adc9258cdd17b902ce05c8bcf01962f8c0598707283e2da41c883d3256e10ac5ee40b98e0e1e4c05c8be30b8a030a05cc7070f260f4ca0d80cc816702e45e780b317c629acb6a84cd17b502ce1ce80b9179e29ac38380f117b633043e887d70fb6456440088d10f2602cc5b483c31436464491585f917322ca4344823907c502ce05c8bcf14d61c1c0598b2904ea48bc56b40f181e22b5c05c8bcf14d6340c71b83f70fbe2da43e995892a0a2ca2078c7070b9e528c1e9858f019b3c9c5ee40b9876603c406680b915ad03360668be301e21c1c2e78391079e492c66e83d517ba20c48a9947d17be04262c794a281e30f3c5358bdb0766492c65b40cd8e0e0334a2f8b28819b29ac15490450f1a1c1a065c7070f1a171438380c3a97a0f4a05cc3f716d202e4535870701862ca41c680cd01962f8a066c78d07d61ab436d94f112b9032e38383b3099e2f7c1368c4d17b9030e0e582390d6203144b48be319b21c8c5cc40b987ee2da438383b31c6e1f7c8ac883101722ca4a2f8be3107e46bc9f183a51731014e5fb80219e4e2ff200ec219076a086c1928073018647ac1098021090e00741bf876306e215cc318840f0826105c31a8dfd00a626448f4817924b20bfc066966703f2275c51f8a45146a1c2c68740538432086c0108487018600742b98417076a0c9403991eb1322086410d8021090e030c00e8573081e105c318832500e605e400c8dfd2ce1007606583b50436086401084850ab6014c1928073003a05e400c92c30212121c06191eb026e528c09092b7023e48240688291051a26dc133835a80a7032c2f187930186086410d8021090a0ed400e832500e605e492c80cb0ab6528c09b89972cce121c96185e50c22084c95b96bb23d204ac21f91eb067a0d6c16482ff2cc2014c1b48389053a2574108401d864a086c01083b5018601cc8f5801d195e264200ec3b50042086410d8487090a156c2ab83250212032c0788073018647ac2af82c7026e32842f192b70b8a03bc3c9835b003a4b5c4cc42c784360c940658073018647ac65094010db108462c28a7a81e310442e1855509524d5417440cb864a086c10c8021090a04241da85570ab6121c03980c323d6032c2088555042205b417480f1063d0846192807302f22a8c92c9667062104260cf92c30f85032e10c832500e6042410892c302f2006406542118622086410d8021076a030c192807323d6264465791788213086409083b50436086401084850ab6030c192807323d632bc4c2821b064a01cc09581790032034411c811f28020a441c3826b0db1008610c821b004247b40bb40cb8622032c8bc410188425bfc20f4021a3da030c192807323d60ed4080802110aa08c2010c3b50202174401088530ac100861928073018647ac0808211076a17440fa8157067a1c9c084831d103e20843e99161106a507c0cf85dd0b5217142e085c31b9209341ac873d141e181444b80212d66332c0eb424d8bf634b45dc4109864a04040ab833d021217142e08be317ba0e744a84109876a17442ee4101864a01cc1da81f502ae0cf408087270aba04241268ad72aea50a2126c33d063a207c41187d30fc650a42ee85c50b822bdc69d8af082131a7438391fd2465030e10c83b504360c9403981f5067a567c33186610cba05dc08085d102da15842d284e502120b1c9438853049a1a6c09080050182030ca7f42c78dba03fc1e285d1250e0f7c429917926c60a341cd82c6821317442ee8707077219144c486ee8203055c19e8179025a15842e6869d0e0e48cc3f0882111120c72029cc8500a63f1c7bd8ecb21760404871405382123a947d48f6700a600a425f880f216619042af90bc8213042401a802b1cf504260f087ef24024b2445093f9188619041f881091d86157c76843f19eea157c7bf4101806a4fd408043e78e42))))) (q (q (q (ReplayFast.packedGroup 6 0x12e495b8bfd17ee0576a2094251189050e0d780b9807e012c32280b915c6050c5fe815d17f209b4029415d807e012c05c87ff15c5056e25f906e8287012c01f80b901c32b8c07087ff17f10386025803f019719143c6803f0096253c32240b9807e012c32285cf283e0f24a8b851d038a070c8a392a917f203940ab816b0d4e012c01f8bfd28fa2a94a5d88d717ee2e948b094650d12050c3238b310b3e2fd204ac39f078a173cac18d812dee1e4c1058e3b2695012e0bc804b0b8233ec04a404b82f202542e7804b017234ec065859929460382065c0b9009634ec0bc80950196038660986a904ea2cfa065c09502f2545c05996f70b9e528c2a98308817305e404a8cc30096307430582751689025604a96d502f2025414e8179012a02e4025815d0d520b5204ac04b1b9202e404a804b02f209345dc815b14ba099c5ad80e10195056e05c804b1772093404a817901b2032ea29872d04da2ed205cc095019602e40258c6701660f041a9849f234a30743058b44819705e43c88e3b11ee0f4a04ac04b012a2bdc69d8af11b922b2405cc1790f26506c1564095809605e43c88095159221f4578860b28be2aa204acdc9009705e402580950172330c5648179012a02e46618c3f0dee1e443ea886d10fa2bc4a9a88f715e502e604a81790f22012c3e891590172029c065807d14b9032e3e891530fa635543a180ca81731f4c05c80952daa05e46be868900961f4c5ad82c717620d9414f409582f21e4c0bc81d72836025402581d702b60aac56482ad9c760e1a155c04b0fa245643e981790c0e09b405c8bb483af025402587d302b63c9c57880b91765056e04a804b0fa62ee405c8af6812b05e42e7815b0bc2178c2e0809482b71e4c0bc409582f25bdc2cc95170aa60c24059404ba89e012c16480950bf6053c37e872112fa3e8204ac04b02f21e4c1d481790b821e4c3ea87cb0fa2456409d834f012a173cb7b85e90bbd025657b81790f26181ca0d8c208097513c05982b5072a0b243ea881902f20d0c47d804b0bf6025460e404ba89e02cc0bc879305921f5440c87cb0fa220742e081d7027621343e786f7187e30842e6858f126213948b1804b115218ac6298563029617d418f815b0b41075e3c996d50dd6506c57b8cbf184105e60bc81d70fbe0aac1cf8e3b201602cc919869c855705e4161941309ea0ea406d425bac221bca0ebc7d303ae372416141d782f238ec059839f2016319c34e41798f1e13d4a0982c302f21f4c8b08d2d26ce04c437b82fb0166319caaf869c82f31e3c27a94130586235c9e19423016504262e6810882b300fc03e8ae281f74d645d240b998ce1d0c059403f807e05640bc9187017100fe01f825b0e4e03ec0ac8179230e0ecc15583cf227e2aa406c807d2a1e455c3ef9159167a1aec3e991611062170c0eb946526ce219405486890dee2c6c25a8241252a1b642478750807f096c39380fb02f200fc1d982ab079e28ec51387e5149a132c267831322b2454c08180b3129a50a43c485cd01aa130c0ab86bb234620ac8f6965084b7096c01f817914760fcc1568a4c84b703ec0bc825b12c62c44156c3cb0556173c01f83cf03861cbc39680b302ea040a12dc25b01f705640bc9187007e0ecc1e78a8b168a0aa41eb883122b2454ca3e810328c603ec57b9517016505e64fe817902b20ab45dc82c115ee0e3c6518b871286346c05942c182b20ab41608c19033e27f45dc8179109e2e1c102c3cb04090b064fe8159055a2ee40bc8971071e248c5c342ad87be0a143dd803f07660aac1e788311066454c8b0947d26ce040c4949460850b0d5417c417982f200fc0ac8a8b07660aac1e787f7115505e601f815915160e441e780c3020505661c782ab28be0a140ac803f02f20ab4513894307ee02cc1658a4c855b0ab42668aee855b250c65195b501660b2c58841798556517c1428159007e0ecc0bc82ad07662422156cac91762543c52e428582b20aac2e2945f0f1a0faca5e803f079e040c18e8d31159256d452e4281a6b202ca0f2cc8d0205056625c82aa81331cb4081403f871e079404c803f05561e34a2f83b30ffe0d440ac8f291ade1aec60a86ad0db5079601f88f70555026601f82ab0f1a517c25c85c515520e3406194bd15e500fe15581e5076600fc95b8c4d183900fe14081e507220aac1d9835119ba0f5441987d3256e0a145788c13013200fc0d4428585564adc5788581283e2cfc1f98b8085030a0415581e504da0ecc1a88c4d13c60132140c1e5055617341d98c4d0f761fb460e41e583ca0aac1408391191a2bcca0f83510b0e2e0a140cc8d184107961e981e50ffe30820f2c39106a220fc794881110621aec3969159151e38545c180d5050a0a040f2811e85570ed419582ab055202bc3ad860c85570ed4195807b0c1a0f3c15583e309ea0ecc1609609196e20c4205915922a638dc11a869d0d4a0ab21f1c3b3076a572430643b5800a13d41da83df861a02ca1dac3df2a2e0ed21efc00509ea0e4406186bc876b001427a869d098e0f3c1b1804c87170d2439794c8870f51a40be873f2712402218fc38722620c7c89b4387870e1d1c3a9912e870f44cc3a49126863f1d34896431d96622c6c6988b4085ab3724163d45f163506de3c9941a825704ac0d7cc67016504ae0d781b703fa2314418812b058e) (ReplayFast.packedGroup 6 0xd0e224802086571104010432188ca008218fc4610041005e2b78016863b0f241db431387921f72101c203058d0c2e22b849a861300b434242fb87660c82144c08f05110306060864a85f307b4b45403b822e00ea16ad2a900090b2ea3f8004858f038c54042c3922e07b2160c62b0f150ae63f381ec855f12e40024187a6d61a8c10a4097812e061c6a840a5802602920fbcf6f03ee3d12156c45500410aae4bc810329c2035a153c24516ba134a063c39d054e1a443459191018e2312153cc6728261c3a0cbc19719f901fe03f8020802f005c42b870306ba21b4a3b429f8bca210214ec5eb03010a061a8874e84f70d4453c42778112020c011406780ce55b47b4817a823324bc24980a3023109d64148e9c84e73154010426d8146047212ad51523e9094e240830b0041093600c801301f9090ea2f8004842b09cc2438020841f412425f8f5483db00141cd41d78c62493a0e3c3cd13e907162148020836b0d5c07780b101fe033ca05417781de04ec05880ff019e01ec54e41598f1e3c52077c07b02b205dc0da80ef1482172a077c3bd01dd06d6077807b036905de077807b02ee06d61dc870e82ef05dcae1815882f30454678417780f6188ca8287d122a603bc0ac83bf077a1a2c2e583570c66453c10081152a0633c411f88d281df01ec0ac80ef0b3a0e8c3c795df01b503be03d81790c4603bc266860f0d6205dc46b87d31b6a34b405481cb25fe06be268802082f301ec07791690b9503be0d7815900f605e434580ff04720e840cf91af11ae1e2435d942d01de083c11841af80f6188ca8287d122a6056407f87890f0e1aec3938649046105e60ac8e370fbe1f8c3e988dd00f605e4a82862282f301ec0bc860f0a32370c0e58d350b3905e6b6a859d1b6a02a43148177846a172a0acc07b04ba174c0ac868b06c658e20acc07b01fe174c1188c8d2a2e17520a1d35b03d903ee07d843682572c1427e8aac82131b4485080b281f74284ac891de81db1b24336952481c328440708f1904aa3cc2070c25304ae42da06fc4eb04ed032e6e4813b281d02fe08581111dd102e62c584fd0e1902ce24281770041028625491b28127507c0028855014222dc05f873f017202cc049808f0b2e18bc1ac8a3d0f0244aa059c0ed023e02e419e941f014222dc06d885501da1cfc05f82b9079607142d68c9918de395c05986a123c610342b682a71b8d02ce0108eab0b36089405940b9a83e028445b885501da1cfc05f83cb038a32641f083e906da26f46cd86d1023e023c010859b016716340da40a181422154a0f85bb01b602cc1d9810f061a1c3a059c2af0ba50286076811f10aa3264a0f8005011e16ec0108eab01425a2c112859b017e1cfc22740a18f2a1dd405f90f880ef1da406d839b2a2e040c03b8b7f062213343cb40778c4634c429e4053833e16fc05181c68097120c2228020807f1634010c077007e012c322802101422e9448b8bfd00a6170405c80b3015236d43e881fd25062b8a059c03f0096014c0598d3f0c8902ce025803f0c8a00840508ba5122e2ff405c8a770d1249742fc8b310d622fd2029c03f009602845d280210c8a014c48b8bfc80a7012c01f80cb16621914010858f17f202e40508ba500a61bdc2e08a7709fa4974a8280030ffe2fd434487d115c648ec8a985cf28fa508c8a380b309be03842df849101f612cc28a80de81f73624b1140e18a0e1ce206fc4b726aa106c3c140cb809600fc32280210b1e2fe40508ba500061ffc571819f0196012c01f864528be2ff41ce80a1174a014c37b88d70fa645840d48db528ca04c405486891bed032ea3e94230502451a050c03f0096191401080a10ada163c5fc889102ae05940b080b310862b8a050c04b007e19140508bfd0196173c01f804b0c8a00842e088ee8197012c01f80b914ee02845fe80530dee0084571812b17ea466459880af072a19140ac87df0fa60694098932d0b5a243a050c70500a501de01f804b0172085453b4053809600fc0298bfd0ec6191401085c10142067c2e7807709ca16fc06f80cb1749037e272858f0e320e9c93f89310946037a065c021014201dc01f804b0c8a163c06582db0165032e0ba8f1d0f3623e496a4077809600fc5fc857b0e5a032c5d2839502760d3c03b40cb809600fc0298bfd00421c6483e804b007e014c5fe8bf90c8a1e3401f804b0c8a00842b6805317fa02842e7887d174a22440ab816507da02ca050c03f0096014c0708bfc80a7014c01f804b0c8a0084050810917f102860259367118a454c001839d007e02e453b811b04f655c40598ae316e6067c94b941301f62cc2029c03f009602e453b8ccb11910086025803f00a6050c025803f01962fe4322802115c6173c5fb80b914ee028405987350e7e15bc0bc8b31015e3cdca5180ce82f3012c01f945f0c890286025803f0c8a0284a2f8b308143012c01f802115c62fdc05c864501962fe40e78ba50ec60e9c40182bb0792173c53b82452a0a1f4443894ed02ae071c1aa8d29014219fc12141438b32032e01f804b0c8a032c3c6803f00962fdc09e8a53009600fc0108ae3019619145fb85850fce1bdca8b80b307720e2a065c04b007e014a010c04b007e2fdc010804b007e050c0658bf88287012c01f84e117ed02e60a180b907a5050e05c80b3007e012c322814315c6)) (q (ReplayFast.packedGroup 6 0x2014333817716561c6c05b81ac82ef0354072828b03ea017418e4145aa020c4a02dc05b028a1da4a8b87aa80b705149e195170ed21e541e8805a828b051418882af02ee19bc11b86c282ef051418882af2a2e4f0c3d5414581fe072c0a2817707fa16220bbc0ff03965b541fe8176828b02bc07f81cb27860f24a8b8cff0d661b0c0a2859c83970c44077840709a6072c20f82dc880f134c20381ca89a7036cae580db0ed20e6c45141cb862201ec3d1831106c61da406d825d039634142e986c70d06512c3e89159151e42bc28844d188b622b499c44cf80e2012a265c11f1cb61202264c1211cb60852263c7030255130e1f1885f07a512e666b961102f512ae2e19354828312ac0a044b780560202258c7050cc9126e47692408927152c21a44918be62652243ce9306ca4162242c38d1d3509be1378b3289072ba40af8bd489031b7422d804a88ab023cadc416f898212f47ac401182de146c2f98455002247d2234c2c71e4e2ffa232c4651d260e2c74c446586421192233cf9b064239d2232c38d20b9118e80083651d091186230832b06ca3b02230cec9071a440222ec38d070e441222bc4570b9e528c1e4851d038616640b5864688b3395c4ba80d088af173c1e488d5038605ac28044558bea106424944538642449a228c44308990ede1db9066812f2ffc04b8c28876f42041db8ea2889f0d54acd444da0ce0cac83a44118caa265204bc3b3071e025a14ec11705390e4e20883928897112c82e832b20d5112e1c5835320b111261b1953e888f38b44bb4445800a0c4221fc13b01dd0c0641883631c410aa6633858a848751d436f41fb83b6047a0f6c1a12c61077e18081fa836b0da498d40f781ee03fc21f40f781de04ec0da80f701b501de03b84cd062101de188865b00ee0aa40f6407786220e6c307865b03da090c12281df0e36033c03b869288830ff4118443f84920c420f6c1ed0cb510f610f90328227044c184404d86a20132216c42d087a14c429c8f74887b33447a3442d9eee3dfc2978f4a88571b4c10a40f781fe0e6c3b4833f01ee0a94311858b0e0a0ad4a3c441f839e1b1a0a4c589054a1c7c0a495cf0a1d0fae1958f5687af20ec44f83ec8427084c67643af800e108a1c9d05d055a41da1a6d36b142e047a1a3d06707160cac20f908883db09bc0f6834d0e1a0e4c1a383ad07221ad41ea4393875a0f5a1a6c1ed04de0d341888393075e0f5eae4860e875f09bc14281ec87270ec41d78693012614921a6c391079e0d8c1a68525087622321a6c769006d090e07f962f0736183a0f6c26f0e36036c1e781ed0c1e090c18887972c1220c48ac91532a2e1a4c85794db0cea1492183c1fd10610a8e494883284df14fc1a883b30f7632344c4883316922d1c494858f04de2d32141d0511d3a06247f54125827a0492130ce912096062c7ef420b91da5ac44c94133a6be4bfc0a740b5827a02d2095c133155a1b94095945f160904ae00d8ae702662ab437283a12c0e2b6c10590c5157a0d64095413384c2029c5158133054a006c57386e50f2643141ac8a3d07f243ba130c01b04c22b9a099c01b15ce1b9455e83c30266537c582413380362b9c55e80a714561b943b4879329a20fe494b401b814e28ac141801b127e2be200dc6e502662c14a2f801b155904ce3b481330507029c51582a905062ab2130c0a714565b542668af8814f1b940538aad05062b9c3c98d39014e2ab4372828315ce211c1e08adb04ce2af4a2f8b0502570e5c56640a784c22b3437280a7218a2b9c183812a84c31b9405390c515ce0c1c58283b305462af418684cb15b6454ca0a8620814f029c1a682611a722b9a130c0a7060e09821a6c0a70dca1e4c3c68ae704c32c141aa830d15b5029e3728acd014e1e4c3c68ae70257572c58240a7867a1b940538ae7060e04ac1d98af90b860fe437285e3297a15b4a658b00814f0cf437280a7157a08cc2f1856d159a0e4c1308b050b8a33fca5e83c116021b14a188ada84c308cc1de86e50e0a2b7458087c104c22be2151c283155a0c1c1518132868b0d5418dc201051104ae183824502550c1e1d986e5060e2be416a85cd100e2c02183c6e500371e341d983eb0d5a006c566814f0dee0d3409d89091faa096418d42838dca517c58283b308562c1414188d126ce519437b8689060e18b43d64307867a3392141c7af0fb625dc6da833d0152114a099cb0507220ecc0998a2b227e4e4c1eb8c7d155a20c4419868922a61f4c6da80a9046a2af49d883f882672c141418aad07220ecc48d95cb25d24e4c63e84cb1066186c34691530fa634b46da813304a2209418687870f121b9c3cf86c110cd0a0e582839107660a0c1838abc85072c141d98239085a2c141d98af9025600dc56d83452b960a0c0f18acc885b03148c4842bab922b32092c125288510a63d08682883f1a8c83a441b8622173c51285cd0ffe007a20bd47d06ba1daa209c46f274d026604c800081e341f40788fec88230e2c18f905a881f0714834440b9e463bf42978f20880f545c2bc44038e5a20421f8c0ff0461020621f808087db10fc33443e3887e136a1efc43f08050f4e21f8406879b10fc216402188d200821dbc45d00410ed626b802087531324010438d88b200821c5c45700410e1e231802086db15dc0104365889a00821a9c44b0041) (q (ReplayFast.packedGroup 6 0xbdc0b1411ba786043e0028025088a043c1b38311116e0fdc19f410f80ee009422282c72826174a03bc3cf06c601dc1c88025088a1e541d98f290d761b6c34489dc821b0434002868318ce1c02086c07707220434180807708020436002830d0d2103be45e800726fd030676e8365223901de012844500ee167418880e30696036c1c780050a1e0fdc79484d9067d01de01284450622038c06d80050a1e01dc33287e50e3e009415d8445000a0a84287407781b600942228311000a143c1fb871f04720bdc45a85ec800b01dcaaf800480f71f24b46400580f60094188809311160cf403b800501b60be40e6839d01de088433b80c111ae237c8a9961f0f5e04d41ea853c818303bc33380250622001406d839d00ee0734049888b01821a2436d86bb021a0f547fb883304ae587c2c5803f0e5e1022086c2d90f0903be01283110126222c00280db0dba1b7c35d868928ca277446282d92af9030601283110126222c00280db28ca277446283050a2101ee03b8e63004a11142244077804a0c4400280db00ee0e742718093088a0cfc29683190776338c0b680e50d3609dc34380c111620b6c3ec8233096101de03b8025088a001418880930ede036c1ce8779067e10ec1ea4077804a0c4400280db0126111419f8701072e174a01ec3f70d21009608780ef004a00f41f886fd07fa0d5ca098148807b009407f844100f603bc01280ff04920cccb6a94130b11009603d8025023603fc21f803d0296496408d80ff087e01dc03d8025007a0d6c077825d23aa02a49af81a513da1f444459159121210a201ec0ff007a01fc73a96f11f22042c79f403d81fe229c73a80871f2204440858ef124f63cfa012c43f007a009404688a71ce9009607f81cb09e601dc01e8025000e10fc03f8e75043e0894abf80411f1a3e6c7c88ef11f2a18641b59408807b00f4021917880ef10fc1b18f9300ee010c01e810c80ef01ec07f811b06c610fc7c980a504ba4aac7ef953f027201dc081816101861a0a03bc0ff03960a1c03b413981fe01fc64b411b800a036c3b4807b06b61122087c0ff000a08c200bc16502c22b8400b8ada819b15ec7f240bf80f209840c48826816302c451480bf18ce29b205fc0bf14be03349e18a78819b0f3c13d80b114520e3c1e783111c4220c441981fd0fa6563454640bf819a29e405f8199151902fe18880b11452033405f8a78819b02c45148ce714da0f04a0980cd152502c608d8a6d2a2e007c0588a5f0622043c53c8cc305e62a4a08dc0b114be0d0415a810f14f204ec1888cc32c962a4a058c10f14f20c449e18a6d073e330c549839d1b025bdc036815706be2a3405885c10a56046c0bf86f709d2051cb34852304ca149a087c3cf03ca545c5368139021e297a09cc3b302722a4c62682c3151904e61e7876904f62a4c1d9838f062235444c489f702622a3437b91630267100c06b410f875a043a08ac63f01ef0f8c43083ec81e7400c2989120812b4f9498f405d81e60c4402e878d1489017604a8a3907660d44188805d003e0e4466e83d5054628fa079c0951472017400f80f3046e28fa079d41b062102fe1839608812b017400f80bf148a0254066c3a329ba0c4205fc05d003e02fc51f80cd143a057451b849f282628d2066c3112a2e5bdc0668a36817f0c4402e80b1836e007a04ac3110b9a0ddc1bc83ab07860f141e08a33143a28dc39780950f221e1c52288d722c2510451f85c10b1e13942df848903710256188941b147e0f1450e83c1146e0c442e689cb12ce291202ec311191a28e402e8a350a561e4c71d8a370e661cfc04a8a3706221e4c2958a1d02d205f4804405d869e15ec02e8311016229146618139143902c602e834f0fe1017618886f70e0a30fc522405b874208e4ad083c305ca481a029c71118ce1ca2002c0f306ae001408a820102f2540c1c281b5047e05c40b595df00461b4402e400582b203cc002831101ee05640798357016200141cd831100b65b5419f8053026602fc07741338cee4cc420681330db216d42478dc70eb21b2a05fc43f18d601fc05f834f033902fe18287c680a7171c1e484e502ea3c744f88b15029655ec371805306fe1d943b38061066a1d4419340539e3a05d42e883c9033e16fc029848f028a008c39b87510b6d02c607983fd000a0c4405f80ef072a05dc05894130ec105de05f80f3000a0c44077843f034a1f6c468815923221bf42c4415987fa03ca05fc005062203bc1a780f3000a0e643448311015e05dc3eb880104be10fc1cd80ef048a0d5c0d6944d01e6001418880bf02b20cfa05fc357022a02fa0d6c245066505de21f88fc81e70014188805b079203bca8b8103191a15ec4488157038616bc079807726621ab435883fb0cdd03ce0df859b081d0016a8b809302ee222c002879506c6024c07986b70a420e3c2c340f386c60014646947d01e619bc46b866722c2090a0bbc357000a016ca8b93c301260cfc1e491a502ee06b459580e507c20e2428e81f511ca08d417083dd063a07cc2d78c9d08aa31ac2cd828b022e431c3448d9f0ed90a2e452846306ca07bc759423580161c520facb2b01ca1474173831302d61c520d6c23511ae45848c888e082ef0f241f08389234a024c00293c3067e1474a8b80ff0d6619942ce834f2ae20ef411986c50276235c46d80f30fa6) (ReplayFast.packedGroup 6 0x48041a0819d0a8a05e40c1855527b63f3c79c90bf1b1a009c30885f303c247d4164815286830ab444d9005066614540c18fce855b0e1c891410180221a8c8fd800703725a32008c03104aa44349ea8fff0022060c7e04011806244348fd86a304aa11740bc93e4801300c419f8d5d20be241c0ce80110202002400391f509ee17cc20e850b05590cfe7218e070c56156219bc893189d09560188ebd1daa18ac32a8255111e108212ac1270caa18ac35191fb257a06740038e71084605e40a286d109823b62018c3211d7a00c418f8ecc80630cdc2a8803127ae20da018c33702f24f6c75386190aa23a1c2a7908f0a8a06746348d5d0aaa39a48f680311d5a017c3fa920103c20b243a38edb25c6095219bc3330a260cdc76d401180221e7219bc88309190cce21b84350be60eba0a4c17f04f9046e88d83211d9101360a4833f26d6013408d8149067e4dac026906906a641da10ed5cd1c2e57343dc8336809b05741a0834b02920ccc6bd8343043a0d1c19f825d268605b4026434b82c6057210ec149043a24721a3c333029235ec10e829b0687045c0ae82338da608ca1a0c6d102b90cfe0a48333033a06e411a8442861b0c341c383431d910c367698365222d0b16162817d0e7e04bc8b584ee809b0c344b58b79157e01345c94335834213a42aa4149866605740908335029202cc368833f06820d9483443419d9e12f4761433f8666048419a8149070e0d0c74a433582e2049c9f84333872610440914149829206741a6431da0c241642628f56845f05a4115822f191e47aa13ec15d038205dc18e834d02e205641a3907506ca0d4c7519089043a40c4031864f043a40c46bd904501fe5a3c98e909704fa1b347b2811727cd0c761a6907506ca0d4c751908906a2089482b430180f20c8443d42f7a1060d4c836428189d21662136c281060204e434480030da6014418e82f702f21524b35804b04da490400494fa82d70f240b5886885ef1b4c18e844b06021664344805102fe04e400182f723650c76140889b06010c4e16382f314b50c4618e906285030c4418081390da60a04189844b0d120144001826d27b10c9e826838b208d0c761c5908486271b4c1408311069a112a188c2810d9e05b43698163060205fc09c800308960c4c18e832712f2230448e829b26d639b4188432780061a24028844b27b21a248f6892f123a0a6c8ea8a4b14ae0d44304431d80060c0409c817f0da61a2402882810626112c038831d23ee4f6218ec6d30502285c22543138626112a188ca1f1496318c52b42818d1201440b686d302c60c040bf813900064f5c132966b0c624c144d8831102f2144c283917912f216fc33e86b908ce0bb4422828111e204ec18c8a2114b6318c5334319a53a070a17bc50700120bda136c92f04da53ea189c19f037e070c0388a1707964d249ec430186021b4c1c9430193621b4c0598215060259aa188c7c923650c3e398835a861b0db424e4307835e0ea40584305a68610c408f43018372241c0c3427187c6217cad8426f84e21014640826e85f318ac14f41a3824e068c8cd42f7a9f616fa172c27100bb320402e41238246416c195906885c305a44f040058956001216ec45700090b6e8e6800485b3104c002421384260012161cff500090ad6245800485674e5400242af93020012080c10100090ab6454800485531424002426784ce0012132c26500090a8ea5e80048543206c002429f853e0012145cd3d00090a1e2d3800484f7214c0024261902a001212fc7410009079e0f3800484bb22cc002425194d20012124c7770009090e3538004847f24a40024235a946001209bc137000908ce69f80048463329c002420d941a00120fec9c3000907d6625800483e35bdc00241e5987e00120e6ccfb0009072e46a80048383506c00241bf838200120ded0c5000906e695b8004836f179400241b5a50600120d6d2a9000906963928004833b1734002417f8bae00120bcc58f000905de2ca800482eb164c00241718b8200120b6c78d000905a62e7800482c71e4c002415d8bc600120acc5e1000905262ee8004828b176c00241398bb2001209ac5c50009049e2e1800482470d0c156905882370d0c18f906a823319f408c410f871e3ca2086c86f01bb116c08f40dba6724a8c14d40c783e2526205cc005256e170c09b91cf096a1f24a4c4077800a048423e847b0379019e3e4804a80b7001402185eb024e019c95b80d280a701ac850403da546012a017c39113990096187822a800b01dc08680db000a00bc34883b92846235c3e9916123221a2c6da80a9007a5b3402d807701b600bc00286912846009446b403d800a02e42ba4025a2c25194344800526ce131c3e98db501520094188811d02420934032864712721a4a017c07701b600bc00280c7021900be1df8077021a036c1ce803d055202e446b87df00a6536c4a6942913061aec06a810f0d1214d4a039465024600bc46288cf01ba0f6c69d410f804a0c4430a86d881730e741cf87d322c236d4a3282510f7a0acc1ac8d4080a7235c3ef894d284600143d2403d80ee036c01e810d073e009418880052b12083201ec10d000a02e4ac4805318ce00f205ccc67017101de08d8077021e14f401284450f2a001434182c7208a100409a410f80ee00940028445021e046c34187951ad6)))) (q (q (ReplayFast.packedGroup 6 0x114c76941458d4606740e08145024e487a115d0d30c3e096418b41e5a3f61a8c00381c12d19032602196c70191019603284ce81df487c0e080ee83a30cb48f041cd87d63d62052c97901ae029443e93e4838b05c406b82ab056e040c0f280d6833f067c183819f038a0b7a0cfc427033e0284164419f86ca051c05082ed033e06ea0a3c673028e1f242104147814206ec02686730cda15cc0a4814712fe0d94622414781420482071c0e306a21bfa071c1471756038c3828d82828f111c05340ed966e2abc1a88446816b0a4c65240a1837601340a48089010603b428385130a2a0bc40e686730cda35ec11282230ae6588c0de82fd03aa02840e2814704560a9c0e889bf0fe605ac05a422bac6a2cda0e8c2fd054e0b341678d7511d5051e0de8bab16420d4415340c38186051a0e6c35303a206ec026808301da0bc428a85130a0e02240b88149022e02d413e8003039a05ac2df81c50186091c39f908320763c34000825707ca143418789bf209907461a981bb009a020c07682f10a0e05c40a484bd097e334c7c185bf028f489408e40ed884e02140b18147022e03b20a3c085024b109c22586d106560c7205ac1bb084e045c13e8163016a03b622586d3044608ba05ac1bb009a05c40a487b70006141c2df827d018607141a980b4818709b46bd86810db102d60dd804d02e205243db80030a0e16fc05182770a2a144c13e8117010603fc2138419048e123c07e80b7097a02d205bc73f058a03b40e840b5816a09e41818201016e1b4422782231f3e58646408b21044a0b4482840b7884e0bdc81d8f0d2052095c92d92f2816b424c3689084814f0e3c1d980b5014e0d4406187bb161220ccae586090f5a1f4c19f8689015254bc0908aaf1c1610f468e40a7989a029a05ac16d046e09f4095408584fa06ea024c2cb06960214071804906ba02d45728125154e48ac05b8147119e029c1ed813d13710496042834b04562ba4092804d00920ee456a83bd15720d840718239116a17b40dc80a7281a2b1c09b85a926b108ae1a5808501c6013402483b915aa0ef455c82f3068a2b1a0a3c17104f61282092c34b010a013402483b915aa0ef455c833d063502d61a58085009a01241ae80e3016a2ba4092870915cd02d615a804c80930d2c04280e300922ba405a8f27014d02d60ce81f4809301341a5808528fa235c8b0886b0fa6038c13d94bb016a0e749b39465158e2b9c37b868902e2148c4178131028e2b944dc859f01522a9c09083a50091021604283b3071e030c6268b09037204aa042c0850456029a042c391076601340b8835101860f5441987091fee182411f8afb092e10ca024c08500910cfe3dd8c8d106608fc567432f9c420ec49a242ffad4209020b5c16902d5036693280d907f10bb625e832b1d7d0b7e08196d501ad075e21684bf0e5a15ec88a41a183ae19ac9274167873a0e3c071404f8342013c2b28166857f134405942bd82c6053c4668fa4802f060c00b42a39fba062c81c40f381e6445a140d36b04e509963e4869a845b049c151422b87661fe2104cc2518ea30ca0fdc3bf131107e60bc82ec83d713b414041bb8b3201320cfc6d104f9011e023817502f25a840dd40478392011c0cf817d25de11dc2cc851312b1072672d8177260906ee0ba817903f1067e023966d02f901ce06896bd2421011e023819f02d2047c04d806d0bd61a6c4ed8073025a1554068883d288d01ce1b881c880c305f403081bb02ee05241aa822d118201cc104832f009605ec15f8265066a0b5a0ddc12103d606ec02541eb82fa4a8c1aa822c837707e40ba81e703d6011c21281b7094a034c0dd817d06aa08b410081fa837705a416e82bd023e06ec1be837100c207260e482fe83d717cc0f58dff04560d54039817d012647aa0fcc5990aa2012c19f93f083ef396c025411182c60a2c36f84cb0241042e16f814e820b599c082846f0222042c0fc4105acce11bc205810503ed0d3e1a7865283330efc93289f715320664533436780e203ea1b1c73f0cb21cec1e3854c840b067c102434f89ce1ba41574347a2360e2c88042c985920d94190906a86870d0c241884b13122774619434390c605841d9898902550d061ce8dee84873b04190910e800b090c124800482d70f240b581c2867f12940ce811f000601b40a042c99d320d4c74a411b82360b241b28ed685930d4c08d42ad82d20562137c06d06dd09560bc834c848b058c13e4207890e0cac103422f896609ba10dc7c90845081e1c68e9483cf023c0a9c121023e026c0f0846b08ee1b7c36c816302a6115400a96fd06b6081c149822f01f900ae0158c710fd212da0f0c1750cee1b64086804a83b71264138415383ce522c6bb403181fe11c4018410189aa08b2018d06d020204c401882210f6100c60a984950f6a4724004803108ee417cad8901882a701640148081001104068368059005200240408009006211dc0ba81310f6a1ecc900883b0242047c82f88370f62357c10d84bd2056422c6d4868125e609e418181db02d206ec1be813908b20914af98c3906b6078c80c4031826208f2004c00906ca3a6a004c00920d9009e0bf807b02421f24283855526fd004600480111d8e0d4c76a401186420d9488c4009890a0024018833f04aa004408091ed21a23574156889b11064014847805f0fea) (q (ReplayFast.packedGroup 6 0x1f3200ac169001616940498003002a08ec00c82888043047c14e81208033000c1ad808f0cee2a8c8f8811f195e500a00ac00304be25d40698015011e060200ace5712ea000c1ad801d011e19dc55191f101a1002e0da8003002a079c01081b5000600540f3825f029e0ab409b8019001605ac0b1816d06b626fc01c86ab084a1cfc00090471f261cb409e82088073000c0688aa2802b019c01c800b0032013c09080d1055a000c09b825f00f6396c13f86d300964a8c00a407b82d237f48c2837512d1019e01c800b0032013c09080d102321b5c4b44039800600840da8039037e0a84132808b03c100e60018137007225d4ab6869b023d00e60018021036a05ac04587c903c1008603380030042039407480390175019e1568003026e05b4369954d0042039499c869b0072019a035c2530006097c12e87c913a50186476817b036e07b2027c08f000501360b18034808f19dc001403b800605dc72d815302ea01840234011909220ec3278010804f07240594021acea000e03580350006013409c80830112009c01d834d132a151498485bf004209dc051804e804301340358035004e26542fe834d02f2000c09c803b0b421604026806b004e0d344ca80190be6151404191ed113647ec044802100f608a40f989db025e0bd4193806b0106009c02691fb06720084000874b062101ee026806b004e0d3401d8019010602242a2889b067a01ec1ac89db025e04c4042868905aa059c29a806b00f201342b680ff058e0ecc41c408580d6020c0a1802680f701340358035004e0d340bc81dd02c60d6a035c02108ca009c9e6811e809f027c08e40278042112c03581630da600840138223045e009c03586d10042013a035c0210899013e08b81cd024a240a013c2070043009c0268021007601ec01a8443136204e428386d90006020c17880c30b7d009e01387c9009a000c01d85b9018e09040f5807b017a09da013c04d000601ec03c803b041a1f240138127004215b40d18247009e16649ed821b0afa17dc03582d502c61b640d08167010a12d408e85bd051e02d454a82950452042c19e8107235a15ac0ab819b0f8e37bc8ac942902550216252855502820ddc1c0958a80d700eca8b82e91415013e01d8003048e008436c803b0006068c03d804d04ee0cd408e80d5024e020c02785bf091e122428a841902f2091c9678027004215b435d80850126099c16a80a10f7e02dc27793770e4e4bc40ab806b206e41b478480e304ae117c0764085823a093416e873f01420004838874720d501ee0138021059100ee026819d029206ea013c04d04aa124410d402180f60084369827c804318ac010802702420314ae040279af6088c0ea40218c56013403d866d0ae6141c0a487c926fe068c048804d010a01ec0bc8305048a00840a38027044600ec07040218c56013403d866d0ae6141c0a487c926fe068c0108091823e047419a82768043021402687c926fe01ec0bc92ef0c5619b42b985070292068c0a385130cce0ffc2b680d5004e01e413b803b0042214443882d70ada13bc393873f266a05ac0ab854101d9009e02687c926fe18ac03d866d0ae605249778121004e0cd41378564810b09f403d406b90ee1502034c55f261d00d60ae803508f211f4034811700d63c52008c01103fd01ae844906701fe0c2a034c069097e3d92034c03508e641d201ac009010a00d41ff832b00d20d1a01ac035001202140359101097e3dca042c551010901ae13e84390b320a1c05c845080d30ffc0ae847d0899010611080b2802305941e6400980120044035935b27361b72008c44d0012004401ac085033a07041068442802300d400480410c4a0244b7880690022089406f80a501e603bc06040f3a7ae08b499e40ef80121894109819e81bf002400882250082024431292e30426067c060d11b063e445a052c0a521723f148658f79223e446c06090e0814b0d4c05240c1866e4b42052d1311f0a434c8608fd121d6313c32793c080230024020809100d200d400881c1058208a2008c01100120104b788625006a029497782c10cda084c217836d03890296004809100d208a201ac00900824f6c0e0821f006a189404896f10a2a0294111819f0dba054410e873f01e500d69ed81c1002300247f88625033e3f140c290f480130514004801106420e2c7608667023603042cc854f1dc647d497180348183070421a40118012051419086670236197c0018c771dc60e2c7608011006b1d1c77040118be617fc28995150e3a166420e813505b6128c9ec400980223b5c0f280111dae00d40608ec9257a004476b80090d9a3b7c2608e728013004476b803501823b240778ec10012126436d93f72c2e047c05840c1884e067c23081c1243d00d60088ed7028a31dc0018127044e118476492ef0306067c0b98e7d0442151c0ce80df1d5216fc2aa80c11d5e1b6c7358035091e227444a4227828a049c11541e58ca2195476f84bd1d91060e0f2819f033a070406f82ff0ad500467f88011044e11841c691fb0d4607040c193e51f8508ae2498158844f3fc40a292ef044d00461c68145048600449eb830080230e3412181451fe2004499e83008023394408d8003033a07042a785450aaa4f6c89984a91e7643048f6822b0021051618683b7028a08e418f83871dad08e618683b7028a) (ReplayFast.packedGroup 6 0x45444f84951076005402f8e7e8017000c047800a80431b3c01a400b8032003c08f8121001601c474a84bd1d3a1b3401380648017002c08f89a502410076007800302ea0a2c0dc86d3011e132200cc047003a006403c8121023e026c0078003004202cc10a80711cb6008e20a80248043007400c80790242047c04d800f0016000c0ba81c900ca012c07e91e100420f1c19d837b095d008603c811f0016048404d800f0392019407e800302ea012c8f08001267217f42ff8177003a035434481010902099c19e816d0d1e0d0c0b3832f014d007603c8121001e000c00e802102ea072401e40218242000c0598215195e4a8c318829e803b195c00786270ae601e40908217023e026c0058ca505220a3405a806f00321a24028800301fe1b4c0ae827d039211c44b2801d0086008c094826b01a2042c24a828304e212f4809401d80f209d425e88fe803301e4090811f001e002c00185eb002205d40e4817d00320c94951804b0da606aa00cc079023e01b40058003001e00440ba817b025a048404d856902fa0f1c497868900a20054093801905320e0c2df817f008e1b7200cc1210392000c0ba8018802b048400881c9000605d408f809b001615a400a8019821a1b340254015801605f41e388ed237201ca008c12102ba00440dc8e5b0855004613d815d023e048404d800b0ad201b42f580032a2605f42568e5b078e0604157801d0ee204248dc86d3057d003e008804f023e048400a8e97001e015402b8fe5204e17ac00e8180801f0054008800f009e3a5c83c811320b61f24090811f0136002c00180ff0056405431c829f003217ac2b4817d1f3209e41818029040202046df902680330054008800f009e3a5c83c811320b61f2431c829f023e02fc1b38040802b013c0078011000603fc00a8019031602fc7f4802101663f8c110805900563f62010c015009e00640c5800f1fd2044c7f0801103a6048408f809b0016000c038846d01fa3f9c13c861300424a8c99c8fdb0c7a0f5c64540218086000c15a81b901a2053c9f58dfa8033013c0908011002a074c021811f0136002c0018e7f03de3a4400c807101fa0d9c15a81b901a2053c1758dfa8033013c008801502ba02cc74a84bd0da2216200ac04f0242047c008815d0bd60084036823d0032064400a87c9005a02cc74a84bd05f2042474e4015809e00440108121023e17ac11e8019032201b40ae826104f6002c0019513002a0acc74982c3026e13e409a8163012e0122016c04f00220084090811f0bd608f400c8191001601a4000800308da1d3474c4019809e047c090809b001615a4008801d00da17ac0078261000603fc6758e751f1e044c02b8f9500561f247c68639053e05f403080411b3646741aa81f2801f000c07f903d001e40ec00c847b08ea40d424c861d005a3d4c08b8f030066130a016c4bf206d00660089039023e048474782a3032217ac7c8400f802240e40018667009e047c0908e8f013632bc1518191001e3e42008c0450032000c07f804d00223a6423c847320ba41ac24c861d07c621748e483d300663c3408b84bf1eb90046026861300320114001800b00c6047c090802d006200e4235803b28023a5473f8e811d1a3764008889e80c70134309800303ce03fc23c847300c641640ed830b0932404c78483e3022e21748e483d307be04fc7cb82f505d641c43aa820e80c7000c01a8479009a05dc07f8063022e12cc202816d02c612f42348351021d018e32184bf0c26000c07f8f57093203da026c019008a000c07f8e9b210611e4239905f20da0c2c25f8f0f022e3d7a022c0790072006403c811f0242026c0058031016a1aec001817702ea1b7c088873f02da000434780ab07220a2419e8f288073006408f81210136002c01880b5005a4894001803b03ce05dc0ba86df02fe04e401c801301d615349a784f113520ddcb6540398006002c1a280fc8063006436c402d823e006400181750096019407d4019800611f42388477003200b44b28031211612f4836402d9d2a12f474e4019800611f408f8121013611c423b800b01fe02d400c802d1d363a547498e8d0c3a0f8c138885d10b63a2c8e4883b07a60f7c09f8e750bd6088473f88811d2100b6001847d023e048404d800b016a0064238847702ea03fc016803120b2409402c83e310b620ec00892f311863f82018c0ff061100b6001847d0242047c23b847101fe00b200cc00308e211f4090811f08ee05d407f8015003200b682f902b20da00c401680631f3a02042f587b300223fa200cc00301fe126482c903500b200ac80880450442411c0c4818f1fc2093c7ca40159d361264749400b8016000c15a801902d61cfc000872d0016005400182b5003205ac39f80930072000402680c500ee4e5a026c2d307e60f9201cc00b0462005412e8003056a00640b5873f01261b4436781e7011e14345519675000202a407482d307ca27d40ec809c802b002c00182b5003205ac39f801507dd0066001808b04c50056001825f009a19dc088400b802a013400a8121069600540f8800b000605d409c83e92be60d5c22c40158016005409c80350242047c001825f2bce006433b81f6803300d4001817508d611c424040158006097c01c8015009e01ac09081d3193a053c4798019293d005600a8039800614740b595170116))) (q (ReplayFast.packedGroup 6 0x6c1428355019e00247828f0b031a064c01f81951df60074733808d01a5007e0078001002600440068019002e006c1aa82bb003e04c409e8533166a4a5ca8284fd24ba1bdc3e88bff0d1252744ac836903d24504002812a803f003c00080130022006400b801d000634b43ed88d1001e004c008801b06aa00349cf8535050a1a240649441166a02bc27e8f0517fe1d5425992ef1e19007669687db11a2003c00080130022003400c801b06aa0e742998f93273e1bdc4ac81e928821d2c59a88e3015e04ac1248ef08037053c158872113763e8200cc00717b23c9c5e981f502f21a52008c007001a000400781bd02c6094419e835902b207f40ae82870b5615b4154801900222e8a00cc007000600340b18159001e006406b828b00fe06f40b8815d0ada0d6419e82510002032c1a08b9c803309441344017800e00560d280148027000c007838f002a005c0ba8012802f000c1c7800f0026001c11a8017002a0d440d2800d079e003ca8b80190b0a006c1d88cb7012d00660038235034a00348258355029e3e642668670802f001c00b800d002a06940008237127a2f9200bc003002a003c15a8542802b06bc006c0070006003400080151e4e29bc0fc81f4802b000c0068251002e1a5c007800d002a0ecc00b801906a2000c1c88e21102200bc0cc88330e4e055c1aa82bb05ce350200cc7f90035005e0038003002a0944006800f03ea05e406b887f000615fa00ac0070006003c12895170792070c0ab80d70396003400a83130af60d545528a7b034a067cb688873238a458446c84172ae21bdc0ef8a4a802b001c001800f04a2545c1e481c302ae035c00a82fb003100560038003001e545c06b83c90386055c0fa81a50ada067c40994b4801b000c007800114ea09441638351001a06e4a8b8a9903f628c2006c003001e000453a8251001a0b1a009c3510265000600380030002058c0de800f02b205c451e81fd0b560d6414382a901ea001c000816302b2049c0078171037a0d6419e815d0ada07f42d5828705520af451e80130ce256dc6e14013999a3e840ab815f03e20fe2008c13b114e032a000c24b0001003664680d68003000c181800f00022724163800d0372084453d87030e5e22ea006c003001e035c2bd81650e6600340038001001e069400840018e5e0002006c19f001a1502000c0070606003c00980010e7e283c0dc91d31816319c09581af02ea19dc11a889917fe0d6c27e85f9166a1a240f180152a5e381410286d900b6071a009c0030b0a13cc1a48303001e452c08180012772004c381905320fa05d462b807f20e23a7c1a982252109004e00384f3001e0c0c00093b90b0a0d241dc813d11f62ebc3e28aed0026055c0d981bf16fa035400a8b3b054a02b200ac003000e070c1ba836906e606fc0f185051b8a281c8bc80430631004e09e964c8023000c53d835f058d003e00381ac8013000c1ec864d0161001e001819d0012001c06b83a3003e25e416f95df118e133400a4009833a0b8c12880078006003c0018007033a040c39680010022004c64680088027000c0ce873f02d24d3c1b1854d0de20804198856713da082c8ea4009800600440ce81030e5a05a4000873f000e002407c89d905c23d82008c003033a040c646841a8013000c0ce81692a0624cc2b38314800f001c004817f002205a40958003033a040c396800102d2168c6468f27027a073c5768ac7074e0ae40aa86f705de3e7c25d86fa8023000c007c19d0ffe040a004c00f000e0574008816d0cee002432f82968013003c33b815d02da0044003819d1c92477c4d5807500110046001816902ba003c003833d033a040c0b68011032e1cfc47291d306aa03c41fc80d9088e26ea008c15d02da19dc0ce816902fa0ca41aa83e6801f0674003859902ba003c09182732d4208cc90f400f833a0ccc0c3400980060674081800902c20332004c1d328ae05a409585711d2e3f9483e801706aa0fe2003c003000e004433b800f0dbe05b4004819d010e03ec23f86d90b5e4cc410f85a30b5a280408181690026065c39f938d269e0d54157854d0296096c01b9259020a0172009c003033a05a42b384b923aa0b92007c0030022001c004819d02d216b400985671b2a0b0c237815d0d9e003a009c003000e0044043800904320674081816902ba05b43678013032e003c39f832322be03e2009c19d0b4616b44d582d923be147c2ff82ef0b0500460038009033a089414040098006001c0ce816902fe05dc24d8008800f0044003817f02ee0022003c0070006067404c4007803a06742d985b10b5e168c2d6873f0166074432f8013000e4bd401082ae803b000c008819d0206007468381970006067400e81692c8a496439f834f00430d540a5401d833a007433b945102ba1b44007401d800600440ce8103033a19b433b843503ad00460018169033a00440be40198006323453d40158e5a06c2008c3290131003e0b7815b1ec1002e95191e1214218da001c04f0016000c00e8019023e3a7474c8d07097a3a52005c0030032003c36680211d31000e00786670006013c09080270095000e00e800300a60372001c01d2546199c005800f00060a6c03880e7002a11ac23784c90022008a00ac01d2546002c14d83f50002036c31e8019001e000c07f804f1d1a3a74749861707da) (q (ReplayFast.packedGroup 3 0x1d5428140058022003c006801300fa45a40d78aed16fa19dc0ba800500161dea00bc00f0002004c0088019002e006c1aa80030022003c00980090002006400d8021003a02a40648043034e1ac44b480050fa21d14576401d8042003c009801100360024006801d015e54a459d401d800600240088013001e302c2c2801d001a069c78287d510da007c03f80951ccd007e001800f0cee05d400f4021800600240088013001e302c2c2801d001a3014101814d1c260ed478287d50cee05d4436801f9e1a035c3aa917c803b001c00180110026003c11a8203029a3c2a004c0070006003c00080130022006400f81f5046a) (ReplayFast.packedGroup 2 0xe003c00980110012000409e801518150006003800d002e00040fa81a502f201fc0cf8e7510de3e5a000c003000e005c6758ce90022004c00780090002003400c801b18160d5429985851f265a9c59d8f99035202bc7d287d10faa3bc409c915910da033cb588005094e1b4c2df8f9b09ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37549 : (runProg 6 (evenMask 217) (s37549,get4 s37549 0) p37549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h39 h40 h46 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,Z7363,(R u1 Z3 1)⟩,⟨(R u84 Z967 84),Z4615,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1723,Z5719,Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z6544,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3739,(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z164 u20 20)⟩,⟨Z1158,Z4857,Z1158,Z1158⟩,⟨(R Z1866 u104 104),(R (R Z6042 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2719 113),Z6766,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z4043,(R Z7740 u64 64),Z354⟩,⟨Z1359,Z5292,Z1359,Z1359⟩,⟨(R Z2158 u46 46),Z6200,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u60 Z2957 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4432,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z5544,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2256 60),Z6374,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3209,(R Z7157 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨(R u84 Z1030 84),Z4771,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1761,Z5777,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6582,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z7502 u88 88),(R u65 Z232 65)⟩,⟨Z1200,Z5208,Z1200,Z1200⟩,⟨(R Z1949 u46 46),Z6082,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2764 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4231,(R Z7796 u64 64),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1391,Z5437,Z1391,Z1391⟩,⟨Z2184,Z6254,Z2184,Z2184⟩,⟨(R Z2995 u124 124),(R Z6973 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4476,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5593,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z6410,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3325,(R (R Z7199 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z4807,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1819 40),Z5964,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2577 49),Z6654,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z285,Z3866,(R Z7556 u64 64),Z285⟩,⟨(R u93 Z1292 93),Z5230,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6118,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨(R u63 (R u39 Z2804 39) 63),(R Z6847 u64 64),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u12 Z475 12),Z4343,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1416 12),Z5467,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2214 u47 47),(R (R Z6298 u16 16) u80 80),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3049 u124 124),(R Z7052 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4519,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z5623,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),(R Z6452 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3375,Z7252,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3694,(R (R Z7449 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1120,Z4831,Z1120,Z1120⟩,⟨(R u40 Z1835 40),Z6004,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2616 113),Z6704,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3938,(R (R Z7659 u64 64) u88 88),(R u39 Z320 39)⟩,⟨Z1337,Z5256,Z1337,Z1337⟩,⟨(R u45 Z2096 45),Z6164,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2895 49),(R Z6882 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z519 12),Z4384,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1473 29),Z5515,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,(R (R Z6334 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7078 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4556,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5667,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6494,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3463,(R (R Z7297 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7397 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),Z4666,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1736,Z5733,Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6554,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3759,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u84 Z179 84)⟩,⟨Z1172,Z4863,Z1172,Z1172⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨Z2734,(R Z6778 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u40 Z360 40),Z4202,Z7752,(R u40 Z360 40)⟩,⟨Z1368,Z5301,Z1368,Z1368⟩,⟨Z2166,Z6212,Z2166,Z2166⟩,⟨Z2964,(R (R Z6937 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨(R u12 Z573 12),Z4442,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1500,Z5553,Z1500,Z1500⟩,⟨(R u12 Z2260 12),Z6382,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7173 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R (R Z7417 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4775,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u39 Z1770 39),Z5800,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2550 113),Z6590,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3810,Z7517,Z247⟩,⟨Z1215,Z5212,Z1215,Z1215⟩,⟨Z1967,Z6090,Z1967,Z1967⟩,⟨(R u120 Z2772 120),(R Z6805 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4247,(R Z7829 u64 64),(R u65 Z440 65)⟩,⟨Z1396,Z5444,Z1396,Z1396⟩,⟨Z2188,Z6266,Z2188,Z2188⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6981 u64 64) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4491,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1535 93),Z5601,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),Z6422,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,Z7208,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R (R Z7435 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1098,Z4814,Z1098,Z1098⟩,⟨(R u40 Z1823 40),Z5976,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2588 49),Z6662,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3875,Z7590,(R Z294 u78 78)⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6130,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨(R u120 Z2820 120),(R Z6855 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z505,Z4350,Z505,Z505⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5475,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2219,(R (R Z6306 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u60 Z3055 60),Z7061,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4528,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5638,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),(R Z6466 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3433,Z7274,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R (R Z7454 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1140,Z4838,Z1140,Z1140⟩,⟨Z1842,Z6012,Z1842,Z1842⟩,⟨(R (R Z2651 u20 20) u56 56),Z6726,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z331,Z3994,(R Z7675 u88 88),Z331⟩,⟨Z1346,Z5262,Z1346,Z1346⟩,⟨(R u109 Z2116 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z6890,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4395,Z531,Z531⟩,⟨(R u93 Z1484 93),Z5522,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2240,(R (R Z6344 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3158,Z7091,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z923 84),Z4569,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5675,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),Z6508,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R (R Z7302 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,(R (R Z7401 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z988,Z4676,Z988,Z988⟩,⟨Z1751,Z5745,Z1751,Z1751⟩,⟨Z2522,Z6562,Z2522,Z2522⟩⟩,⟨⟨(R Z189 u76 76),Z3764,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z189 u76 76)⟩,⟨Z1191,Z4871,Z1191,Z1191⟩,⟨(R u109 Z1906 109),Z6060,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2752,(R (R Z6782 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R u40 Z369 40),Z4212,Z7776,(R u40 Z369 40)⟩,⟨Z1375,Z5421,Z1375,Z1375⟩,⟨Z2175,Z6228,Z2175,Z2175⟩,⟨Z2979,(R (R Z6943 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z580 12),Z4447,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1504 29),Z5572,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2270,Z6390,Z2270,Z2270⟩,⟨Z3306,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z1042,Z4782,Z1042,Z1042⟩,⟨Z1800,Z5838,Z1800,Z1800⟩,⟨(R u113 Z2554 113),(R Z6598 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3842,Z7529,(R u14 Z262 14)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5217,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R Z1972 u104 104),(R Z6098 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2776 120),Z6830,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z459,Z4322,(R Z7841 u64 64),Z459⟩,⟨Z1407,Z5454,Z1407,Z1407⟩,⟨Z2199,Z6276,Z2199,Z2199⟩,⟨(R u60 Z3007 60),Z7004,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4495,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5608,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2320 109),Z6430,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3341,(R Z7229 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R (R Z7440 u16 16) u80 80),Z88⟩,⟨Z1105,Z4819,Z1105,Z1105⟩,⟨Z1827,(R Z5984 u88 88),Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R Z6670 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3879,Z7618,(R Z298 u78 78)⟩,⟨Z1323,Z5242,Z1323,Z1323⟩,⟨(R u40 (R u39 Z2037 39) 40),Z6146,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨(R u120 Z2871 120),Z6867,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z509 u76 76),Z4364,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5494,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2224,(R (R Z6314 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u60 Z3062 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4534,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1627 u16 16),Z5654,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),(R Z6474 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,(R Z7282 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R (R Z7458 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z4843,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1852,Z6020,Z1852,Z1852⟩,⟨(R u120 Z2666 120),Z6743,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z343,Z4008,(R (R Z7687 u64 64) u88 88),Z343⟩,⟨Z1350,Z5270,Z1350,Z1350⟩,⟨Z2133,Z6182,Z2133,Z2133⟩,⟨(R u113 Z2934 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z555,Z4403,Z555,Z555⟩,⟨(R u93 Z1488 93),Z5530,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2246 12),Z6352,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3195,(R (R Z7117 u64 64) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z927,Z4594,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5696,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6522,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R (R Z7406 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z1023 84),Z4702,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6574,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3771,(R (R Z7486 u16 16) u80 80),(R Z218 u13 13)⟩,⟨(R Z1196 u88 88),Z4887,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z1936 40),Z6074,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2758 u56 56),(R (R Z6787 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4220,Z7782,(R (R Z400 u80 80) u88 88)⟩,⟨Z1382,Z5432,Z1382,Z1382⟩,⟨Z2179,Z6242,Z2179,Z2179⟩,⟨Z2991,Z6950,Z2991,Z2991⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4462,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5588,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6398 u64 64),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3318,(R (R Z7195 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z4802,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),Z5954,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z6640,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3859,(R Z7538 u64 64),Z270⟩,⟨Z1278,Z5224,Z1278,Z1278⟩,⟨(R Z1976 u104 104),(R (R Z6110 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2785,Z6841,Z2785,Z2785⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4332,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1411,Z5459,Z1411,Z1411⟩,⟨Z2209,Z6288,Z2209,Z2209⟩,⟨Z3045,Z7022,Z3045,Z3045⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4508,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5615,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2324 109),Z6440,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,Z7245,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R (R Z7444 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1114,Z4826,Z1114,Z1114⟩,⟨(R u40 Z1831 40),Z5992,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2612 113),Z6692,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3883,(R Z7638 u88 88),(R u39 Z309 39)⟩,⟨Z1330,Z5249,Z1330,Z1330⟩,⟨(R u40 Z2045 40),Z6154,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6874,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u12 Z513 12),Z4374,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u84 Z1450 84),Z5510,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2232,(R (R Z6326 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u60 Z3072 60),(R (R Z7073 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z883,Z4547,Z883,Z883⟩,⟨(R (R Z1631 u16 16) u64 64),Z5661,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2473,(R Z6482 u88 88),Z2473,Z2473⟩,⟨Z3456,(R (R Z7293 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R (R Z7469 u16 16) u80 80),Z141⟩,⟨Z1148,Z4850,Z1148,Z1148⟩,⟨Z1859,Z6030,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z6755,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4024,(R Z7732 u64 64),(R Z350 u103 103)⟩,⟨Z1355,Z5278,Z1355,Z1355⟩,⟨Z2151,Z6192,Z2151,Z2151⟩,⟨(R u60 Z2947 60),Z6915,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4422,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),Z5536,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2251 12),Z6360,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3205,(R Z7144 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z957 u20 20),Z4602,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5711,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6532 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z7344,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R Z7369 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z968 84),Z4616,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1733,Z5720,Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z6546,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3741,(R (R Z7474 u16 16) u80 80),(R u84 Z173 84)⟩,⟨Z1161,Z4859,Z1161,Z1161⟩,⟨(R Z1867 u104 104),(R (R Z6044 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2720 113),Z6770,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z356,Z4044,Z7748,Z356⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨(R Z2159 u46 46),Z6206,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 Z2958 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4434,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),Z5545,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2257 12),Z6376,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7159,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R (R Z7412 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z1031 84),Z4772,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1762,Z5781,Z1762,Z1762⟩,⟨(R u49 Z2531 49),Z6584,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R Z7503 u88 88),(R u65 Z233 65)⟩,⟨Z1203,Z5209,Z1203,Z1203⟩,⟨Z1956,Z6084,Z1956,Z1956⟩,⟨Z2768,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),Z4235,Z7818,(R u1 Z408 1)⟩,⟨Z1393,Z5438,Z1393,Z1393⟩,⟨Z2185,Z6256,Z2185,Z2185⟩,⟨(R Z2996 u124 124),(R Z6975 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4486,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),Z5596,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2313 109),Z6412,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,(R (R Z7200 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z1091,Z4808,Z1091,Z1091⟩,⟨Z1820,Z5968,Z1820,Z1820⟩,⟨(R u49 Z2578 49),Z6656,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z286,Z3868,(R Z7565 u64 64),Z286⟩,⟨(R u93 Z1293 93),Z5233,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1993 39),Z6120,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u63 Z2805 63),Z6849,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u14 Z476 14),Z4345,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u60 Z1417 60),Z5468,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2215 u47 47),(R (R Z6300 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7053 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),Z4520,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5632,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),(R Z6454 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,(R Z7256 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R (R Z7450 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1131,Z4832,Z1131,Z1131⟩,⟨(R u40 Z1836 40),Z6006,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2617 113),(R Z6706 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z321,Z3984,(R Z7667 u88 88),Z321⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨Z2107,(R Z6166 u64 64),Z2107,Z2107⟩,⟨(R u49 Z2902 49),(R Z6883 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z521 12),Z4386,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1474 29),Z5516,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2237,(R (R Z6336 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z920 84),Z4561,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1654 u88 88),Z5670,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6496,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3465,(R (R Z7298 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R (R Z7398 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z972 84),Z4667,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1737,Z5736,Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z6556,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z180,Z3760,(R (R Z7479 u16 16) u80 80),Z180⟩,⟨Z1174,Z4866,Z1174,Z1174⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6054 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2742,(R (R Z6779 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u40 Z363 40),Z4206,(R Z7753 u64 64),(R u40 Z363 40)⟩,⟨Z1369,Z5305,Z1369,Z1369⟩,⟨Z2170,Z6218,Z2170,Z2170⟩,⟨Z2965,(R (R Z6939 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z574 12),Z4443,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1501 29),Z5554,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6384,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7187 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R (R Z7418 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4777,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u39 Z1783 39),Z5802,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3813,Z7522,(R u14 Z255 14)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5213,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1968,Z6092,Z1968,Z1968⟩,⟨(R u120 Z2773 120),Z6809,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4248,Z7830,(R u65 Z446 65)⟩,⟨Z1401,Z5448,Z1401,Z1401⟩,⟨Z2189,Z6268,Z2189,Z2189⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6987,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4492,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,⟨(R u109 Z2317 109),Z6424,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3335,Z7210,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R (R Z7437 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1099,Z4815,Z1099,Z1099⟩,⟨(R u40 Z1824 40),Z5978,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2589 49),Z6664,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3876,(R Z7604 u64 64),(R Z295 u78 78)⟩,⟨Z1316,Z5238,Z1316,Z1316⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6134,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6863,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4351,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1425 12),Z5476,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2220,(R (R Z6308 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u60 Z3056 60),Z7066,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4530,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z5641,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2363 109),(R Z6468 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3434,Z7276,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R (R Z7455 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1141,Z4839,Z1141,Z1141⟩,⟨Z1846,Z6014,Z1846,Z1846⟩,⟨(R u120 Z2660 120),(R Z6730 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z332,Z3998,(R (R Z7677 u64 64) u88 88),Z332⟩,⟨Z1347,Z5263,Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z6892,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z550,Z4397,Z550,Z550⟩,⟨(R u93 Z1485 93),Z5523,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2241,Z2241⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z7108 u88 88),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4572,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5678,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2494 49),Z6512,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3491,(R (R Z7303 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R (R Z7402 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),Z4686,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1752,Z5754,Z1752,Z1752⟩,⟨(R u49 Z2523 49),Z6564,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3765,(R (R Z7483 u16 16) u80 80),Z194⟩,⟨Z1193,Z4874,Z1193,Z1193⟩,⟨(R Z1920 u103 103),Z6062,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,(R (R Z6783 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u40 Z372 40),Z4215,Z7778,(R u40 Z372 40)⟩,⟨Z1376,Z5425,Z1376,Z1376⟩,⟨Z2176,(R (R Z6234 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2982,(R (R Z6944 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z581 12),Z4450,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1505 29),Z5575,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,Z6392,Z2273,Z2273⟩,⟨(R u120 Z3310 120),(R (R Z7191 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4799,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,Z5841,Z1811,Z1811⟩,⟨(R u113 Z2555 113),Z6630,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3847,Z7532,Z263⟩,⟨Z1254,Z5220,Z1254,Z1254⟩,⟨(R Z1973 u104 104),Z6102,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2778,Z6832,Z2778,Z2778⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4326,(R Z7842 u64 64),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1408,Z5455,Z1408,Z1408⟩,⟨Z2203,Z6280,Z2203,Z2203⟩,⟨(R u60 Z3009 60),Z7007,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4496,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5610,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2321 109),Z6432,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,(R Z7232 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R (R Z7441 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1107,Z4820,Z1107,Z1107⟩,⟨Z1828,Z5986,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6676,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3880,(R Z7622 u64 64),(R Z299 u78 78)⟩,⟨Z1327,Z5245,Z1327,Z1327⟩,⟨(R u40 (R u39 Z2039 39) 40),Z6148,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨(R u120 Z2877 120),(R Z6868 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4369,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1440,Z5497,Z1440,Z1440⟩,⟨Z2225,(R (R Z6316 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u60 Z3066 60),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4535,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u64 64),Z5656,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2435,(R Z6476 u88 88),Z2435,Z2435⟩,⟨Z3452,Z7284,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R (R Z7459 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),Z4844,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1853,Z6022,Z1853,Z1853⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z6747 u64 64),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z347,Z4012,Z7698,Z347⟩,⟨Z1352,Z5271,Z1352,Z1352⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨(R u113 Z2939 113),Z6904,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z556,Z4404,Z556,Z556⟩,⟨(R u93 Z1489 93),Z5532,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2248 60),(R Z6354 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3196,(R Z7136 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z934,Z4595,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5700,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6524,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,(R Z7308 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3569,(R (R Z7408 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),Z4704,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1756,Z5769,Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z6576,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z4889,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z1937 40),Z6076,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2760 u56 56),(R (R Z6788 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4225,(R Z7786 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨Z1383,Z5433,Z1383,Z1383⟩,⟨Z2180,(R Z6246 u88 88),Z2180,Z2180⟩,⟨Z2992,Z6956,Z2992,Z2992⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4470,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1509 29),Z5589,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6402 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3319,(R (R Z7196 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z4803,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z5956,Z1815,Z1815⟩,⟨Z2574,Z6644,Z2574,Z2574⟩⟩,⟨⟨Z276,Z3860,Z7546,Z276⟩,⟨(R u93 Z1281 93),Z5226,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R u39 Z1980 39) 40),(R (R Z6112 u16 16) u80 80),(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,⟨Z2787,Z6842,Z2787,Z2787⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4334,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1412,Z5462,Z1412,Z1412⟩,⟨(R Z2210 u47 47),(R Z6290 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7026 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z767,Z4515,Z767,Z767⟩,⟨(R u29 Z1567 29),Z5618,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2325 109),Z6442,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,Z7246,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3689,(R (R Z7446 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1116,Z4827,Z1116,Z1116⟩,⟨Z1832,Z5994,Z1832,Z1832⟩,⟨(R u113 Z2613 113),Z6694,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3884,(R Z7641 u88 88),(R u39 Z310 39)⟩,⟨Z1333,Z5251,Z1333,Z1333⟩,⟨(R (R u40 Z2056 40) u56 56),Z6156,(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6875,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u12 Z515 12),Z4378,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5511,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2233,(R (R Z6328 u16 16) u80 80),Z2233,Z2233⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7075 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4548,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5663,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2482 u104 104),(R Z6484 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3458,(R (R Z7294 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3733,(R (R Z7470 u16 16) u80 80),(R u12 Z146 12)⟩,⟨Z1149,Z4852,Z1149,Z1149⟩,⟨Z1860,Z6034,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6757,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4025,Z7735,(R Z351 u103 103)⟩,⟨Z1356,Z5279,Z1356,Z1356⟩,⟨Z2152,Z6194,Z2152,Z2152⟩,⟨(R u60 Z2949 60),(R (R Z6917 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z560 u76 76),Z4426,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),Z5537,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6362,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3206,Z7152,Z3206,Z3206⟩⟩,⟨⟨(R Z958 u20 20),Z4603,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6534,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3521,Z7351,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z7383,(R u1 Z18 1)⟩,⟨(R u84 Z969 84),Z4651,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1734,Z5723,Z1734,Z1734⟩,⟨(R u113 Z2515 113),Z6550,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z174,Z3756,(R (R Z7476 u16 16) u80 80),Z174⟩,⟨Z1167,Z4861,Z1167,Z1167⟩,⟨(R Z1869 u104 104),Z6046,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2726 113),Z6772,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4194,Z7749,(R u40 Z357 40)⟩,⟨Z1362,Z5296,Z1362,Z1362⟩,⟨(R Z2162 u46 46),Z6208,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u60 Z2959 60),(R (R Z6935 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u12 Z568 12),Z4436,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1498 93),Z5546,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6378,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7162 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z7413 u16 16) u80 80),Z35⟩,⟨(R u84 Z1035 84),Z4773,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1763,Z5796,Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z6586,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R Z7509 u88 88),(R u65 Z239 65)⟩,⟨Z1204,Z5210,Z1204,Z1204⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨Z2770,Z6799,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),Z4236,Z7821,(R u1 Z414 1)⟩,⟨Z1394,Z5441,Z1394,Z1394⟩,⟨Z2186,Z6258,Z2186,Z2186⟩,⟨(R Z2998 u124 124),(R Z6979 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4487,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5598,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z6414,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z67 65)⟩,⟨Z1095,Z4811,Z1095,Z1095⟩,⟨Z1821,(R (R Z5970 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6658,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z289,Z3873,Z7581,Z289⟩,⟨(R u93 Z1299 93),Z5235,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1996 39),(R Z6122 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6850,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u14 Z478 14),Z4346,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u12 Z1419 12),Z5471,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2217,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2217,Z2217⟩,⟨(R Z3051 u127 127),(R Z7056 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4526,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5633,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2358 109),(R Z6458 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3395,(R Z7264 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3704,(R (R Z7451 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1138,Z4833,Z1138,Z1138⟩,⟨(R u40 Z1837 40),Z6008,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2626,(R Z6710 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z328,Z3990,(R Z7670 u88 88),Z328⟩,⟨Z1344,Z5259,Z1344,Z1344⟩,⟨(R u109 Z2110 109),Z6170,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2907 49),Z6885,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z522 12),Z4388,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1477 29),Z5519,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2238,(R (R Z6340 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z921 84),Z4564,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1655 u80 80),Z5673,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6498,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3467,(R (R Z7300 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨Z979,Z4668,Z979,Z979⟩,⟨Z1749,Z5738,Z1749,Z1749⟩,⟨(R u113 Z2519 113),Z6558,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3762,(R (R Z7480 u16 16) u80 80),(R u84 Z183 84)⟩,⟨Z1186,Z4869,Z1186,Z1186⟩,⟨(R u45 Z1879 45),(R Z6056 u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2743,(R (R Z6780 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z365,Z4210,Z7754,Z365⟩,⟨Z1370,Z5418,Z1370,Z1370⟩,⟨Z2171,Z6220,Z2171,Z2171⟩,⟨Z2971,(R (R Z6940 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R u12 Z575 12),Z4445,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1502 29),Z5557,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6386,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u120 Z3304 120),(R (R Z7188 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R (R Z7419 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4778,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1789,Z5805,Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3823,Z7525,(R u14 Z256 14)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5215,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,⟨(R u120 Z2774 120),Z6813,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R Z7831 u64 64),(R u65 Z447 65)⟩,⟨Z1404,Z5449,Z1404,Z1404⟩,⟨Z2197,Z6270,Z2197,Z2197⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6994,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4493,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u29 Z1554 29),Z5603,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),Z6426,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,Z7220,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R (R Z7438 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1101,Z4816,Z1101,Z1101⟩,⟨(R u40 Z1825 40),Z5980,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2590 49),Z6666,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z296,Z3877,Z7615,Z296⟩,⟨Z1321,Z5240,Z1321,Z1321⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6136,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨(R u120 Z2867 120),Z6864,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4352,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u60 Z1426 60),Z5479,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2222,(R (R Z6310 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u60 Z3060 60),(R Z7067 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4531,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1604 u127 127),Z5645,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2409 109),(R Z6470 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3437,(R Z7277 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R (R Z7456 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z4840,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1847,Z6016,Z1847,Z1847⟩,⟨(R u120 (R u84 Z2661 84) 120),(R (R Z6733 u16 16) u80 80),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z334,Z4000,(R (R Z7684 u64 64) u88 88),Z334⟩,⟨Z1348,Z5266,Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6178,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z6894,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z551,Z4401,Z551,Z551⟩,⟨(R u93 Z1486 93),Z5526,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2242,Z2242⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7109 u88 88),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z925 84),Z4582,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1659,Z5688,Z1659,Z1659⟩,⟨(R u49 Z2495 49),Z6518,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3493,(R (R Z7304 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R (R Z7404 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u84 Z1018 84),Z4687,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1753,Z5755,Z1753,Z1753⟩,⟨(R u49 Z2524 49),(R Z6566 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R (R Z7484 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1194,Z4883,Z1194,Z1194⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨(R Z2756 u56 56),(R (R Z6784 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z374 u16 16),Z4216,Z7780,(R Z374 u16 16)⟩,⟨Z1378,Z5426,Z1378,Z1378⟩,⟨Z2177,(R (R Z6236 u16 16) u80 80),Z2177,Z2177⟩,⟨Z2989,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z585 12),Z4451,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5579,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2279,Z6394,Z2279,Z2279⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7192 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),Z4800,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1812 u103 103),Z5845,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z6636,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3854,Z7533,(R u14 Z265 14)⟩,⟨(R u29 Z1255 29),Z5222,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1974 u104 104),Z6106,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2779,(R Z6838 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z465 14),Z4328,(R Z7851 u64 64),(R u14 Z465 14)⟩,⟨Z1409,Z5457,Z1409,Z1409⟩,⟨Z2204,Z6282,Z2204,Z2204⟩,⟨(R u63 Z3018 63),Z7017,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4505,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1564 29),Z5611,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z6434,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,Z7241,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R (R Z7442 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1108,Z4821,Z1108,Z1108⟩,⟨(R u40 Z1829 40),Z5988,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2604 113),Z6680,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3881,(R Z7636 u88 88),Z300⟩,⟨Z1328,Z5247,Z1328,Z1328⟩,⟨(R u40 Z2041 40),Z6150,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6869,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4370,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u84 Z1441 84),Z5501,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2229,(R (R Z6322 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u60 Z3067 60),(R (R Z7071 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4536,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5657,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z6478 u88 88),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3454,(R Z7286 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z1146,Z4847,Z1146,Z1146⟩,⟨Z1854,Z6024,Z1854,Z1854⟩,⟨(R u84 Z2670 84),(R (R Z6749 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z348 u103 103),Z4016,(R Z7704 u64 64),(R Z348 u103 103)⟩,⟨Z1353,Z5272,Z1353,Z1353⟩,⟨Z2144,(R Z6188 u88 88),Z2144,Z2144⟩,⟨Z2942,Z6907,Z2942,Z2942⟩⟩,⟨⟨Z557,Z4414,Z557,Z557⟩,⟨(R u93 Z1490 93),Z5533,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2249 12),(R Z6356 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3201,Z7138,Z3201,Z3201⟩⟩,⟨⟨Z936,Z4596,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5708,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6528,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z7310,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,(R (R Z7409 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z1025 84),Z4769,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1759,Z5772,Z1759,Z1759⟩,⟨(R u49 Z2528 49),Z6578,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),Z4892,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z1940 40),Z6078,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u120 Z2762 120),(R (R Z6789 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4226,(R Z7790 u64 64),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1384,Z5434,Z1384,Z1384⟩,⟨Z2182,(R Z6248 u88 88),Z2182,Z2182⟩,⟨(R Z2993 u124 124),(R Z6959 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4472,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5591,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6404 u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3320,(R (R Z7197 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z4804,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),Z5958,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6648,Z2575,Z2575⟩⟩,⟨⟨Z277,Z3861,Z7550,Z277⟩,⟨(R u93 Z1286 93),Z5228,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6114,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6843,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4336,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1413,Z5464,Z1413,Z1413⟩,⟨(R Z2211 u47 47),(R (R Z6294 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7028,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z768,Z4516,Z768,Z768⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5619,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2326 109),Z6444,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3368,(R Z7247 u64 64),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R (R Z7447 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1117,Z4828,Z1117,Z1117⟩,⟨Z1833,Z5996,Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6696,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3885,(R Z7649 u88 88),(R u39 Z315 39)⟩,⟨Z1335,Z5252,Z1335,Z1335⟩,⟨Z2083,Z6158,Z2083,Z2083⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6877 u64 64),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u12 Z517 12),Z4380,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1468 29),Z5512,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2234,(R (R Z6330 u16 16) u80 80),Z2234,Z2234⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z905 u20 20),Z4553,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1639,Z5665,Z1639,Z1639⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6486 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3460,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3735,(R (R Z7471 u16 16) u80 80),(R u12 Z152 12)⟩,⟨Z1154,Z4853,Z1154,Z1154⟩,⟨Z1864,Z6036,Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R Z6763 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4028,Z7737,(R Z352 u103 103)⟩,⟨Z1357,Z5280,Z1357,Z1357⟩,⟨Z2156,Z6196,Z2156,Z2156⟩,⟨Z2953,(R Z6920 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R Z561 u76 76),Z4428,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),Z5540,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2254 60),Z6366,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3207,Z7154,Z3207,Z3207⟩⟩,⟨⟨(R Z959 u20 20),Z4604,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5715,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6536,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,(R Z7352 u64 64),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z7387 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z970 84),Z4656,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1735,Z5732,Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6552,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3758,(R (R Z7477 u16 16) u80 80),(R u84 Z177 84)⟩,⟨Z1169,Z4862,Z1169,Z1169⟩,⟨(R Z1870 u104 104),Z6048,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2731,Z6774,Z2731,Z2731⟩⟩,⟨⟨Z359,Z4198,Z7750,Z359⟩,⟨Z1363,Z5298,Z1363,Z1363⟩,⟨Z2164,Z6210,Z2164,Z2164⟩,⟨(R u60 Z2962 60),(R (R Z6936 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4441,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1499 93),Z5549,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2259 60),Z6380,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7172 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R (R Z7416 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4774,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1765,Z5797,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6588,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3800,(R Z7510 u88 88),Z244⟩,⟨Z1209,Z5211,Z1209,Z1209⟩,⟨Z1960,Z6088,Z1960,Z1960⟩,⟨(R u120 Z2771 120),Z6801,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R Z7822 u64 64),(R u65 Z434 65)⟩,⟨Z1395,Z5443,Z1395,Z1395⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨Z2999,(R Z6980 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4490,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1533 93),Z5599,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2315 109),Z6416,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3331,(R Z7203 u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R (R Z7434 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1096,Z4813,Z1096,Z1096⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6660,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z3874,Z7586,Z292⟩,⟨Z1304,Z5236,Z1304,Z1304⟩,⟨(R (R u39 Z2003 39) u47 47),Z6128,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u120 Z2817 120),Z6851,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z495,Z4349,Z495,Z495⟩,⟨(R u60 Z1420 60),Z5474,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2218,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2218,Z2218⟩,⟨(R u60 Z3054 60),Z7059,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z776,Z4527,Z776,Z776⟩,⟨(R u93 Z1590 93),Z5636,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),(R Z6460 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3432,Z7272,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1139,Z4836,Z1139,Z1139⟩,⟨Z1838,Z6010,Z1838,Z1838⟩,⟨Z2628,(R (R Z6716 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z329,Z3992,(R (R Z7672 u64 64) u88 88),Z329⟩,⟨Z1345,Z5261,Z1345,Z1345⟩,⟨(R u109 Z2115 109),Z6172,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2908 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z524,Z4394,Z524,Z524⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5521,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2239,(R (R Z6342 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7088,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z922 84),Z4568,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5674,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6500,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,(R (R Z7301 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R (R Z7400 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z980,Z4675,Z980,Z980⟩,⟨Z1750,Z5741,Z1750,Z1750⟩,⟨(R u113 Z2521 113),Z6560,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3763,(R (R Z7481 u16 16) u80 80),(R u84 Z186 84)⟩,⟨Z1190,Z4870,Z1190,Z1190⟩,⟨(R u109 Z1905 109),Z6058,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2751,Z2751⟩⟩,⟨⟨(R u40 Z366 40),Z4211,(R Z7758 u64 64),(R u40 Z366 40)⟩,⟨Z1374,Z5420,Z1374,Z1374⟩,⟨Z2174,Z6224,Z2174,Z2174⟩,⟨Z2978,(R (R Z6941 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z579 12),Z4446,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5567,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2269,Z6388,Z2269,Z2269⟩,⟨(R u120 Z3305 120),(R (R Z7189 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7421 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4779,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1799,Z5809,Z1799,Z1799⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3830,Z7528,(R u14 Z261 14)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5216,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R Z1971 u104 104),Z6096,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2775 120),(R (R Z6828 u64 64) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z455,Z4318,(R Z7832 u64 64),Z455⟩,⟨Z1406,Z5452,Z1406,Z1406⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7000 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z724,Z4494,Z724,Z724⟩,⟨(R u29 Z1555 29),Z5606,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z6428,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R Z7227 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z87,Z3651,(R (R Z7439 u16 16) u80 80),Z87⟩,⟨Z1102,Z4817,Z1102,Z1102⟩,⟨Z1826,(R Z5982 u88 88),Z1826,Z1826⟩,⟨(R u49 Z2591 49),Z6668,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3878,Z7616,(R Z297 u78 78)⟩,⟨Z1322,Z5241,Z1322,Z1322⟩,⟨(R u40 (R u39 Z2035 39) 40),Z6142,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨(R u120 Z2868 120),Z6865,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4362,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5489,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2223,(R (R Z6312 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u60 Z3061 60),(R (R Z7068 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4532,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z5653,Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R Z6472 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3439,Z7278,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R (R Z7457 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z4842,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1848,Z6018,Z1848,Z1848⟩,⟨(R u84 Z2664 84),Z6741,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z340,Z4006,(R (R Z7686 u64 64) u88 88),Z340⟩,⟨Z1349,Z5268,Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z6180,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),Z6895,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,Z4402,Z554,Z554⟩,⟨(R u93 Z1487 93),Z5527,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2245 60),Z6350,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7111 u88 88),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z926,Z4584,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5693,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z6520,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3495,(R (R Z7305 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R (R Z7405 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z1019 84),Z4688,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1754,Z5756,Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z6568 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z201 1)⟩,⟨(R Z1195 u88 88),Z4884,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1934,Z6068,Z1934,Z1934⟩,⟨(R Z2757 u56 56),(R (R Z6786 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z380,Z4219,(R Z7781 u64 64),Z380⟩,⟨Z1380,Z5429,Z1380,Z1380⟩,⟨Z2178,Z6238,Z2178,Z2178⟩,⟨Z2990,Z6948,Z2990,Z2990⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4452,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5587,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6396,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3317,(R (R Z7193 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z44 1)⟩,⟨Z1065,Z4801,Z1065,Z1065⟩,⟨(R Z1813 u103 103),Z5855,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z6638,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3858,Z7534,(R u14 Z267 14)⟩,⟨(R u29 Z1267 29),Z5223,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,Z6108,Z1975,Z1975⟩,⟨Z2780,Z6839,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z466 14),Z4330,(R Z7852 u64 64),(R u14 Z466 14)⟩,⟨Z1410,Z5458,Z1410,Z1410⟩,⟨Z2205,Z6284,Z2205,Z2205⟩,⟨Z3041,Z7020,Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4506,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1565 29),Z5612,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2323 109),Z6438,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,Z7243,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z1111,Z4824,Z1111,Z1111⟩,⟨(R u40 Z1830 40),Z5990,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2605 113),Z6690,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3882,(R Z7637 u88 88),Z308⟩,⟨Z1329,Z5248,Z1329,Z1329⟩,⟨(R u40 Z2043 40),Z6152,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6873 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z512,Z4373,Z512,Z512⟩,⟨(R u84 Z1444 84),Z5509,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2230,(R (R Z6324 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u60 Z3068 60),(R (R Z7072 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4546,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5658,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2467,(R Z6480 u88 88),Z2467,Z2467⟩,⟨Z3455,(R Z7291 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R (R Z7468 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z4849,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1858,(R Z6026 u64 64),Z1858,Z1858⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6754,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4023,Z7716,(R Z349 u103 103)⟩,⟨Z1354,Z5275,Z1354,Z1354⟩,⟨Z2150,Z6190,Z2150,Z2150⟩,⟨Z2946,Z6908,Z2946,Z2946⟩⟩,⟨⟨Z558,Z4416,Z558,Z558⟩,⟨(R u93 Z1491 93),Z5535,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2250 60),Z6358,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3202,Z7143,Z3202,Z3202⟩⟩,⟨⟨Z954,Z4600,Z954,Z954⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5710,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6530 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,Z7323,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z1029 84),Z4770,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1760,Z5774,Z1760,Z1760⟩,⟨(R u49 Z2529 49),Z6580,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R Z7501 u88 88),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),Z4896,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,Z6080,Z1943,Z1943⟩,⟨(R u120 Z2763 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4227,(R Z7795 u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1385,Z5436,Z1385,Z1385⟩,⟨Z2183,Z6252,Z2183,Z2183⟩,⟨(R Z2994 u124 124),(R Z6971 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4475,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5592,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2306 45),Z6408,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,(R (R Z7198 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),Z4806,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,Z5960,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z6650 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z283,Z3864,Z7552,Z283⟩,⟨(R u93 Z1287 93),Z5229,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6116,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨(R u63 Z2802 63),Z6844,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u12 Z474 12),Z4342,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1414,Z5466,Z1414,Z1414⟩,⟨(R Z2212 u47 47),(R (R Z6296 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7038 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4518,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5620,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2328 109),(R Z6446 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,Z7248,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,(R (R Z7448 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1119,Z4829,Z1119,Z1119⟩,⟨Z1834,Z6002,Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R Z6698 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3886,(R Z7655 u88 88),(R u39 Z318 39)⟩,⟨Z1336,Z5253,Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z6162,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6880 u64 64),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u12 Z518 12),Z4382,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1469 29),Z5514,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,(R (R Z6332 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7077 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4554,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1645,Z5666,Z1645,Z1645⟩,⟨(R Z2484 u80 80),(R Z6488 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3462,(R (R Z7296 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3737,(R (R Z7472 u16 16) u80 80),(R u12 Z159 12)⟩,⟨Z1155,Z4854,Z1155,Z1155⟩,⟨(R Z1865 u104 104),Z6038,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z4031,Z7739,Z353⟩,⟨Z1358,Z5283,Z1358,Z1358⟩,⟨(R Z2157 u46 46),Z6198,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2956,(R (R Z6932 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R Z562 u76 76),Z4430,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),Z5542,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2255 12),Z6368,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3208,Z7156,Z3208,Z3208⟩⟩,⟨⟨(R Z960 u20 20),Z4614,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1712,Z5718,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6542,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,Z7357,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37549 ok37549)
