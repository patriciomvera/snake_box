import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s33675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 303139) (lf 1134986279256702992) (lf 303139) (lf 303139)) (node (lf 15503909063) (lf 747682759824424974) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 127554355527716) (lf 15638257863) (lf 15638257863))) (node (node (lf 9739988966106397196292) (lf 83568118751256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315234829) (lf 7895981169550786134046) (lf 7315234829) (lf 7315234829)) (node (lf 5436465169) (lf 91269867634726) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 17181868148) (lf 16443662515) (lf 16443662515))) (node (node (lf 87420906365067) (lf 1008913530592428078) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025317) (lf 963864884029276204) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 1099005862830047336) (lf 122609976533143) (lf 122609976533143)) (lf 141304224555201)) (node (node (lf 17044108140563) (lf 1008923970718318659) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362575925) (lf 963875879145553984) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1153051256375050252) (lf 15101321431) (lf 15101321431)) (lf 3424565))) (node (node (node (lf 1335435) (lf 112163272884259) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 6641602569237720039448) (lf 12148056197) (lf 12148056197)) (node (lf 127557845958792) (lf 1130511268542185492) (lf 127557845958792) (lf 127557845958792)) (node (lf 16040943819) (lf 12348686392) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268844169) (lf 810737553727979550) (lf 10268844169) (lf 10268844169)) (node (lf 3154436111) (lf 8264952079822667284510) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 1130531062167699512) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1071964470836330564) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898509) (lf 1008905279020490804) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577405095) (lf 7527136368864564609070) (lf 16577405095) (lf 16577405095)) (node (lf 6510288921) (lf 78074452492296) (lf 6510288921) (lf 6510288921)) (lf 3416479)) (node (node (lf 10671546503) (lf 8264825971336519286800) (lf 10671546503) (lf 10671546503)) (node (lf 1135012671898681516) (lf 1008923970718318670) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 140752589668568) (lf 972855590743834638) (lf 140752589668568) (lf 140752589668568)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 918841536031588368) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 7084360455804573614104) (lf 11745419399) (lf 11745419399)) (node (lf 12249124497688531386380) (lf 12349300792) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127393965) (lf 118760544075846) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167489035) (lf 783720896249823267) (lf 5167489035) (lf 5167489035)) (node (lf 4362461201) (lf 7896161313535881281566) (lf 4362461201) (lf 4362461201)) (node (lf 121510599237781) (lf 1071964473856475204) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913385) (lf 1108016358136594512) (lf 7986913385) (lf 7986913385))) (node (node (lf 3422740499) (lf 1135012667535654947) (lf 3422740499) (lf 3422740499)) (node (lf 3825639449) (lf 8265096203806836424750) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 108860778528776) (lf 1827037) (lf 1827037)) (lf 3277077)) (node (node (lf 10330573011789929414664) (lf 774698305979777040) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197728441) (lf 1062934733338279944) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 17181081620) (lf 1925283) (lf 1925283)) (lf 3424597))) (node (node (node (lf 2617368583) (lf 878288798956634136) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279761125512) (lf 954846689524039704) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 61028331806735) (lf 2097403) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040935598) (lf 134154915053656) (lf 16040935598) (lf 16040935598))) (node (node (lf 918813498284261508) (lf 1008900885470511148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638579221) (lf 7822230229749414133804) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 129752774836304) (lf 48934106488855) (lf 48934106488855)) (lf 2072701)) (node (node (lf 5704687637) (lf 116553870327875) (lf 5704687637) (lf 5704687637)) (node (lf 1548467) (lf 954862082686828596) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 101164465455116) (lf 15101305037) (lf 15101305037)) (lf 3490079)) (node (node (lf 19059081228) (lf 7822230214356251344912) (lf 19059081228) (lf 19059081228)) (node (lf 1613893) (lf 891797947766325260) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 127553416003606) (lf 16443613413) (lf 16443613413)) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 1351843) (lf 9298167898639304491024) (lf 1351843) (lf 1351843)) (node (lf 13356277897) (lf 85221681266702) (lf 13356277897) (lf 13356277897)) (node (lf 16040911015) (lf 135250937036836) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188963496839159814) (lf 954870333587488792) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 130303739125901) (lf 7084333437505344225310) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223377) (lf 1071947981182058534) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 1071947978161913894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96217938927759) (lf 864790088797028387) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 8265096202707324796972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 1071986464089030764) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304157438144)) (node (node (lf 10256524826167014998022) (lf 1135024766928781398) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4094074925) (lf 8265096213702441074752) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 91268994875406) (lf 53332690018385) (lf 53332690018385)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 878288798419763216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 7822194189957278826520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 1071941933398343700) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 130854232637496) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 918821190502998046) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 7822284265248361283614) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 1130538758749208632) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513849524) (lf 1071965570347958342) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1140957193) (lf 918839882200670272) (lf 1140957193) (lf 1140957193)) (node (lf 16577355927) (lf 8265006131814288850990) (lf 16577355927) (lf 16577355927)) (node (lf 15101272279) (lf 6789068426640514777096) (lf 15101272279) (lf 15101272279)) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 6641539514444890226704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532543) (lf 9298167936022699835476) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 82473304375316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375437))) (node (node (node (lf 10000375941) (lf 954870333050617872) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 8264952076524132401176) (lf 11208532105) (lf 11208532105)) (node (lf 121509793800333) (lf 13288824902) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930401964) (lf 135253218738246) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3020005381) (lf 810742501865848876) (lf 3020005381) (lf 3020005381)) (node (lf 532525) (lf 9298167906335885885470) (lf 532525) (lf 532525)) (node (lf 134705007206597) (lf 1130538759554515012) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986815033) (lf 1153052360986968152) (lf 7986815033) (lf 7986815033))) (node (node (lf 14161207443) (lf 112155421147203) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 9298167915131978907694) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 130851011411976) (lf 1810587) (lf 1810587)) (lf 3408153)) (node (node (lf 101715094462613) (lf 9297933711458680799248) (lf 101715094462613) (lf 101715094462613)) (node (lf 140750441922748) (lf 140747891343368) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 9002839851673342902292) (lf 7047258181) (lf 7047258181)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 878296495538143256) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 7896161310237346398232) (lf 11745468587) (lf 11745468587)) (node (lf 61029271330887) (lf 891802896575283236) (lf 61029271330887) (lf 61029271330887)) (node (lf 7449976913) (lf 130857453863016) (lf 7449976913) (lf 7449976913))) (node (node (lf 918828891648401540) (lf 810743601377476654) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864341) (lf 7527136367765052981292) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003799) (lf 134150821412944) (lf 65426781003799) (lf 65426781003799)) (lf 141304224719085)) (node (node (lf 117110136283283) (lf 117660831105102) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 7896161325630509187124) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 127552744914956) (lf 16980353229) (lf 16980353229)) (lf 3227941)) (node (node (lf 1302559) (lf 7527136352371890192400) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 1062934733606715404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 17181098006) (lf 16443547813) (lf 16443547813)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 7084261376612771282968) (lf 1351717) (lf 1351717)) (node (lf 15638143173) (lf 1130534357884059662) (lf 15638143173) (lf 15638143173)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841))) (node (node (lf 9731907719) (lf 1134996726496591896) (lf 9731907719) (lf 9731907719)) (node (lf 130304812884109) (lf 7895990176750040891422) (lf 130304812884109) (lf 130304812884109)) (node (lf 102158438002440724053245970) (lf 140748629696550) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566549) (lf 972878680488017976) (lf 8389566549) (lf 8389566549))) (node (node (lf 711647915559436422) (lf 98961281540148) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857884217955877012) (lf 9298167914032467279916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 1108016360619688046) (lf 5973401685) (lf 5973401685)) (lf 3187075)) (node (node (lf 118207768879251) (lf 6346364587667236257808) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107757) (lf 9298167925027583557696) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818512) (lf 127552879132686) (lf 193520556818512) (lf 193520556818512)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 878296495001272336) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 6641611576436974796824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 1130511268676403222) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 13153992772) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 954852741804097566) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 918821190637289502) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544182333624451366932) (lf 107762542051396) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023543) (lf 1071975465952673872) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 954868685058244672) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287270054) (lf 7896125293534955274286) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622493337) (lf 9076464691784659927048) (lf 123709622493337) (lf 123709622493337)) (lf 3293449)) (node (node (lf 48929945346069) (lf 7822131135164449013776) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581247) (lf 1130494775062216712) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 91269397528596) (lf 1876163) (lf 1876163)) (lf 3539277))) (node (node (node (lf 13221666949) (lf 1008885487810928656) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 7822284261949826400280) (lf 15637733513) (lf 15637733513)) (node (lf 1062962225558880396) (lf 14496784472) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909391) (lf 15838576720) (lf 909391) (lf 909391))) (node (node (lf 95117487743115) (lf 918828892922937388) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 783720898397323308) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1130522267014070342) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852466233) (lf 1153055660864077932) (lf 7852466233) (lf 7852466233))) (node (node (lf 3556941843) (lf 963882476215304259) (lf 3556941843) (lf 3556941843)) (node (lf 12953526453) (lf 7896071253637961613364) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 7969822176946659196936) (lf 1826971) (lf 1826971)) (lf 3440925)) (node (node (lf 972878684850667668) (lf 783705505234534416) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 565315) (lf 698140415009931276) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1098959680724140052) (lf 7315693605) (lf 7315693605)) (lf 3440987))) (node (node (node (lf 10134610055) (lf 810737553325326360) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 9298122867041077215256) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465358) (lf 1062939682415673380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909393) (lf 130857722298476) (lf 909393) (lf 909393))) (node (node (lf 43433863553039) (lf 878307492130979886) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 8265006130714777223212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 17181139024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345131196)) (node (node (lf 117110136283269) (lf 138546787237955) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466539) (lf 9298122882434240004148) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 135249326424076) (lf 794719) (lf 794719)) (lf 3211559)) (node (node (lf 105014031999119) (lf 8265006115321614434320) (lf 105014031999119) (lf 105014031999119)) (node (lf 14295801989) (lf 1130537656284774412) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 972859988790345750) (lf 7047274535) (lf 7047274535)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 7895918115857467949080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127557845958852) (lf 738675560972320788) (lf 127557845958852) (lf 127557845958852)) (node (lf 7449960491) (lf 130853024677926) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731907717) (lf 774706001822973982) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763674252) (lf 7527082316872943042590) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309215443) (lf 101165472284728) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 9076770962947600744504) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 783713206178758790) (lf 963869282075697204) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819308711) (lf 7822230230848925761582) (lf 12819308711) (lf 12819308711)) (node (lf 5973401625) (lf 140754334679156) (lf 5973401625) (lf 5973401625)) (lf 3260675)) (node (node (lf 14429659287) (lf 7526956208386795044880) (lf 14429659287) (lf 14429659287)) (node (lf 16980123837) (lf 8265105227498765598796) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 17181032462) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 810727102260609040) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 7822203197156533583896) (lf 15503581351) (lf 15503581351)) (node (lf 59928820162573) (lf 1071941933532561430) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 134153572876356) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7453250302387237781643) (lf 1008913529518686238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 954849988058923038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530437) (lf 1044942876092203076) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 1071984262045827152) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731948684) (lf 963877535526600768) (lf 9731948684) (lf 9731948684)) (node (lf 1107989973884518550) (lf 963865983540903982) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 778323) (lf 7305586267904576503816) (lf 778323) (lf 778323)) (lf 3244301)) (node (node (lf 31337759285257) (lf 6420241635954756255760) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564831) (lf 85221278613512) (lf 1564831) (lf 1564831)) (node (lf 1892547) (lf 129752305074196) (lf 1892547) (lf 1892547)) (lf 3178833))) (node (node (node (lf 1543577607) (lf 1134986279256612880) (lf 1543577607) (lf 1543577607)) (node (lf 15637880969) (lf 918817892102406168) (lf 15637880969) (lf 15637880969)) (node (lf 44535523139655) (lf 15973179502) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 2097232) (lf 7449731119) (lf 7449731119))) (node (node (lf 112709673787525) (lf 107213927071788) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308936883) (lf 9297942734051098345516) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1098987171132375110) (lf 1761367) (lf 1761367)) (lf 1693418338057388088)) (node (node (lf 5704458261) (lf 1135019267223158860) (lf 5704458261) (lf 5704458261)) (node (lf 516157) (lf 7822338320538517733428) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 8707529812508821061644) (lf 2056395) (lf 2056395)) (lf 3359007)) (node (node (lf 1302683) (lf 9297942718657935556624) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 747682759690207244) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 101165136543766) (lf 15906709733) (lf 15906709733)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 864774695835664408) (lf 13355901063) (lf 13355901063)) (node (lf 7315234859) (lf 7084324430306089467934) (lf 7315234859) (lf 7315234859)) (node (lf 5436465229) (lf 828753601303609382) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479568) (lf 134156391448686) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 43432789794823) (lf 107214061289518) (lf 43432789794823) (lf 43432789794823)) (node (lf 103916265447589) (lf 7896125292435443646508) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 1062977065811017832) (lf 119311441649815) (lf 119311441649815)) (lf 210014640652382)) (node (node (lf 7822230218758660702340) (lf 1008922871206674499) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056363) (lf 7896125303430559924288) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1062926485121794060) (lf 6376054815) (lf 6376054815)) (lf 3244337)) (node (node (lf 999903581552459926) (lf 9298077826646756917264) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 47834057990151) (lf 698140415144149006) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986798631) (lf 101166076067876) (lf 7986798631) (lf 7986798631)) (lf 3408249))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 319523) (lf 9298113855443775946768) (lf 319523) (lf 319523)) (node (lf 14430036103) (lf 828747553117241358) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 129753378816036) (lf 15638257831) (lf 15638257831))) (node (node (lf 9739988966106397196292) (lf 107212584894488) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403915789) (lf 8264916051025648255006) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 972868789379727398) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 17181884534) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387275) (lf 1135002774548742190) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025301) (lf 1008900880974069804) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 1130537662458789992) (lf 135804116066455) (lf 135804116066455)) (lf 17249042656)) (node (node (lf 17044108140551) (lf 1008923977362178134) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362575917) (lf 1008911876090347584) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 81373390077966) (lf 15101321375) (lf 15101321375)) (lf 3359035))) (node (node (node (lf 1597579) (lf 684626312694005776) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 7084324427007554584600) (lf 15369412773) (lf 15369412773)) (node (lf 127557845942408) (lf 891797948303196180) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040943787) (lf 118759604551736) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268844169) (lf 810734798842003486) (lf 10268844169) (lf 10268844169)) (node (lf 7449468967) (lf 9297969747952281223198) (lf 7449468967) (lf 7449468967)) (node (lf 64327135158341) (lf 1071957876786708536) (lf 64327135158341) (lf 64327135158341)) (node (lf 134705544077493) (lf 1098986069003206724) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1140973577) (lf 1008913530995081268) (lf 1140973577) (lf 1140973577)) (node (lf 16577405079) (lf 864786791201767470) (lf 16577405079) (lf 16577405079)) (node (lf 123709622509781) (lf 5534689829625983565832) (lf 123709622509781) (lf 123709622509781)) (lf 3449251)) (node (node (lf 118208171532423) (lf 9297843639466133225488) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 1135024762163740750) (lf 1564735) (lf 1564735)) (node (lf 140752589652184) (lf 1071934784022380558) (lf 140752589652184) (lf 140752589652184)) (lf 3227975))) (node (node (node (lf 10000343173) (lf 79170072240144) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 7527082313574408159256) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871749) (lf 16845832248) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 127556637229126) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3020038157) (lf 783720904101576748) (lf 3020038157) (lf 3020038157)) (node (lf 532527) (lf 9298113863140357341214) (lf 532527) (lf 532527)) (node (lf 134704738771141) (lf 1098986071620747332) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913369) (lf 140753461166160) (lf 7986913369) (lf 7986913369))) (node (node (lf 10134659219) (lf 1135012670153392192) (lf 10134659219) (lf 10134659219)) (node (lf 4362543129) (lf 9298113871936450363438) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 9127460872) (lf 1810643) (lf 1810643)) (lf 3211543)) (node (node (lf 10330573028832560988180) (lf 7822194185559232315408) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115624304824) (lf 1071941932593037320) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 9002749779680795328532) (lf 1990851) (lf 1990851)) (lf 3539285))) (node (node (node (lf 4764852231) (lf 774702701744513048) (lf 4764852231) (lf 4764852231)) (node (lf 127555698213000) (lf 963853888912998424) (lf 127555698213000) (lf 127555698213000)) (node (lf 61028197556295) (lf 747687708499165220) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040902830) (lf 135254426697816) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046280383705464964) (lf 1008913530458210348) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987412501) (lf 7896017206044386557996) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254295) (lf 138004547862608) (lf 65426915254295) (lf 65426915254295)) (lf 208915598835772)) (node (node (lf 83418980840614172431630340) (lf 116561319460942) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548459) (lf 963869282075787316) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 107761535320076) (lf 16980386013) (lf 16980386013)) (lf 3522847)) (node (node (lf 19059408916) (lf 7896017190651223769104) (lf 19059408916) (lf 19059408916)) (node (lf 11953868503918561476612) (lf 85221547048972) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676933) (lf 129752439291926) (lf 15906676933) (lf 15906676933)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 6346391613663047041048) (lf 1368227) (lf 1368227)) (node (lf 15638143175) (lf 1044920335231418382) (lf 15638143175) (lf 15638143175)) (node (lf 16577781959) (lf 17181212708) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188963496839159812) (lf 963853888912908312) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 103915460010125) (lf 7527055295275178770462) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502292496) (lf 1098969578946330662) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007157) (lf 1107976775717748774) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 864790095440904244) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 9298113870836938735660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 1130534364192292972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248813248)) (node (node (lf 10256777027746147745798) (lf 1135030259721961539) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 499765) (lf 9298113881832055013440) (lf 499765) (lf 499765)) (node (lf 1585320401457315920) (lf 101164599672846) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935))) (node (node (node (lf 1089541) (lf 774698303698001936) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 7895981166252251250712) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1130538756333289492) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 134152767569976) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1006739467) (lf 918841536971112478) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 7896071241543333707806) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610133) (lf 140754334187576) (lf 64327403610133) (lf 64327403610133)) (node (lf 1103514964915290292) (lf 1107994367903793222) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 44531361882121) (lf 105558351282211) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577454247) (lf 9298023799943902789678) (lf 16577454247) (lf 16577454247)) (node (lf 123709622509721) (lf 7305577260705321746440) (lf 123709622509721) (lf 123709622509721)) (lf 3178761)) (node (node (lf 1253401) (lf 7084261372214724771856) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 9298167937122211463254) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 6789077440436839301140) (lf 1892581) (lf 1892581)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 963849490866135056) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 9297969744653746339864) (lf 15637733541) (lf 15637733541)) (node (lf 130305886822541) (lf 16845946950) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 17181491270) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167489029) (lf 864785697394393132) (lf 5167489029) (lf 5167489029)) (node (lf 368657) (lf 6641611587432091074604) (lf 368657) (lf 368657)) (node (lf 134704470204565) (lf 140750642962500) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986683961) (lf 1153056759033544792) (lf 7986683961) (lf 7986683961))) (node (node (lf 7748434236364146507923) (lf 112163272900684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581241) (lf 7527136372163099492404) (lf 1581241) (lf 1581241)) (node (lf 1827027) (lf 135249057988616) (lf 1827027) (lf 1827027)) (lf 3424537)) (node (node (lf 101715094446217) (lf 6641611572038928285712) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922744) (lf 140754333794312) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 9002893894868871446548) (lf 7047258149) (lf 7047258149)) (lf 3490135))) (node (node (node (lf 9597689991) (lf 783709901133471768) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 8265096191712208519192) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 1130512369127571492) (lf 61028197523471) (lf 61028197523471)) (node (lf 909421) (lf 134155988795496) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 864786790262095907) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 864785691690139692) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 138005084799056) (lf 65426780905495) (lf 65426780905495)) (lf 141304224653533)) (node (node (lf 99516071190661) (lf 123151745400899) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564843) (lf 8265096207105371308084) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 129751768203276) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 1288081174635470870) (lf 864770298527350800) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 14295867589) (lf 1071941932861472780) (lf 14295867589) (lf 14295867589)) (node (lf 15369543845) (lf 7305658333195195957270) (lf 15369543845) (lf 15369543845)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 7526983234382605828120) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564237449) (lf 1130485979774369812) (lf 14564237449) (lf 14564237449)) (node (lf 1908967) (lf 11140726822) (lf 1908967) (lf 1908967))) (node (node (lf 10268778631) (lf 1134990677303123992) (lf 10268778631) (lf 10268778631)) (node (lf 846771849111306380) (lf 8264925058224903012382) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430150867) (lf 140754334040102) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 1044936275599687736) (lf 8389566517) (lf 8389566517))) (node (node (lf 783705509597364358) (lf 954862087988478004) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 7084360467899201519662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603545) (lf 1130538762373087342) (lf 48934106603545) (lf 48934106603545)) (lf 3195139)) (node (node (lf 10671562903) (lf 6420151563962208682000) (lf 10671562903) (lf 10671562903)) (node (lf 1024061) (lf 954875276826361932) (lf 1024061) (lf 1024061)) (node (lf 193520556769360) (lf 129751902421006) (lf 193520556769360) (lf 193520556769360)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 4630585349) (lf 4630585349)) (node (lf 1324114368157466630) (lf 7084333434206809341976) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 42336231399437) (lf 891797948437413910) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 127556503011396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 954849988058832926) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 7822338308443889827870) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308436063486623764) (lf 138001863278660) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974963) (lf 1098997064119550032) (lf 974963) (lf 974963))) (node (node (lf 79724123619464) (lf 954868679756505152) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974287270038) (lf 8265060175009817395246) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14564368537) (lf 82472499068936) (lf 14564368537) (lf 14564368537)) (lf 3326217)) (node (node (lf 31337759301641) (lf 7895918111459421437968) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575599) (lf 828747552714588168) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 101165002326036) (lf 1876131) (lf 1876131)) (lf 3359055))) (node (node (node (lf 13221798021) (lf 1008885487811190800) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 7896071238244798824472) (lf 12416491657) (lf 12416491657)) (node (lf 1062970472097464460) (lf 15570526312) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 909359) (lf 15972810832) (lf 909359) (lf 909359))) (node (node (lf 112709673787531) (lf 918841537910636588) (lf 112709673787531) (lf 112709673787531)) (node (lf 11289920812058490978322) (lf 7822203208151649861676) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9002984002601856041108) (lf 1044943975603830854) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7047159865) (lf 1153056760509939822) (lf 7047159865) (lf 7047159865))) (node (node (lf 5704425491) (lf 963882483530252364) (lf 5704425491) (lf 5704425491)) (node (lf 106115288703129) (lf 8265006135112823734324) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 78074720927756) (lf 1728715) (lf 1728715)) (lf 3473693)) (node (node (lf 7969822186296669536392) (lf 7822203192758487072784) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 581699) (lf 10403020812) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 9002983966861419020308) (lf 7852564549) (lf 7852564549)) (lf 3473755))) (node (node (node (lf 11208351879) (lf 878300893584719896) (lf 11208351879) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 9298167903037351002136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929432590) (lf 1071946881670430756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 893033) (lf 134156257230956) (lf 893033) (lf 893033))) (node (node (lf 25840603750411) (lf 918829992434565166) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740197) (lf 9298023798844391161900) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215052822) (lf 1130531064315183192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445872513900345000124)) (node (node (lf 810731505810817156) (lf 138551552344142) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466523) (lf 9298167918430513791028) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 17181016076) (lf 6510338079) (lf 6510338079)) (lf 3309863)) (node (node (lf 122606218043535) (lf 9298023783451228373008) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747289221) (lf 1107970729880502284) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 1107967979624726550) (lf 7449927751) (lf 7449927751)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 8264852997332330070040) (lf 12148121765) (lf 12148121765)) (node (lf 118760544960648) (lf 747682760227078164) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040960235) (lf 135251071254566) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907717) (lf 878296495940796446) (lf 9731907717) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 810734799580200990) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 138001057972280) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 1153052358839484472) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1187857) (lf 963877534721294388) (lf 1187857) (lf 1187857)) (node (lf 12819308695) (lf 7896017207143898185774) (lf 12819308695) (lf 12819308695)) (node (lf 6510288981) (lf 140753998405750) (lf 6510288981) (lf 6510288981)) (lf 3293443)) (node (node (lf 10671546515) (lf 684626313432203280) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 9298122895628379537484) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095064) (lf 747675608838094862) (lf 123709958095064) (lf 123709958095064)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 2483200005) (lf 2483200005)) (node (lf 1368199) (lf 7895990173451506008088) (lf 1368199) (lf 1368199)) (node (lf 59928551661581) (lf 11007123492) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 135253084520516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 1134996726899245086) (lf 1155085) (lf 1155085)) (node (lf 4362461229) (lf 963857187447881758) (lf 4362461229) (lf 4362461229)) (node (lf 119311307530389) (lf 1130531062973005892) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880279) (lf 1099005860212703312) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731948680) (lf 1008911880586788928) (lf 9731948680) (lf 9731948680)) (node (lf 1515577) (lf 1008901980485697582) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 7969669054559328321544) (lf 778315) (lf 778315)) (lf 3162383)) (node (node (lf 48929945329673) (lf 6641602564839673528336) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226783) (lf 972862740790706184) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 130851816718356) (lf 1892515) (lf 1892515)) (lf 3342675))) (node (node (node (lf 2617319431) (lf 1135014318145765392) (lf 2617319431) (lf 2617319431)) (node (lf 101166211170440) (lf 7896125281440327368728) (lf 101166211170440) (lf 101166211170440)) (node (lf 61028331806795) (lf 16846274670) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040935654) (lf 127557845188696) (lf 16040935654) (lf 16040935654))) (node (node (lf 112711552868493) (lf 954857689941966892) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 7084360466799689891884) (lf 1466515) (lf 1466515)) (node (lf 48934106587207) (lf 1130538759688732742) (lf 48934106587207) (lf 48934106587207)) (lf 2072827)) (node (node (lf 46732801155093) (lf 1135019264605519939) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 7896125296833490157620) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 82472767504396) (lf 1663131) (lf 1663131)) (lf 3408159)) (node (node (lf 1269907) (lf 7084360451406527102992) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 828747552983023628) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 108861718052886) (lf 16443580645) (lf 16443580645)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 7527046288075924013086) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 882796796832153638) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986896979) (lf 135255903092846) (lf 7986896979) (lf 7986896979))) (node (node (lf 43433863667727) (lf 954858784151855150) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447573) (lf 8265060173910305767468) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 1130533264412213352) (lf 135804250415255) (lf 135804250415255)) (lf 210014640521278)) (node (node (lf 954862087049461892) (lf 1008922877850550356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056347) (lf 8265060184905422045248) (lf 2056347) (lf 2056347)) (node (lf 778319) (lf 1071933684510752780) (lf 778319) (lf 778319)) (lf 3195187)) (node (node (lf 999903581552459918) (lf 954842291477528592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027664488512300269574) (lf 10403037198) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 107763145932836) (lf 6912794663) (lf 6912794663)) (lf 3424633))))) (node (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 352291) (lf 8265105194513416765456) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 882790748645785614) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 130852890460196) (lf 16577847527) (lf 16577847527))) (node (node (lf 1188959098322862084) (lf 954852741401444376) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95119232770189) (lf 9297933719155262193694) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 1044926383417786406) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 1153055656032239652) (lf 16577880243) (lf 16577880243))) (node (node (lf 87420906365063) (lf 1135002771931029550) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859460757) (lf 1135001672419491884) (lf 134702859460757) (lf 134702859460757)) (node (lf 8191327264458147414166) (lf 1108013062084804712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249042624)) (node (node (lf 47830836387863) (lf 1135024764781297750) (lf 47830836387863) (lf 47830836387863)) (node (lf 532541) (lf 1135012667535769664) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 675618014800035854) (lf 14967038111) (lf 14967038111)) (lf 3391803))) (node (node (node (lf 1335443) (lf 878285499884830736) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 7527046284777389129752) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 85222083919892) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 127555697705016) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187977) (lf 864777994370547742) (lf 1187977) (lf 1187977)) (node (lf 7449468943) (lf 7527136360068471586846) (lf 7449468943) (lf 7449468943)) (node (lf 46734814781461) (lf 1130534360702631992) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 140750642348100) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44531361898505) (lf 1135006073083625524) (lf 44531361898505) (lf 44531361898505)) (node (lf 12013854871) (lf 7822284274044454305838) (lf 12013854871) (lf 12013854871)) (node (lf 14564384981) (lf 81372987424776) (lf 14564384981) (lf 14564384981)) (lf 3482023)) (node (node (lf 14429708439) (lf 6346391609265000529936) (lf 14429708439) (lf 14429708439)) (node (lf 4362592303) (lf 1135030259721961550) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 1153040261392826382) (lf 843877) (lf 843877)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 107212048023568) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 810731501045317656) (lf 15503515783) (lf 15503515783)) (node (lf 112713566560397) (lf 13154607172) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 129755660517446) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5167521805) (lf 878297596391964716) (lf 5167521805) (lf 5167521805)) (node (lf 385041) (lf 8265105202209998159902) (lf 385041) (lf 385041)) (node (lf 119311307415701) (lf 1130537660042870852) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913337) (lf 140753998102608) (lf 7986913337) (lf 7986913337))) (node (node (lf 12013707411) (lf 1135012667535679552) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 8265105211006091182126) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 118756383326216) (lf 1810635) (lf 1810635)) (lf 3227927)) (node (node (lf 10330573028832560971784) (lf 7895981161854204739600) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1153027620231151800) (lf 1098963530357309448) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 7969822183543728963604) (lf 1990819) (lf 1990819)) (lf 3359063))) (node (node (node (lf 2617434119) (lf 774708756306296856) (lf 2617434119) (lf 2617434119)) (node (lf 127555698196616) (lf 1008889885857792024) (lf 127555698196616) (lf 127555698196616)) (node (lf 43435743043599) (lf 828752501791981604) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877742) (lf 17181638744) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891648401546) (lf 1135001675037114412) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003847) (lf 130852286480464) (lf 65426781003847) (lf 65426781003847)) (lf 208915598770236)) (node (node (lf 99516071190675) (lf 117653516173347) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548443) (lf 1008905279020580916) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 9395896332) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 19059408908) (lf 8264952072126085890064) (lf 19059408908) (lf 19059408908)) (node (lf 11953940561512599404548) (lf 972862741059141644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676901) (lf 130851950936086) (lf 15906676901) (lf 15906676901)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 6420178589958019465240) (lf 1400995) (lf 1400995)) (node (lf 14564253833) (lf 1062934733740933134) (lf 14564253833) (lf 14564253833)) (node (lf 16577781927) (lf 101166210285606) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432583) (lf 1008889885857701912) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304812884133) (lf 783713201815928862) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728595) (lf 1107976778201088038) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 140748629082150) (lf 8389566579) (lf 8389566579))) (node (node (lf 96217938911367) (lf 878307492533633076) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 8265105209906579554348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1130537662727225452) (lf 1777753) (lf 1777753)) (lf 141304157438144)) (node (node (lf 10256777031044749778950) (lf 1135030264486920288) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8389107765) (lf 8265105220901695832128) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315920) (lf 108861181181966) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375425))) (node (node (node (lf 872488965) (lf 774708755769425936) (lf 872488965) (lf 872488965)) (node (lf 1324083581831888902) (lf 8264916047727113371672) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15772246155) (lf 747682760361295894) (lf 15772246155) (lf 15772246155)) (node (lf 8389501005) (lf 135252279214136) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 86866653634590) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 8265006123018195828766) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 891820488761327684) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 1044953867785797712) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5435957261) (lf 105558351306816) (lf 5435957261) (lf 5435957261)) (node (lf 16577257623) (lf 918829986730311726) (lf 16577257623) (lf 16577257623)) (node (lf 14564384921) (lf 7969660047360073564168) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 13745439023113) (lf 7526983229984559317008) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 698134917183275016) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 7969669061156398088212) (lf 1925349) (lf 1925349)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 963849490866397200) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 7527136356769936703512) (lf 12416508041) (lf 12416508041)) (node (lf 1062970472097464516) (lf 1269840) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135037413527748780) (lf 14496235600) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5167751181) (lf 864785690951942188) (lf 5167751181) (lf 5167751181)) (node (lf 532497) (lf 7084333445201925619756) (lf 532497) (lf 532497)) (node (lf 9003002018649834406084) (lf 108862053679174) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597337) (lf 8781713156148537688168) (lf 7852597337) (lf 7852597337))) (node (node (lf 1220629) (lf 954875276826345539) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 864790089736650804) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 17180983304) (lf 1827019) (lf 1827019)) (lf 3375389)) (node (node (lf 828746454143238280) (lf 7084333429808762830864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441906360) (lf 698136016963354636) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852630117) (lf 9002902902068126203924) (lf 7852630117) (lf 7852630117)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 783715955561054232) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 9298113859841822457880) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 972867689868099620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449944145) (lf 135255500439656) (lf 7449944145) (lf 7449944145))) (node (node (lf 25840603766799) (lf 864786796906020910) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 7822284272944942678060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 135250333057104) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224653501)) (node (node (lf 117108257235077) (lf 123158389325902) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564827) (lf 9298113875234985246772) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 130851279847436) (lf 6510338135) (lf 6510338135)) (lf 3326245)) (node (node (lf 1288081174635470862) (lf 7822284257551779889168) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 15369609413) (lf 1130534357749841932) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 7969822184643240591382) (lf 1892455) (lf 1892455)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 711652309242986520) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15637979273) (lf 10403086356) (lf 15637979273) (lf 15637979273)) (node (lf 1908965) (lf 118758396592166) (lf 1908965) (lf 1908965))) (node (node (lf 1122439) (lf 1135014318682636312) (lf 1122439) (lf 1122439)) (node (lf 1062952877763674276) (lf 9297942726354516951070) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309199059) (lf 882806692436803640) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 1098979471933440056) (lf 7852433461) (lf 7852433461))) (node (node (lf 783713206245908618) (lf 954870335466537012) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416606375) (lf 7527082325669036064814) (lf 12416606375) (lf 12416606375)) (node (lf 6510288983) (lf 140753461534830) (lf 6510288983) (lf 6510288983)) (lf 3219847)) (node (node (lf 118208171548823) (lf 6641512492847125954576) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 963882476215320652) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 130851414065166) (lf 141302345490649) (lf 141302345490649)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 783705504496336912) (lf 1409392645) (lf 1409392645)) (node (lf 1433767) (lf 7527055291976643887128) (lf 1433767) (lf 1433767)) (node (lf 59928820162629) (lf 1044920335768289302) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 129755526299716) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 963857187447791646) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 7896125284738862252062) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308434414017740820) (lf 972885282054144068) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974951) (lf 1108004263508508752) (lf 974951) (lf 974951))) (node (node (lf 79724123619464) (lf 954870336271843392) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107986675349635222) (lf 9298077843139431333934) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101272217) (lf 6124994647185017716744) (lf 15101272217) (lf 15101272217)) (lf 3178765)) (node (node (lf 48929945346057) (lf 8264852992934283558928) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575583) (lf 882790748243132424) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 9932767252) (lf 1925351) (lf 1925351)) (lf 3408207))) (node (node (node (lf 1105927) (lf 1008913528579162128) (lf 1105927) (lf 1105927)) (node (lf 15637880997) (lf 8265006119719660945432) (lf 15637880997) (lf 15637880997)) (node (lf 8707854107422429315212) (lf 16846225512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 16375513168) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552835723) (lf 94568939372588) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482931) (lf 7895990184446622285868) (lf 1482931) (lf 1482931)) (node (lf 9003002017000365523092) (lf 1062958374113345606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693418338862825560)) (node (node (lf 1677893637) (lf 1008918477656555596) (lf 1677893637) (lf 1677893637)) (node (lf 12416622745) (lf 9298023803242437673012) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 81373255860236) (lf 2056403) (lf 2056403)) (lf 3490077)) (node (node (lf 972878684850667656) (lf 7895990169053459496976) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 614467) (lf 16845471756) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1153055654958497812) (lf 7852564517) (lf 7852564517)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 864774695634100248) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 6420241643651337650206) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 1098968479434702884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893009) (lf 135255768875116) (lf 893009) (lf 893009))) (node (node (lf 43432789794827) (lf 918841538044854318) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740181) (lf 918828887218683948) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 1071975468972752984) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445872513899808129212)) (node (node (lf 954846693886673028) (lf 963886874261880899) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056371) (lf 918839882334961728) (lf 2056371) (lf 2056371)) (node (lf 6376054863) (lf 8707691942095406694412) (lf 6376054863) (lf 6376054863)) (lf 3326247)) (node (node (lf 855771350710796430) (lf 918813494055895056) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670172895966150788) (lf 1130538755796418572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 140747555340310) (lf 7449927719) (lf 7449927719)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 9297870665461944008728) (lf 11611185285) (lf 11611185285)) (node (lf 127556637982856) (lf 828747553519894548) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726091) (lf 17181229094) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778629) (lf 783715955963707422) (lf 10268778629) (lf 10268778629)) (node (lf 1062952877763625100) (lf 7822230222052832739358) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309182611) (lf 972878684984377400) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461525) (lf 9076689904751377694788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9346855575561) (lf 1008905279020367907) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454265) (lf 8264952088618760306734) (lf 16577454265) (lf 16577454265)) (node (lf 53332287332377) (lf 76974940848136) (lf 53332287332377) (lf 53332287332377)) (lf 3326211)) (node (node (lf 118208171532435) (lf 7822104113566684741648) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 963886874261880910) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 1153012773601722382) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 864770297789153296) (lf 4630683653) (lf 4630683653)) (node (lf 1892519) (lf 8264925054926368129048) (lf 1892519) (lf 1892519)) (node (lf 12249124497688531386436) (lf 11141341222) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104127590573) (lf 17181474884) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957195) (lf 1134993975838007326) (lf 1140957195) (lf 1140957195)) (node (lf 3154485265) (lf 1008893184392675358) (lf 3154485265) (lf 3154485265)) (node (lf 134704470319301) (lf 1062957274601717828) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 1108013059601662032) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731932296) (lf 1008911876090257472) (lf 9731932296) (lf 9731932296)) (node (lf 35737953542169) (lf 1135002771931119662) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 91268592222216) (lf 680011) (lf 680011)) (lf 3244303)) (node (node (lf 48932092846101) (lf 7084324422609508073488) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 1044920334828765192) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 134150351650836) (lf 1990891) (lf 1990891)) (lf 3375445))) (node (node (node (lf 4764803079) (lf 734173610880778264) (lf 4764803079) (lf 4764803079)) (node (lf 127555698213028) (lf 8265060162915189489688) (lf 127555698213028) (lf 127555698213028)) (node (lf 61028331806791) (lf 16846323828) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 129756868477016) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112711552835717) (lf 954870334929666092) (lf 112711552835717) (lf 112711552835717)) (node (lf 1990835) (lf 7527082324569524437036) (lf 1990835) (lf 1990835)) (node (lf 48934106587159) (lf 118757658394704) (lf 48934106587159) (lf 48934106587159)) (lf 2056435)) (node (node (lf 3556941829) (lf 1135019269370642508) (lf 3556941829) (lf 3556941829)) (node (lf 1414164371881738282) (lf 8265060178308352278580) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 9224371956932425629850) (lf 90169349013516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 1269899) (lf 7527082309176361648144) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 882790748511567884) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 10066984982) (lf 15638241477) (lf 15638241477)) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 918817891968114712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 774706002561171486) (lf 3020201997) (lf 3020201997)) (node (lf 6510223439) (lf 891803996086911014) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 17181818990) (lf 16577896691) (lf 16577896691))) (node (node (lf 81604190059559036492267526) (lf 963865983540813870) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702859493557) (lf 9298077842039919706156) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164807) (lf 1071984265065775208) (lf 135804116164807) (lf 135804116164807)) (lf 210014103650366)) (node (node (lf 954862087250813060) (lf 1135023665269669972) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227824150015983770) (lf 9298077853035035983936) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6375989279) (lf 8560262104693537964044) (lf 6375989279) (lf 6375989279)) (lf 3326259)) (node (node (lf 8191210140077751713934) (lf 963849490866487312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736546106338197510) (lf 16845488142) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 108862657576996) (lf 16040927463) (lf 16040927463)) (lf 3449251))))) (node (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 417827) (lf 9298122862643030704144) (lf 417827) (lf 417827)) (node (lf 15637995717) (lf 891797947900542990) (lf 15637995717) (lf 15637995717)) (node (lf 16040911047) (lf 134151425392676) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188963496369373188) (lf 954846689523949592) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739125925) (lf 6641611579735509680158) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448785) (lf 1062940781927301158) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 972868784883367974) (lf 16309182643) (lf 16309182643))) (node (node (lf 96216999387271) (lf 1135014320159031342) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 7896161321232462676012) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 1130538761970434152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304157438144)) (node (node (lf 47830433718279) (lf 1135024762163740739) (lf 47830433718279) (lf 47830433718279)) (node (lf 8389140541) (lf 7896161332227578953792) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 90169483231246) (lf 1843297) (lf 1843297)) (lf 3506491))) (node (node (node (lf 1597587) (lf 711647910458277904) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 774702704026288152) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302231115) (lf 1130531059751780372) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 129754720993336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1253513) (lf 878307491057238046) (lf 1253513) (lf 1253513)) (node (lf 61026049810447) (lf 864777995108745246) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327403610181) (lf 1130537659237564472) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980596) (lf 972886377069412422) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5435957263) (lf 1135014320561684532) (lf 5435957263) (lf 5435957263)) (node (lf 16577355943) (lf 7896071250339426730030) (lf 16577355943) (lf 16577355943)) (node (lf 119311441764505) (lf 6124985639985762959368) (lf 119311441764505) (lf 119311441764505)) (lf 3514795)) (node (node (lf 14429642887) (lf 6420178585559972954128) (lf 14429642887) (lf 14429642887)) (node (lf 4362592287) (lf 8265105231896812109908) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 1153052356020912142) (lf 827427) (lf 827427)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 954842291477438480) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 7896017195049270280216) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871693) (lf 16845930564) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 130855172161606) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 42334217707533) (lf 810742494416699427) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362444817) (lf 9298122870339612098590) (lf 4362444817) (lf 4362444817)) (node (lf 134704738771093) (lf 1107993270875504708) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986815065) (lf 8707908156658962727000) (lf 7986815065) (lf 7986815065))) (node (node (lf 14161191059) (lf 1135014321366990912) (lf 14161191059) (lf 14161191059)) (node (lf 1515701) (lf 9298122879135705120814) (lf 1515701) (lf 1515701)) (node (lf 2056413) (lf 129751499767816) (lf 2056413) (lf 2056413)) (lf 3277079)) (node (node (lf 84122774184073) (lf 8264916043329066860560) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151800) (lf 1130538755527983112) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 8781478922788425629716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408215))) (node (node (node (lf 4764917767) (lf 774702703288090648) (lf 4764917767) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 1134990677303214104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197556239) (lf 882795697320525860) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449976937) (lf 129757942218856) (lf 7449976937) (lf 7449976937))) (node (node (lf 918828891447050372) (lf 1135014320024813612) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 9297969755648862617644) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 138004682096720) (lf 47834326425623) (lf 47834326425623)) (lf 1711436585663037500)) (node (node (lf 117108257235091) (lf 117653516173379) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056381) (lf 1135006070466002996) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 118756651761676) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 156134677839884) (lf 9297969740255699828752) (lf 156134677839884) (lf 156134677839884)) (node (lf 11953940565910645915652) (lf 1044920335097200652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 135249997512726) (lf 16443547845) (lf 16443547845)) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 6641539518842936737816) (lf 1466531) (lf 1466531)) (node (lf 15637995657) (lf 1071941932995690510) (lf 15637995657) (lf 15637995657)) (node (lf 15503777959) (lf 107763280150566) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907719) (lf 1008913529116033048) (lf 9731907719) (lf 9731907719)) (node (lf 130303739076749) (lf 7822203200455068467230) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1130538757541249062) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 1153052357631524902) (lf 8389566565) (lf 8389566565))) (node (node (lf 6420178585566483398790) (lf 918841538447507508) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002839869819446395028) (lf 9298122878036193493036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 1099009161364930670) (lf 53332287348821) (lf 53332287348821)) (lf 3162371)) (node (node (lf 10268893331) (lf 5829855753602429288464) (lf 10268893331) (lf 10268893331)) (node (lf 499757) (lf 9298122889031309770816) (lf 499757) (lf 499757)) (node (lf 193520556818520) (lf 9530114062) (lf 193520556818520) (lf 193520556818520)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 774698305241579536) (lf 1409359877) (lf 1409359877)) (node (lf 1324114368627269666) (lf 9297933715856727310360) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1053954476615417994) (lf 882790749182656534) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389500973) (lf 17181376568) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 107212987547678) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 9298023791147809767454) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308436063486623812) (lf 1130512371275055172) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1135041811574325428) (lf 1062968266563715152) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5435957257) (lf 107215269249088) (lf 5435957257) (lf 5435957257)) (node (lf 855785096216887446) (lf 7822338317239982850094) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15101272277) (lf 9002677715489687502856) (lf 15101272277) (lf 15101272277)) (lf 3227913)) (node (node (lf 31337759301653) (lf 711647911196475408) (lf 31337759301653) (lf 31337759301653)) (node (lf 516127) (lf 10402988040) (lf 516127) (lf 516127)) (node (lf 1990885) (lf 90169885884436) (lf 1990885) (lf 1990885)) (lf 3490125))) (node (node (node (lf 11074183301) (lf 963877532305375248) (lf 11074183301) (lf 11074183301)) (node (lf 15637880999) (lf 864774696573861912) (lf 15637880999) (lf 15637880999)) (node (lf 990904631520952460) (lf 2056272) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 15570108496) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 878307491996762156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369129474180087824) (lf 7527055302971760164908) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 8117540287063797563540) (lf 138001997496390) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597305) (lf 1153052362060709992) (lf 7852597305) (lf 7852597305))) (node (node (lf 1677893651) (lf 954875284275494988) (lf 1677893651) (lf 1677893651)) (node (lf 1515673) (lf 7822284277342989189172) (lf 1515673) (lf 1515673)) (node (lf 2056415) (lf 7305658325498614562824) (lf 2056415) (lf 2056415)) (lf 3391773)) (node (node (lf 972861642219094152) (lf 7527055287578597376016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1597507) (lf 698139315498287116) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1044916484390387732) (lf 7315693637) (lf 7315693637)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 878297595049787416) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 8265105198911463276568) (lf 11745452171) (lf 11745452171)) (node (lf 100948774286038799349235726) (lf 1044925283906158628) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 909417) (lf 17181769832) (lf 909417) (lf 909417))) (node (node (lf 43432789811215) (lf 864786790463569966) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337364) (lf 7896071249239915102252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 138005219033168) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 139104664527037)) (node (node (lf 117110136316053) (lf 138549404860494) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056383) (lf 8265105214304626065460) (lf 2056383) (lf 2056383)) (node (lf 6510338127) (lf 134149814779916) (lf 6510338127) (lf 6510338127)) (lf 3162407)) (node (node (lf 10551960982613777367054) (lf 7896071233846752313360) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13758931077) (lf 1098963530625744908) (lf 13758931077) (lf 13758931077)) (node (lf 7047274567) (lf 891795194960723990) (lf 7047274567) (lf 7047274567)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 7822131139562495524888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638143113) (lf 16845537300) (lf 15638143113) (lf 15638143113)) (node (lf 7449976939) (lf 129753513033766) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432581) (lf 774708756708950046) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062944631225090188) (lf 7084360459103108497438) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 891813891691561016) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 1107986671322398776) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 783713206245908614) (lf 963869287243235380) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416606359) (lf 810743595673223214) (lf 12416606359) (lf 12416606359)) (node (lf 53332287348761) (lf 1130538762775740532) (lf 53332287348761) (lf 53332287348761)) (lf 3227907)) (node (node (lf 10268893319) (lf 7084234350616960499728) (lf 10268893319) (lf 10268893319)) (node (lf 12953559213) (lf 1135019264605536332) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 135249460641806) (lf 141302345474265) (lf 141302345474265)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 878297594512916496) (lf 2483134469) (lf 2483134469)) (node (lf 11745419399) (lf 783709903281045528) (lf 11745419399) (lf 11745419399)) (node (lf 44535388872717) (lf 1130531059885998102) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 130855037943876) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624500363) (lf 1008893184392585246) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 9298077834343338311710) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308436063486509076) (lf 1130522266879852612) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974935) (lf 1062977062656868432) (lf 974935) (lf 974935))) (node (node (lf 79724123619464) (lf 963875879145463872) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974287171734) (lf 954858784151945262) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1008925627905638552) (lf 6789077433839769534472) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195149)) (node (node (lf 48932092846103) (lf 9297870661063897497616) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564847) (lf 1130512367248523272) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 118757188632596) (lf 1990887) (lf 1990887)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 1134996725959720976) (lf 1006706695) (lf 1006706695)) (node (lf 15637717129) (lf 9298023787849274884120) (lf 15637717129) (lf 15637717129)) (node (lf 1062970472097415308) (lf 15838961772) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927759) (lf 16509747280) (lf 7449927759) (lf 7449927759))) (node (node (lf 95117487743109) (lf 94563235029036) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 8264925065921484406828) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 1071965573368102982) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1693418338862694456)) (node (node (lf 3556974613) (lf 1008918479804039244) (lf 3556974613) (lf 3556974613)) (node (lf 12953526425) (lf 918833285265195060) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 7231790286609372577804) (lf 1728667) (lf 1728667)) (lf 3522845)) (node (node (lf 972878684850651272) (lf 8264925050528321617936) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 680003) (lf 738675560435449868) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1153056754470141972) (lf 6778560549) (lf 6778560549)) (lf 3539291))) (node (node (node (lf 11208417415) (lf 864780748853870616) (lf 11208417415) (lf 11208417415)) (node (lf 3020251149) (lf 6641602572536254922782) (lf 3020251149) (lf 3020251149)) (node (lf 53331750412365) (lf 140748495478820) (lf 53331750412365) (lf 53331750412365)) (node (lf 860241) (lf 17181802604) (lf 860241) (lf 860241))) (node (node (lf 25840603750407) (lf 95668451000366) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322573477) (lf 7822338316140471222316) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748119) (lf 1130538760896692312) (lf 119311441748119) (lf 119311441748119)) (lf 9335178535360133824700)) (node (node (lf 954862087250813074) (lf 963886881576763476) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1400987) (lf 7822338327135587500096) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 1153029266142167052) (lf 778327) (lf 778327)) (lf 3244331)) (node (node (lf 999886538786652302) (lf 7822338300747308433424) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 698139315632504846) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1153040261929697302) (lf 7986798663) (lf 7986798663)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 98966985793588) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 6420241640352802766872) (lf 15369347237) (lf 15369347237)) (node (lf 1044953874094915720) (lf 882790749048438804) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906726059) (lf 108863999754296) (lf 15906726059) (lf 15906726059))) (node (node (lf 1122437) (lf 878297595452440606) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 7896017198347805163550) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 1130522266074546232) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 972885277557784644) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140973581) (lf 1008905283517022260) (lf 1140973581) (lf 1140973581)) (node (lf 12416508055) (lf 9297969756748374245422) (lf 12416508055) (lf 12416508055)) (node (lf 5973385241) (lf 9076428662987640897544) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 14429642899) (lf 7895891089861657165840) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 1135023662652096590) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668572) (lf 891790796914212878) (lf 140752589668572) (lf 140752589668572)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 4630814725) (lf 4630814725)) (node (lf 15503515783) (lf 9297942723055982067736) (lf 15503515783) (lf 15503515783)) (node (lf 12248998395249496195084) (lf 16845684774) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307497500845) (lf 13288210502) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3020005387) (lf 1135014319085289502) (lf 3020005387) (lf 3020005387)) (node (lf 385069) (lf 1134993975838097438) (lf 385069) (lf 385069)) (node (lf 134704470319253) (lf 1130533261996294212) (lf 134704470319253) (lf 134704470319253)) (node (lf 135805928259798) (lf 1071986461069115472) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1543675923) (lf 1008913531800387648) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 7896161322331974303790) (lf 4362543157) (lf 4362543157)) (node (lf 190221820510282) (lf 101164197019656) (lf 190221820510282) (lf 190221820510282)) (lf 3260687)) (node (node (lf 48932092846089) (lf 7527046280379342618640) (lf 48932092846089) (lf 48932092846089)) (node (lf 1441187619047702584) (lf 1130531058946473992) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 135249863294996) (lf 1925315) (lf 1925315)) (lf 3391829))) (node (node (node (lf 1543626759) (lf 711652308504789016) (lf 1543626759) (lf 1543626759)) (node (lf 127554490237064) (lf 9298077831044803428376) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535523106831) (lf 2097307) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407344877742) (lf 130856380121176) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 774698310208405636) (lf 963864889196724268) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 810742496161595436) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 127553751547984) (lf 65426915254343) (lf 65426915254343)) (lf 2056427)) (node (node (lf 5704425477) (lf 116559171977294) (lf 5704425477) (lf 5704425477)) (node (lf 1564861) (lf 9298077846437966217268) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 91268860657676) (lf 15101305045) (lf 15101305045)) (lf 3473695)) (node (node (lf 156134677839884) (lf 810727102998806544) (lf 156134677839884) (lf 156134677839884)) (node (lf 1728707) (lf 1130511268005314572) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 118757322850326) (lf 15638241445) (lf 15638241445)) (lf 3473761))) (node (node (node (lf 1122313) (lf 918841536568459288) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 7822194193255813709854) (lf 7315234853) (lf 7315234853)) (node (lf 53331750412305) (lf 1130512369261789222) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 135256305746036) (lf 16443662547) (lf 16443662547))) (node (node (lf 81605370723237347941498886) (lf 1008901980485607470) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973625493) (lf 954857684640317484) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 1130534363923857512) (lf 135804653068487) (lf 135804653068487)) (lf 1720439936224313406)) (node (node (lf 1237015) (lf 1135023667417153620) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 954868679756595264) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 8707836057283482812428) (lf 778271) (lf 778271)) (lf 3391797)) (node (node (lf 1335331) (lf 1008885487811280912) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 738675560569667598) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 11006509092) (lf 16577798375) (lf 16577798375)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p33675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7e3cf81b30ffe1cac04350558fb21dca829c54d089941461518230a09f19142de86a48a170f442e984a707cd1426284854b0a154136293904b8926141a824c67d0bce171a823c5f709d60ffa398c087066f1f643984335866a0da419b50418406410239ec7f50e79411600681a8a087080c1188ff5010d41062f8806504650c4e3f68746861f0c4c1b0830ea07f1bec81eceef03d540ee2af90398b02166a81bc1950b0a141a81ad03516aa0e4456d5035870e0e041c18ae6a06740cc6d981bb1c4540ce0dc81bf1b6d40c67408e0b05d63702817c14302e51abe2af86a98a5e166a326c6af0b5e1aa2324c64d0b5a1922816c6930d2a2e2a815c7050b4140a62f58228a04f186c32e5025815a037a759c67d0d4d3ab633e85e70d4d3a562b187049d270edc1974e91828606a2366ceb11d5a199c75742838d9a3aec75686d11d250856100803705060852366c6cd1d661b3c74846cd8da61b3474a5023815a043a810c0ad01c5407e36d8706a03b19043814f2583b23c942ae501b87663e4a2d1c3d90abe15841fa45a18b4615042d0478986ba1e543c45019852a0a7413580e0a02f1afc1968504a02b160c2cd5013815a0382808c1dd01c1403e24a8688a01b02b408842f585ea05ca805c20d04d600a27f6c05d1fd94026773835702e5401e1d983c2a00b17ec1fec3d307f9400e303865aa00314a43854fff87a601a41ff4ffd85aa0df27fdc36506ee0a4a7fcc20b0c12171a7fbc2331feb3c3439544f7829213dc24f4ff3853e198268fc12d025e347a7f8cff113ce1a444f04ff18d261a545014fef810a1d9e3b38fe790021cb23bcc7f50ef11dbe3b78fe701091ee67eb87b89fdb0f4c1fe8feb810a3fa63cf8fe78ffe1caa408c81110261ef27f2c019003e04427f1c6c119dd3f8613482ae9fbf12bc7eec8090f831ff43e04fdb8b8e1b74341855c8edf080c3b78232900b08047b782188e4320143908fd98fba163a3fdc8090dae1c8e39187fa87cb0f441f24d57806e00fc6ab4fd78ffe1e7a7eac5490ab6113a7e9c20104293f46157865e846f08dc32f4fcd8dba3f327e7c3d10b920f927e6c67f0ab93f2e13480b3021d3f267e4812d023e363a7e4cd53024e35927e3c6a10de53f160a181749f87109c21f40e9832a16140fe40e581ca003c0744f1187723c427e0c56507d6113a7dfc3ab01f607b234ec69d0d2e171a7dec6b70df13eee1c886330dc93ee63f087e30f2107e60ec81f88e2b13c47b8875c8957163c25581e28deb15a437a43cd88fa1944761417d8db61bcc37a867d0bc2171a0bbc177002205f21e5c3cd06be0f2a389c00b0e2a1c4a202c07908093ede2c88fb58dfa1d2e77687da8a071ff43a5440587b6140c30584049f67172c10a4fb1898e14da264c4bd099215727d7c2dd06f93eb62b284529d7b0b541984e979d7a3a4474986c71d2d3af67d68ead0d963af27d6c6d30d923ad27d5c01f03513ea61ce839f04513e9e1ec820900a600a27d2c4930ab93e8e134829298233044607855c8f371f643cd4f7390021d9a3b6c14302f3013c18381788e3f1c7c3b640b983ba02e23accf730eb13e8610e80288e531d8c2c887290fc93e5e7cb87589f3f193c15a475f8e4a1d7a785c5e50c8d1ede78587b69f3b186c32d4f9b9f0a200a7ccc56f08de16443d9c7b31f2f204c3ed416d82ce05b40144f958b7a1a9a7c9c26905693e462b284ce9f1f182c7c6c3db08093e2e7ba85909f130f6c30784048e731fd439c4f8787320f227c2c8130f651d063f687409f0719f43524f818ac2113a7bfc563073a3df636d86f49ef720043cc4f798fb61f1640987c49eef1d3c3ee47258e4a1eda7bacefd0fb93dce40988028f971f8c3e54f718e461f227b7c79b0fb21daa7b6c56908a93dae1cb8f369ed31e043fe87509ecf09a47934f6583b207740884f638c3619127b0c6050cb53d7e13482b09ebb16dc2de865a9eb716ac2d6865a9eb30b441764f578af63c127aac72710193d4e0f286e5017618a479b4f5182e20fcc26b47f18e4a1fc278dc38f1e353d3e37d8f4d9dda200a7a5c8151e933bf47964f478af6194437c4f45872e0f0a796c38b1e593d0e1ab83c29dcb0d4c7724f4186723cfe1b882b89e7b0834107837c9e7715ec79cc3a90ca23cd679a83be9e6f09a414c4f358eaa1bf2799c42b0ab93cc636d839f0c821bda797c6c30d82396a796c6930dc53cae78a83be9e531e3c3a7c8070e9d3c9e10d839b05253c960a481f88eff201c3bf4f2387ba0f7c2ae4f218a22123c2594f1f891e13c278ec1e30dc6053434584d09e3718bc3724f1985aa3c5e134839b06f93c5677e878e9e270d3c0ea4f1183b2064c0fc4f0f8eca3c363ff876e8fcf03ec779466381da194c6ca46618cc216d4331411781de3bca08ac115002e045a3c9c7290f251c4638887e70b513c2e3f988189e13194c783c57f0df93c1632886fc9e070ecc3824f01828600a20fdc1d903f53bfe24984d084c308841304efd900e201277dc06b02213be60f68ef78f1a3bd640987589de715f432883af0dfa3bc60f68eef90361d863f187609ddb204c4084eeb87863ba61b083309dcf0d44772c39507853b8e1cd82948eab2044409878c8e4f1c9c3aa4ee19af219ac6bd4edf88fa3b762b785909db70e140f14ed98ae60e9c0f54ed7814e075a76ac4290899) (ReplayFast.packedGroup 6 0x266c4c980fb131d452e02b8123010145260dc90fd0ece00028a3d0dd0e553c060388f00a28b04bc00051438bf608c2848c6ab0d4a0b5484851418f7a12d289fd0ff02523fba89ec337000105e62638178a27700c40948fef224944e60948000a1a7434c396513785fe05da85ac4ad2169415626c90548f0f1c943c35135805e4392899c2e5042544c63b98337010944be2ea82eb010244b63b38216a25716140fd512984ea04ec0725127803205ca280c5011f1944962e590fea24717ac02983f4a2430ec4772511f8f1e0efa88ec033010d446e0a3849ea23316f42d686aaa11f00b402b908ea22f175c87250218bae0f947e9843104ea408288ac3e707ca123c889c4410f5a1e1a828c5f520a1444613e80cea21f17d43f0510985ce4422886c4312217175c1f251098baa085a80bc5d7202d441e2f9802d025611747f651058852189a881c2d5066544060428ff504613fa602b907b1fd2020a39ac70f0e6a033a83ac06b026202b483a50ff806e09f47e950fd807a43ee1728216a1f3019411950f78f821eea87ac39b1e6d43ce06d8450a1e305bc77f41918322052a877c3b31dcd43b626790eb8a96166a874c03f0bae439417290e78f3a1c7c10b50e589520f9a871c5d71fa643867b783e6a1bf0e5c1e1836b0531115e19d81d088a311442a28456a1bb3c3481450db8bf601a4151845d0ee9430e01e90c2a0eb17ec0348f0d20ea08c2260c3b90665127624e8685029512ee26084baa117019c84550d989ca435e2c7877b0fb941e6031907b054a41e286ac2d50611434e7bd83e4a1a309c42e350cf872a0c2a866c6b714c5432e26583f4a1930a944e850c78b6a190a862c0af04e5430e25483e2a183178c1fa50bf8f0a1d3285ec6071f193d462af84ce80c301847a850bb8c361f6285cc169029542de33e909aa16b174c1f35055846641541ff50b386be0ce284bd09701fd42c62ff9060a15f277c19f89eaa1330b6c0a550978e7a1c5a844c4cf0aa6113a839c54d0b3541763b1853ea09302ac3895047885602e2635cc6918d615727a0c3b71e81410e1b88338a02f10dc1f24fc780c242227e1c5f104613ef682a90289f6709dc17087768eeb1dd47df4f51a15617ec150877490273d7484d4807877220062c181fa8fff17f47ce47758f4e1dd411847fd8e82002a3facf23212d1fce30690168fd7016c82147e983b2426226bc06909ad1f8e02b90888fc3016c82e47d987b241223ebc06920e51f561e9904685eb051417a420184023eca3e9c6db1f8d1f462bb8fbc8f9f11dc7e147958aca3d4210cc2010431084e1008212842f080410b43e387a20f8a1f4c3d107d108b6101822c87ff0f4c1ff4231840608c2117c203045d0fee1e983fa8ec71e543b147578f2a1d5a3bec7e30ef91ebe3f187e08f171f8c3d747198f161c6238ec78b0e391cce3c587328e371f6438d47a58fb21e923d6c7f30f591e063fe87808ef7201c3bd4777900e1dda3d5c8070f551e16409878484cf1fd413342d390020b4a39bc8010e6d1c3e3ff870e8b531fac2d447cd8fd216a229fc7d70a7d1eee3e8853e8f0f1f4c29f47858f9a14fa3bec7d50a7d1dee3e7853e89231eec248435d8f0e0d723bbc78506b90b4e3bd82d28e331df416942678eee099a005c71900151c5e38b800a8e1f1c3c005471b8e36002a38ec71d0015413e37485e1209d42b62de8644a15717ec034845f07f941ee031907aa0bf148c81d502980d2417a807c2092051401636e900e842b174410a44f787be13da7dfc0692009355e01d8d5681d3076407446f58db61bd27d4c57d1f7d3d161d98f449e6308247d4414b83b6052a344c6dd0d1109ce1068272885f0f742174229841208a21fac3d907e9189e36f86268de71b6c37946f18db61bc224fc3df093d07de0ec81f683fb07640fe41f583b207d237bc6db0ded1fb61c986e28e8f15a4798429d86e20dac1984297852e0d8c14e473f829a07420c6c18d01fa1d1c3f6873ea15301bc7c650a7803e037a852c61b0c85428e1db8f188eeb1e2c3ba50a18856114a84fc31506f942762e285bb0d7d426e30286be9f6f15c47db5099877207d23dfc8070f7d422e1e9908aa12f3f342ae8149093d425603d8f8887cf0f441f34233840608ca849c2030be208ca848c39d06f9423e08e8084a0d31784834508d805e06ec043508b89c20ffa828c20320a11f2629f87c90ffa1f42844c5f120b9421e03a8f8ca10b04a404250838c1a1afa840c61b0dd2190a27fcff5010113f627f84fc897712ec2ae507f8aca134239dc7ff0e751e0e409878306b941f61018123054200047fa822ca0bb080c82e44d789c2135a044c5d9011141ee2f9846b07f9135e1e985fb20f5134e269854309ad415e0349056a0f7417c82a83fea0f303fc3d1c73d0f4541961d8832f06c20f0a82bd05720aa419283bc31706f941d614f8112a0e70f4c823905f20ab41543d25071889211142ae44fd89fa1572837c05d20ad418e340837c86571ba43824327864e0cac1be408b8406016c83140898c36191a000c0890002022a836c3d100660f9a835c5fd0cbd41a633e86e90d493f9e3a7875a8f333f9c3cc50678066142a832c20320c717e411950618cfa1afa82fc2030bf608ca7fbc20303663fdc044505d854208c282dc2350cc1416614f8118a0af0f4c2fb84df07fd)) (q (ReplayFast.packedGroup 6 0x89414948f580ba23160df80868007000c62b489b86ca0dcc57b816111ea2b741aa8308819f02ac08f80ce80070d941bb82991136000c5d788c5008e31142a4855b008e1154140843b013226fc0968c4c918b156c2a48bad008e01140218455249619cc5f39253082e2f3c5ee85490aae2f9426784a915ed000e0018bd28ed301740ee81d902320ab45ec87398bf64402001c003010319cc6294003913600ac04085d1249e00ac2e890ff0ed21ce40948281227e000c067843924a6101c666408182520a0444d802b06ca0ddc14c855b03b615240ee88c5181a3e9c027822104aa11549298add19c2306c60f8c1d00b6173c1a090d3010133862a4855702c2055c57b8a250a66133a65ec3e5190f1e640424c0d8cea37fa462c8c504963034638c1dd03b20ab408c4c0d82520a0403f836506ee0a642ad854908a604dc6ff8439137d2fa62b9921a9783046460848f582b22892462c66b18b1226e0ed81dd24b623141048fa70052226c47a828118e123d62a4855b08aa0ddc1b68be91a122f041588c870546033447a4bc1849619bc67c489b98ae0d941bb82990a92156c0ee81db118a3e9c22a82090052084492d836d249a0ac444d48c5a4b60d941bb829903b60db40ee925d2496495446282b1041600a45e08c0d18e319ac5f54c0d87b210ec6224bc187b22fa465e843719c1231692581db03ba076446292631136342463882a3054a00dc6438c0d0416043c014811b24a22f0467c489b918a07740ec811903b60774930820b00520f6444d5263918a07740ec8beb054a04645e6524ba4c6492c5f4525da4b60d941bb82990ab6076c1b6854903ba11541ec802904160ac492f9261118a498c92e8be8a4c709f41408c70a4c3498415282a1191149862ad85510a92155c60082a31821497e0ee81d9023149765ec8bcd17ae0a8413f88c4a20307740ec81191eca0a7c08d9100a4b7076c0ee9259005233562dc8cd4a4b316ec2e0865aa4af0e9c1df525583b6077446888d30051494e9298439086a2f72929cbe3087632c244dc1d911b2234c44d80fb180a10ec5e64cd58b7e196a5e0c3d9197a175c01c83db19aa09449278bc0a4a320c41ed8cd504021dac052833717820174042524f80ba44fa926c3d9249a0a04469843b18ce092c3398cb8a49b2f5c125867317cd23160ed81dd118a230c014524b84fe2f5a8a5c1dd03b200048a5811b02222f323e9c567073a1f4a924c0cd03c9491e11a834f04c549160b7835503a5490e1ef83db0a09490636f86210ab948fe106820b055d068e0ce81a3005148f62b8877aa477124c29284cea47308f412f520d860e483291bc3d907ba113291ac6990d3e171a919c3b90b0a06940fc52318b6e16ac355522f8846106c916c6011f1948ae1dc819303e907de2c2819503ed48a62c2819503f1489e1dc81a103e9489690b8f770b1d488e23f856f2443485c7bb8590a43f3e5c2c9521d8aa61534283521b83da48667cb858ea42f0e3c06181e4a42b08d4159521381d604e2908c61d085d023e047813aa41f123c28984b283df0ebc0f7520d8bd208a215bc34f0476096a159c2b706d60aca8e3c579238d482e11a8334a4131ac41985207876e481611a9203853a0ac2900c5df045147fe35b84f0a3fb1f1c77e9172a3f7205c37d51f98d6e123c213916d0df547de2c0852b0b35479e2b191e6a3eb126c0a551f387663d0a8f8c3990e020f1a8f7c39923db1c041e451eb8562204c1984f07875e3c1a784c3ab1e11467e0a6919ea3d30ecc77251e78e023df2341c683093d47961ca91688ff71adc3fd87eca3c71b5c39186fa83df3bbc0f74f9f81d63e7a8b1c55f22c5478611a82b0a3bf181432e51dd86b60bba8edc427088113c6247851109e147661208e92a3af0ea48d6c5772359475635b91d387521bea8e8c3b11e85473e4079172a39b458427851cb86960f0a408c48f0a221adc25988110df547262bc8eed238f0ebc8d64f4f8af20ebc35b8f4f22e547162b0859aa37b035c8de51c39dda3c162be83af1e09470610d8308a37f194c37e51bd81a200a28ddc21b04b546e616a830ca0e7036c3209072a36f153422951b58d6205fc19a478b8f1610f28d9c0db027946c6213865108e146be24b814a8f871d5c3e151ad8d6e1bea8d5c8031e5946a61c986290dc9469e10d91a50dd20a528d2c21b0615468e1cb9168a343124c282519f8d160c328cec5810a5616728cdc42708e141ce8398452a33318b48cbc3930dc946560b7830ca32701cc014519180d604628c7c80d231b1ebc2c5518b8b063c428c4c39922d1459e1dd9166a30f14542c95185875e3bc437d51838f6e11b28c0c57b084e45e28bfc0bb0c520a628bec6590df945ee0ab81e2a2f31bf43db8470a2ef05340f151758d221b8a29dc53b088145ce34887eca2e33d34371516f8dae1c8e39188168dff123c37f916d8efa206a8b5c7c1095d45a61d983c8a2c716048b15167821220028b2c3570795458e291859ca2c31f2c40d478b8f1620328afc38d1e5a055c406872703c54576217855ca2b7202c3d68440a2b31d3c3a4515784da190a8aac5e10d4e16f4321515387623b9a6f5c17f1a9f1ac41994d39846a0aba1e3c3b1069a0f1a69acdeb1a7201a40338d349a7337ac6a780651a7137ae02c805b00ba37aa8a8c5d721fd453e0e38e90a29b) (ReplayFast.packedGroup 6 0xac46408119054604dc604846b13a1142e0678bb902e2333402e872f21022f8c87f850b03b6077410587131bfe093c64c873900520f649288cb08e73017413e8085227e1cb42eb8f73196244cc9364713a1fe05c4125850a8b4f000c30d90ff02e2142c2fe865f019e2ee4666805d0e5e0ddc1b685a7055e1ce464045a7800643fc0b8850b06ee0d942d3824b0525169e04487131fa90b3e2fd8fec819f033c167872f08f2169a397c1db03ba49347d392628b4f0b3c0b885a717c242040018fed0bda17cc7ce8bea8b4f43fc0b8850b019e10dc2d380030ce21ffc66045a7859e00b484080cf086243fc0b8850b00060ddc0ed836503ba3e9c14980890ce231cc66b805d1fda169489f42cf819e10c487f81710a16000c1bb81db06ca07745d68437176a3e9c14980891785033e00190ff02e2142c06787ff1785084e1aa825a819f420487f81710a16033c5f0805d03b607741098bd71f4e498c5ee80850e5a3dec1f286710b4a2fac7f6845f0ed22f32109c05d00060ddc1b2821100620a4c042872d0e563dec7eb910b17ba19c45f580890e262f6485585fb22022f32067d0ff02e2142c001855b06ee0d942a4802d019e08447b782930426113c6568089220e3302109c5a7019e0d941bb8211052642040b882cf137e495409b805107e22bdc44d821318450b3e1ec836506ee0844149908103b607741f78029027a20b2109c02d03ba076402e913f010a16943968f73042604648808161046a306a067d0ff02e2142c001855b06ee0d942a885490aae033c1498c6b00ba00b48409107010a31cc39580891fae3f543898bb2819f169c0169081000643fc0b8850b0ab6076c2a481dd1f4e113c5dd824b04aa31f464b805b010a1cb4395872f0e6e3c343bc80cf20a20b3a5ddc02d210201747f5805d0ab615240ee81db1f4e113c2d3802d210243fc0b8850b00062eec04291070e5a1cbc39b8779019e0b3e125820903b607745de861b0bfa022432f821d04360a7c014890f067e0b3a5ddc02d17752ef62ad83770aa20db42a4855703ba07641588bc097770174125825518f242ac2fd910118052ece02e8bc48b4f2ecc3958fd70e5a09f413a802d000643fc0b8850b17762ef488385a718e602247ea8713178b318c85585fb22022ffa389c3d903b607741058ff88b4f441c1e98f7b04ea00b42ad81db0a9207747d3844f011233041f285a70ba6343c906871318512ef67bd827d04ea076c0ee8c691f4e32b41e883e50b4e174c66c920d18461c4e05f8712977743fc0b88bbb0a152ece13e90ff02e2142c5d98bbb80ba016c63e824b18d12ece01690810109142e0ed81dd17ce142c13e8bb28e273dec389815307c5142e5f38bbd19be334c84081db03ba142c5d9cc6f1f4e1072285c50b00ba00b40ee81d9220e021489f8cfd0e5a169439b80cf1816440408c82ad1909142e02e802d03b6077421b8cb91f4e31bc89f85a508f23fb20b8d0ff18a6320c001837706ca17640b8861b04960a4c32384071fa905c664185510aae101c0b8831f08160c84283922e82e305c467886711a2905c65d9840b0ab61524203844f03ba076c1ed8c83041600a401580030aae2eec5ed8bdd17ca34243968f7b0a162fbc3748c0d22aa05c42674bbb9766102c2038c83177632c464c8cdd1a121cb47b99151049637fa5ddcbb30816101c0ee81db07b6320c1058029177619c46604bbb977619c467a4bbb886e00ac3388ca31a121cb47bd9017218631cc0278c289767102c2ad8549080e113c0018c8306ee0d945d98bbb17921b445e2824b0dd20a4c3244c83a1a6000c2ec83db0ab6076c2a481dd1906186c93582091f4e00a4227821d0c8d49ae00190d31906186c2ec855b06ee0d942a48293080e499e22786469907320c5dc8bc38ce22f0a641d08121a6000c2ec83db0ab60ddc0ed83650a9207746418bd900b6499c2279263010a1cac786905124d62faa937c0851fea4142936c051184913fe02d84ff20a1320e84090d3000617641ed855b06ee076c1b2854903ba499c2278c8324d7186c323829304123e82641c02d07b6076c0ee9269041200a40278c8300b60214396872b1ef63c348288ce5198230a421b90c3081633d2641d26903ba076c1ed82090052013c6408c7b183610dc935872d1ef6430c641526b800206ec641c40b190549a60169269190231ec6318f6fa2a23dbc80b5269805a016c042872d0e563dcc786905118e645446605267880e434e87f81db03ba2f9c5de8cdf190a434c65c8fa704bd434e02d8129005a10dc042872d0e563dec78683e50b4a1f8411890d3181549965ec8c8918fa41e4600525f8562497a931c02d00662f7292dd25b05860afc4de4f959f2a191292ec9d123873b7c8e187daa4b726e416489cca4a717cc7f652518bae44fa927c7651e1a08ba3cdc76b0f360f92926c031005a2f5a906c04f241941be02e8feb20dd492e3378c58a29719bc66b50ff8cee3132869c29f24bd13e627c8c2ea10304bc0948be2a0f302ac08f846b20f141a63028f9c9ff30fbc0144d118c0e3e72646cd110c1218146464d119a2218346444d1b80ba0ffa684c033037e44e48a54cf999f23e746874cf98bc233e468890811a3533e62f0867d20d234546488ce18c363fe260ec3d907b6107a27cc1db03b213e40d44c0d8dd20ddc1b2904f0c9a))) (q (q (ReplayFast.packedGroup 6 0x102c3f1812f049e1dba3f1c07d001a000c0258c3d0816013401587e317a22fe40dd80010e5a3dec7b98c0b192a445c6324c0b801a000c026804900960d941b983090aae1524267802b18ae302c63390b5218631d42188c770dd24552605cc5717c644cc88482751986413c6654bf9996a31b464e8bf38bae45225f1c5d721f92f660b0815913292f462ab800d0aa20c7c19085071f111f8e0068003009230523b7ccb1184a37fc64c90e919b913e60dd8cb5035606b427c423f8412012c014407d80fa314a100c45f1fd901f603e8c5703ba19dc100802b006600c43b742018cee08fc1008bd100aa01d43f18c8097a3080433b823f2496320402d85f117a11f8e604812322621f8a5e8cc5706ee0db43cd9101055d1cbe0918084840319dc11f82010e5e01ec63887a182463022262c12317ed080611f83db17ae01f4025807b0cee01fc62b84c50e5a3dec7b987a10e5e31c46ff91290401131603d8085098a31c439744c580ae3022175c05b187908fe03e807f18ae08fc175802b006600c401784c50fb3112c62244c583ba039c1478c671832178c1fa84c508411dbe3b787d885d7315c0ee82eb0cee2f4408d80e101be1e8413a828f0f3a2f8c6ff4bd18cee0bac05d8c5703ba333402e80850e5a3dec7b987a101ce09d41008bd917a11e862188fcf0edd0bae62b861b001a01245f982eb086203643d08f7b1f9e19dc3b74bf380960124006827501ae1e847b9820118751e865f981db03b21cb43d08085010e048c0d58c490bde0ffc26c8f6503522fdc0d68bf897e707740ec805d00b6015c63e8c07055a043a175c04b0092013405d80e502360bac396808500ba016c02c8cad184631a463e8c330b92452418f8c9685d7315c7b98bf3183e319c2e582170c8e0bac2f08cc297e73dec62b8bd9184642d466c85e10c8d2f6602e85ef010a3fb43958fd717b20ffa5f1c71f040108fe11f812f0e5f19bc672423f80fa1cbc8a580bb18ae077402e85ef1fda0214396872b1ef63dcc7eb83ff0cde2f8c5ec8cc1047e112c1008be784ea039a5ecc5750b9219dc5ec83e497c715d405d804d0096330463985c9221619dc5ecc42722292f463b781dd0fb3039c1478dfe8edf112c658472f98ae00ac01980310cde08fe0ee8cc118e6112c14780e680fb000c03e8073047e3e2c001807d00e608fc3ec876f005a1cba3b7c00300aa17c43bc876e8fb3000c02a877917ce321467e802d24dd08fe03e8c570c36000c03880731f4e01543bc87d9047e2f8463e8c33005a02143958f0d208108fe3bc800300aa3e9c03e807300e2315c30d87d917a241a411f4bd1805a02143958f0d1fae2f446168ff31f852f463ea90290c9e315c6468f9c8fb3334c5f38c85186a00b42fd87d7010a34143958c7923bd08fe5e88bd90fae2fca03ecfa700fa334c6038be118ae423c3958f0d1f8e31f4687914a80fb08fc7d3800300aa1de403e85ef18162f8c01680851fda1cb43958f7b1fae30e43ec866f181d1f6603b8bf90c9e19dc3ec4c39800601dc62b845f08d61f646878c388fb3015400d87d519f208ac6468c5719623394676861b0fb233a43678321193133e61158c8d18ae00742e483e507ce10c42508cf9048e3dba67ccc8d18ae1b3c67c4f6f9f3a328a5f1c5ef179a3dbc3958fd707fa117c5f14c0b981600b45e68bd900c22f8a605c00300aa1de4042872b1e1a302c8148c009817000c02a8779010a1cac786836d06ee0abc7e3866124c901f600180550ef22f9c605802d010a1cac786807d186a01dc6428ff98bf61f8203ecc0b17ce000c7d3807f02fe3fe403e506b853e409a7fcd07919fa18242d3cf9d18ad08fe7d3800300aa1de41bb836d249a02143968f730b4e08fc680c241055d169e66985a7040231a211fc00300fe097c11f877900aa4934042872b1fae34047fc8fef22761cba7fcd02718ad3406001807f04be08fc03b877900aa493462b80850e563f5c3968f73003631bc5f38c0b186a454489f90790faa32e42ea8cfd1a0a42ec6804fef97fe41ec6394feb88d63fb27d3c36d000601d41bb807b055e315c3cd8fa7181e19bc6054fa79ede1cac7868f8b0fc6443c67e4f8b990a19bc6444c6b981232047b782a118d53dbe8478bd29a2b3e2c3724d0f8c123e72684c70b0de533c60cc81d099bf003402080029907076c0ee85bf0b8200a263cc29f1e1a08c2635cff50459306e4dd80cd13b930367878fd297bb0ddc1b281dd01c20394025829497af076c0ee820b00f600a25e4c5d7007e3fbc7e94bc58ab615240ee80e501be01342264bc38afe07b25e0c00d02312ef60398118977733948288c8097733ea45dacef7077d2ece44d846108be335a5d6c46117d5226e2ad85510a92155c6048c1108ba301a3fec7fd02c51e6e30390268ef3000c5e9811f02522fec0358bae8ed310dc01c827d0bae1ce63cd8fd28e5f19bc5f54713808605ea2d3c55b0aa215242ab8be104fa31aa0b8cc6305422ffa067c61b20d5000e001836506ee05c41498c4d019e2f4c04f812d03b607740148c3b04fa0294416450b86ee0db492f400386ca0ddc0b882930006156c2a483d90b6216fc9334171989a07740ed8fa70ab6152422780cf17a607740ed8209008a00a47d38c45025a10dc0528840819f0ddc1b681dd03b205c40678bb9199a42042d38ce50a16) (ReplayFast.packedGroup 6 0xb4a133c20504cd30461c7924897d715fc5f54c0f87260792605c0692285302601e90b48a03181c28047d580da453a033c0670fa9301e1da88008b4f17942d3446b8bce11aa5ebc3db17ad30161cc91e680a7014c8074c01875e3bd47768c0098070ed49144c018afe2fac0f586b102fe141a5ffc4830b212fe62c185310b392fde1df8f2924912fbe1c585210b1e3ddc8bd4beb875e1bea5f3c3930e9e3bf40f1919f0fd92f960ac8be18726078a5edc39d02de1a841864bd1846a3a4a5e7c5710b1d2f363ed858e977715b42c747158e2a07aa3fec0ab006a1ff25d9c579030a07aa5d7c5730b223edc3ed864f1dea406c07581ec975b163c44dc74b0df51f861db8d388fb3064c1dc832e8f430dc41b0821b05291dd615882b5015a464a3b7c38722e91dae32086f48e7303140f2473189ca1dea2fac21b04c9169e025828f0451142e1dc81f8898b016c7e1446b80a2432a234c03f0bae0f9a11fc1db03ba08fa115c3eb084501f60388118805700ac03e8bae82e30d5c12d407d814a337c62b809500064044225807d04a211aa03ec0950006076480680950006337c62b850b2022112c0ee80df04ea10c41bb81db06da0abc03e822b02e220cc41b80288457315c66f809500064044218844b03ba037c13a84c5046e103c2348cb880fb08ac11b807c898b077406f8275202210c411b84c488d7404462b81dd01be09d4218850b08d631bc65c82378bae08da2abc0db0c85142e0ee828f01bd13166568cb118f60184602446b83ba038421880df04ea11a42e482370cee37fa234c67719610bae0348774846f00fc39c422b9962049c602407d9bfe049c5ff4055807e175c7e9402b88d2312411b802b00fa0f6c5eb840700aa11ac7b2811b05d631141ed8bd703ba076c0148209045600cc042872d1ef644042d283e50862039c13a8bc9187508ae1158c7a88d70f6c0158bd708d6016c02b8c0088d70db41ed802b17ae0ddc15781dd03b601540148209190608dc03e84070c02197c262422b83ba318c235822b1791015611b807d18ae101c1ed802b17ae0ddc1b681dd00aa01e403a85a7055e142c93084c5051e095407384310bea00cc042872d0e563dec78683e307ca155c25085a5209e08c464845f5985e31ec6608c950bea3fda2abc03307ca16942e982311915142e3009026898b169c262867119622eec0199130898b07746398cc100622f2404282750e5a039c7bd910c88d7318c63d8031190e442a11bc4690056315c03e807f06ee0db40018779003a1314235823717ae01d4203850b055e04dc7fd808924c249a44e88bad179908de015846900061de4262805518ae01f403f8be1005a02143958f0d046e01cc63e90510ffe335a11bc77906ee0db46038137046e335c5d982b52191142e0158003003a01f45eb807904aa0dcc1b6832e898b015400e8ccd17ae01d4635446b9faa11a403e8c57080e1ffc3388cd688d300ac03e81db08d200b4017846b24c649345e7841104aa2f945ed850b02f60c1c262450b80fa11ac234802d005e2f3c931841117ca493412a8bdb099613163688bee88d711a40188c3b18ae00ac234803303ba0a3c3ec80e688d3155c235805d07ee00ac03e84c5049611a42d380850e563f5c7f7850b11362ecc83d8ce48a170174042872d1ef6315c0ee8fed181617cc13a80e70862112c8858cc088d3092c10580bb03b607740ec8073201a00a408d83d917a20174042872b1fae1cb47bd8ce5196237fc2f9910b0bae3fb41ff842708d24452262c05d06ee0db40ec82b10a16045408d80850e563c34262450b8a160fdc2d38fed11362ecc3b78c808b4f04bc3d0455780fa17f42d344f98c82037a235cc5700fa1ffc23542378bfa186c1bb836d1fa217f430d8237000511ae02e8779010a1cac7eb8f0d00fa1cc427c846b0b4a17cc5f5913f04963fba235c55b0aa215242ab8fed08d6304422f8ce488d711742358c088e63000c03981d906ee0db4158811500fe04f2285c5f30bf6322227cc3f724ca49848a144c598b2414461e422b88622f9a015c00d0006012c024804d005601f427c822b0a162fe41278c0f00ba1dac26281b90fc2021c398872b1fae3fba3f0ccc1180a048c7f444c5801a000c024802b185213145fb85f31fd51dae6518c030be61f82398cbe303721cc43b54c0f995a308c6348c07192e175c091914898171cb43958f731fae0ff42d285f31fa631ca5fcc4f90a1600340158f65023631246268bd198b21f8e22e92528a1701f411586030b4d08ae11584f918ae01f43ff800d18fa00ac644850b0be630043f0c1231fd508ae27c8c5700fa1ffc11547758bf61dd2115c22b00560034285876f180e302486d8c0e8edf016c1158123010a1cac7868fd720a22eec8558cd689f30034001807d0ede102c02d860100960124026802b0026003400a8c570bb213e43f08c19184a04bc0428bc90e5a1cac13a8f7b1e1a442c8288431011230a23f0c05b009600ac62b87e10e5a1cac7bd8f0d20a21f8c0978bd1226a0f946368cf508622f2413a808897a3012c62b85a50bae08c48358c728fc737fc88b8cdc8fc30214846812f19b913fe32180dd0c8913e602d8c57183e319c6588cb509f204bc84684ff225e1cac6608cc31e1a186c2e3867d198e17e43f0910118091dbe61e807d001a000c0258049009a)) (q (ReplayFast.packedGroup 6 0x66c0144ff785aa3fda64ac6dd19293e962b28fa4a34f00340894ba78a3e2e9a8d2c74f242d467e8b084eca327126c2ae51858eba070e28181c2a2ff16b4352517d857a2c424aac95512ae00a26f5c57f075e37aa8bdc80322e945e658882bd169137ae77a8eed1bd5456618485e906191c661dc83308b531e0c38c85a898cf0b5463347798af2144c3bc515581da30b28a8c3af18f943a68748a92a29f206c3b08bb2a2973bb45f551498bca3d8a78acf150fd9450e1668af1057a2ca225bc1590a3e12da89fc565089944ee0ac90caa26b2a0c85a8ad6a2671c9c40d512f9e1e485a88ac3b51dc91b9e3ab86e6992f030c588453d875a3bd464844418af62e0a11cc343111d0436166810d192e18a4220874722a608e45bd80c50a7a1c5c88a8cc18e161f4a29eccc10ea511060868c970c8218a4350868b0472454c1668a55171244545bd851f0e2e031424387530ea21eb43e084410a7a12ca64bc39b043630f464b47a19e520efa11cc21b22a604341668355127e24ec11c8c2505b21e8431e86370b8e029c30982648473454c166893b127e0d5410d810d0f4218dc91a8c970472184c12e4c97a2a60b3464b47a18f4204341cd876b22a61c2a38ac5790e291e8608d835504360e6c3d05115a22a2952894c70b1ef9445e8ac81c4a22b05645c4510f8af645e2886c385221705640f15107832e4762880c37105ee0a5287fc159241d43f61cd869f0c7a1bc2874c117167540fe358817f207d1c5e06281e0821b04341db87169f4f0e4c39c4717859a1c5c64bc2c5165131de35b8c2c8e2f0ec4086426784ce1c5a3bcc48f0e2904360868235192d13fe3288b82821b0b347d38c970ef2325c1348f5f021a0b347d381d918ee24fc49d8f5f04d20abc32d860509fe333416b819b067104361668fa7192e04343bcd0a9155904361668fa7127e24ec64b8f5f04d20abc0868f5b05aa0cc43028778a07b0ebc2bf903d1e0d43963288e7c98ef1b7c30d8c768ef31de436e86df0b8d13fe2da85ab073613fa854c3af215141f616a832e992f0d1c64b5079872641f27e5c3931f953f4605d8fd08dcf203c3734fa787363e2e38183c89b230a8c73d4d8b8d4a0c2a64bc2cd0736046c1e1893f12762ca483c821b05aa08ec11e8c250612362c13285db1b222ab464b80ed1a422fec5fe81291f4e0df46a985c7009219f480581430665364616a8c25043609942ed839b06120b341e1893b127e07649198f8b1f4e2e347d88a550b8e146433e86b71cc5362e166839b20f208ec1e18b29023609448728aad192e03b46c88d8b0d9230b2872c21b07360b541848c25059a0f0c49f9233171a3e2c52a8fb10a321c1c7324f8b83b20b540b28f110a9e3e2a83cc39b078624ec49f821b04b6097416a8331065e309418485ff20f201b433e85db008600a42e381dd1f4d434e053825aa1a314dc76550cb8726078c3ab91cea193127c2ae50c38ec2206c5f550bb8f86483a333ce5d1cbe199c72d50b5875642aa7e1c3931f851de608d90a31e2e07740158779005218a406e8bdc9f170e6c1be8f8b02d6402a27fc225052a13fc14950a984d20abc7af80eb0c9e42a45e150ab8ca63244854ceef1e0d423e2bb82b69e3f144c78f508d82fe0ce2840c4390dc941f60f187ed196305346585027829a409a83dc26d052941e616b8143061141ce1c386e2a03f407c63050418ca6198473e50278176077a811c21b052d40662438b98a02f0e748d3500f9e4605f27fdc6a118f53fde11a87d88f4340643d08ff382d60c227f7c3850e713fae2bd917c9fd331c440e4deb97d637ac0f54fd58a86154c22a4f9f9e0e3e7c5e14fd18e4e303a7e5c6e51eaa303a7e3c541236d3f0e77e874f07362f9c60786e506e245fa7d3c6df04da0df2648c57f19213e2e1cd837d061208948054f89875607b278bc1db05ae3c5a7b7c3931e1e078a666c10d19993d9607683ab18d93c3e7aa87ec9a731a2c6564d0587d648ea67ec1fb015a322a67cc6a5061933d6352830e99db0dc41584c838aca320a674c3a706862ed45d94ce58046044266fc3a5074e2a4a66ec61b052933662158c8a99af0dc41b183771939334e1b8836306153336085802891c70b6434448e191c2238c2e34ccb8afa25b2663c2d70051318e2b283eb18c6133265cccb90e99330e1c892171eaa1b92660c7ad18ea2e0a65ccef503d932d61f5816f0a663e42658c68b062132b60b78c7a994701342114c9d9e7a43441be4c998096409264bcfcb20463c9a64ac2d906f9324607681ec85370a6c1884c8d86fa3cf413685c698ef0e6c63b4c8b83f207ec0388112991301341fa4c879e1e085a642c42321521062641c3eb08993206059827298fb03bc2be81ec98f70fac29984d298f3317c8514c77852a0bce179837c98eb11ec8ed4c73892a1332638c793077d31be3f6814d0d16134a636c57903d931ae1d381ec98d31e3c3a7873898cf0ee41be4c6586860efa631c5530899316631686e48447088c1324c5384de1f82624cf1b1eaa485a14dc3710535130616a84c0987b09a414a4c39807644ba462c05b118930d62b190729867016c83e42b7875a46fa049c093056d023e083808e985f11dc8ed4c2d8afe4612614c38b22f530961cd91a4984700ec8994c1f806e405a60cc03d21c912461eb84908e33081c38c42d3840e) (q (ReplayFast.packedGroup 6 0x2ea697c8ba916e54be634992f8a607021c3b38fd2a5df01c40d452b1a5624bbc5a951a7801e469a980c00f001a044297fc3550442027412d52f18af603c49784c978ace1332391c18f192d1b6639186d8a5330e5c1d9929899230eb464852fd8ebe4b2a97dc58520954a6e1db929aa5f31a445b552f78ca22c0a977c3bd25dd4bd61c386e49fb7182c7ed52f38d6e3b2a66cc54d19b14bc632c92caa29f0ebc8a791aca07f0edc11a83af0afe2f4481f83308ed70e7c3b552efa5620d0c52451df8042006c8ef52ed8a663b5a975c39f06f94ba611a834f0fb14a8e1c592a2a5cf05846de52d78bce1aaa941c2930c36179432142ef87160bbc945410f8042006c0875135803e00640894f298b5a1a9a5d4c695175131a6314829696cb0e4c9414abd9e524aea378cc6916ca4b5c378810d25be4b843278aa1155a0e2c1d49135077e1e3477686fd0af62af2972c2dd06614b8611a83b721514b7e11a8f35876e3d7a5ccc3a91e6924ee0628b988de32d94378839f06c231a41dd92d704d2043449d92e1043a4b941238f5f055e193c08592df236e0ce49198812a5c331a45b2893b0de20d841dd92e302164b8414b92e71ebe186c66a865b0bfa181412f8339013e46da973c23518d14b961dd823517a20cc47af81a510254b8e13487e0a5c32d943788c6925ae0e7c3848361021624ec1dd82351ebe33549198813067246dc02092e292770eec2dd85c10cb6479a378cb6518d209a43788293043a082496b870b25c11bc60ec8c6907762d94134893b0db60df479e92d7021a1c2c37886370b4e0eec11a92e11ebe010432d85fd04bd4b8e6a6812f1cb124ee96b870718d22d9449d83bb046a3d7c7ad92e1043a03748528c3ca5c309a497083bb04d208d43f082db1ebe3354666493b859a24ea970c3bb03b231841be52df92da248c49f898d0af60ea496ed2cf0df94b6e00f801101c14b6600f80e0a5af31a496a8b64a5533bd47768f9e8de330f43788f7d043e1a0495452d5872e4aca962c3970e064aba8e5c703234543a61c092ba98d331a416290e89d5b0ec48e54c69a58a1c2c9628b65021a3ab41cf876b25aa2c745948b33071631a495d52d5a58a2d94756810d25aa0b045a952d585820e2c1cf876b16f61ce43a68eed211e48cc5c64eada58a04347568b1d16522d24953c385254d3ab6160810d16a62e441c58f2d25a6200c4068b891dda1c9c847873903c630a45c68b7b029a295424985270aca13442678ead206d4b4e947928aa59f0e4c96752d1867a1e8461452cf902a2074638c2e918e14b36104820b04b94b2e213847b08e10bbe0b082eea593194c3288b3aa58f010407052c596ca0ed4961c39723954b0616d833285c7200c3a6838b03c60b8c3f652bf876a4af61cb83c8a5770ea48be52b98f1a4ade77691aca49b120423642b99dea3bb45e18f0701d60ae213dc27b0f052d965b2924ca5630cfc1a08a548573193c15c5135867e2ab25b2cb65256244d295ac39907854ace1d991caa5630ecc8a1c39923953da67b481dea26b450c1659134a55f0ec41a583c4a4c718042e35143a4c6450a956c36106654aae075912b877244aa954c5670d55498e5b291ab873245e61da91ca96cb2d948d5926322f22b2494bc3b7046a0d2c94b876110362fac78386b10c9e480a94bc34b075e15fc5e181eb01d605fc944d2890fc146ae5b2929715060434572839323560e9c95151ab96ca4a5c541810d15ca2bc41d8834b25524a6c8d552a9a52e2b5c5b28a83021a2b947a4875b1f522c0a94bcb65242e4a3c94b528986e22f425b2cb652512498e9318b108387070c3a8528996ca04349448b53058e2b92944c39325124a9e1d492a39e921e3c8bec33f077d0ba61c982e8992f0b6c5e84b6596ca04345b9838b192e0ed41a5917d169208d477592a30d6229cc5d281570af6077c3a68eed254d4a1e1a583ca96cb4a1c1a583b5021a485c3a68eed25020af458e82351dd61ac45b2857b254f1be432782b106c60f0a775c235076a3baa952c0eb0fc14a1e1a5810d15ca0e2c796880d0e4e078c943814d0326029c0e652a383264192950c14d1dad3e562f08f94864b0c94157529f85b60df294ec64f0fa14a6e77a8eed1bd60dc47cf529984d23d4c40a875b1f3d4a5e0868ae51542485c1d7874d1dea31f45b252959e9a46b2949c6690dc94a4691f85531f814a3e3ab880f1e590ba63a78efd03c60ba43f6528d8d624132945c38b02c2078a944d28115e13d4e1c9874f1dfa3d4a7cfc3af1f3d4a1e614921714594a160218172a5073e9c7aa8c58a5031a4c897527f8b561a9a93ec74f03c549ee2ed86a685df3da417746e787261b9c60752798a9a113a086c10d22a6493293bc04b00920c2293ac4811cb149ce1dd83c2a4e319442bd86b71dda1be28a5d14b0f1949be1d48f569fef0d547fb526d801a05d2935c30d009e0c2a934c023002a037a7f9c2211fe5499e2bf83af03d549961ce86a10ace1bda5e1c3af1785498e1638b90a4c318a492fc3eb0aca11542a984d4a4ab01b40fa5253872a401a928c6491ced493616682cb15e13bee15882b304de3bea925c64f01d60aca924c525092648fe1f58f90a41b178432251e7841a082c1584ef19e0e0ebc2bf8ef0a3bf044491f51d98bca19128e7c4930a4a15941f584cca37f16d432251b78342) (ReplayFast.packedGroup 6 0x30c419693b880cf136436e8067210633222e4c08b048e0baa1bdc6dd21050bae367812a811730fc9db808b05d62f2c36d834b0e090bae0458bb105d62edc3398773066e016c84286df0db60dec3608bf1177e34321bdc2eb176e0dec02d808b0cde19cc3b98337210a17245e38605068e3d842d38bec978f1b7c36d8e7517ea2efe14791d88b931b7c32d90551a2515662e4906c86f70bac045820917622efc1ec85eb0cee1b7c2ac837b0a9e151c6678ceb1fb63f8a5dfcbb70ee60cdc3b88f7b05d62efc33b8cb2977f016c0198fcf010a121c667866f0ce6339c6888ce2976f0bac02d909297631b7436d830125f10bae045825518a9022e80186130412177c6558bb102564efc36f86dd194a171c1758caf006631fc0bf86dd01161ac435f84fb034a066466881bf186621845f581ef8afe07ba045cc7f00b6336c0458773066e02140978cce85d72efc1758bb7277a324a5dbc6b7176d0bae6478cd505d6344a5dfc6dd06ce0dbc36d86bf09b22edc9dd8c92976f3ef47ff4bb199364edc1048bbf0bbe2ec41b783750bfe0cc25d8ccab176e2ec49048bc720ab17ec03486dd20aa1afa904c36f06ea4822655c6df0dba0f6c9314ca78bd61b7436d93c0993f1b6c3608c9f194e130c990412ba77a32aa016c02d02560212175c65105d54f1621d83e4a7871b143658d0319e64f0626186a4a77f0dd41b7832ea77b0d9c1b786db27770f0c3824c9f8d921b1c64f53b784ae0924129900399363152677c5ab0d7d329636f86dd04120f642f585c69937326c36f8cef0cde400c6524cef87b61b7c2ac86dd06f6153c2a3820919de3f6c2e38607276d4ee63648cc8a76f19bc3648d129ec319bc6854cef8bca17a433986cf1a19326e36f93b70cc20a7c64d8cef1ec24ee2677ccef0cee333a677cc0b0ee61e947ff84d90cee1b244098cee993719dc64d53b98d92323a9dbc66f0cee339a175c2a305d54e5e1cc9396a76b09fc7e953b3890618b468a432586e20c929d8c1590386442a9c9c3a927254ebe28d8bcea75b194c7db53ab872218bc68a53a9872e3d4a9d3c0ef08fe4c62255c74f1dfa1ebc25587eca74b160c1da81f887cf00cc2e783e687d3175c1f442198076175410c530384fe4c0a842c02d21094e8e01880849fff17ec7ff53a18a1e2eea991d32323a54e7e2af84cca73b194453350cf8ae616443a58bea8aa70b5486745458aa61514266489b8ae2226a402c56509990fa640283e8a4db0064936539b81b60a5a9ccc5210b254e5e38086f29dff157c2918efe85370e6c10d829aa72b162c7ba87eca7270e1c5e78bad0fba1f9477e879320e61b141df519585aa0d248ca5391872e47429c7c5870e15441631a9104a2fb0e048be538d8b0e4e2e385876aa71315b428a858ea70f0e2c0f153858d6e13ca9c1c3ad17593bae1a58eea9ff705bc7fd48f5806223d29b0c38526c11c8e1a787229fd70eb47f54bf98abe2fe2280c0790a014e061bb802b0c520d9414c51e7806237fa5d7c3af175d408601f90208eeb479c3ba48118aee20429bac38526e94dfe1d6889e9f6b15c47da858ea6fb4dec073521b8a42486a9bdc01f02e94de61c781e4a6c30e3c9b05377802e003407353758f4207920c8c16503214c4e0769312a6e73d547dd5371874e2eca9b7c74f181e02ec1cd829906e22f9a7c4c0ed1f114db600b800d01bd4cf630785c69b1f15cc3a6874f1dea1f740f681270b2132262258c889a434cf4690812f1b1d4dae2a9854509a14da61ce86f6a6474c8c40d489b913616429b3c57123a54d961b4835f0615051e0a38174a6b308249ac536387523eda9b0c39315e54d7e6408c66a173125c85c469b85b21a6a633c1d918cd2fde1c78bf6a6bb2f9c3ee535b870a07929acc20d05294d5e314802a8323126c0c85355833241f26bcc27f04fa35e29a9d35314a2145c5c353538a3a143c52953518a2a146c5605101873644029a7c39d246a1bda5d6c571175911362b4844ca1930b5c1ba82d921914d361c29256a5db0d540b792eca6974d2c4d2533584124cd29a5cc1113594d269a38833057620b29a3c2c70582230a9a2d27701cd4d0e6088a78a683036401450b985ae42e20c8c2d703214cfe93b80e0a67b048c0938d42a677393c72a86cf1c414016590873913991a6e34d9004a6731e644624c8d8736323299bc0a502754cd6105825aa667039c09e53318e9e3042644c5e3191148661b4835f0621047690c9331023a359217cc52105f1047608e8d42a66304840928d1ca433363c6a9812b1a4129a62b9921903d50be628a851b14d10bce17c82f2a65f4cbc6b281291a854cbe096812f1a394cb61b8836306214cae28a851b170d4ca60ca852d0a0901ce038807320f94c9e15e8b26998f3cf4663837ca64b0a941508e18a6471ebc2c853218b6e16ac3524d8b8412083c6c5531f8a42146c50b531d8a362b0a109c21b0425362e2e285b31b154c6e3b783871e554c662b983a7262f16447cb81eca62314849885315976a07b2989c3ab17d14c4628d8a50a437145451551598ae60e9c90d4cf9a2b233e2987c7af0b254c361c1838713913e7e7768ef504d20edc7cf530b8b8616c43555309814204ea634c3930e9e3bf460786e5017631a2177c69505dd1d663ac8bb2a60f0adc7a68c58a60b3d343724f638bb23d8a97cc5e90d4d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c3824bf587663f825f8c01d19c92fb601c898c97bf160c2ae4bcb877648a21f4c03f07d12f1e1ec83df192d2ede01c897297630eec0fd496d8ca2394a4abc561246d25560ac8db692a72f7c5f0494b85aa0e6c8e0478ba6e630423bbc34926a913ce3ee8592894f0814103877687f33bb47f5403d8f16465a01cc03d0072129c4bd84f307f21b84865897b0b62170c25686a51ca9243e2528784894f0fe42538821989a313c3888e58894f129c36ac3db07b21ae6052841a894f129c615803d0d72253a253c5c30dc200f42d886a509e6129c3488e608d732d94424403d807a14bc5db429b877607e201ec039004e007400a8023007a15042a385490aca2554279829b102a00e42df85b90b62170c0c389010d721b544478803101a3c4439388b918223e7c47041879fd625b201ec039007a2ec40c388150a661494447898322be1adc49191d322a624fa3f9c3950e1f0b541a28be68d7316fc2dc85b10b861b544068727182230a435c46d58b7e16e42d885c31f763cb435cc8e12146248a0c3c3d907be2f1a01ec18700790f3e2bd896c830f00e4292852f030d00f601c8bb7007a061e3878982807b15ac01e8ccb117100f60d2924280730fe401e818700720f643ee874f1dfa303c8cb80bb0c5211420c3c4f3030e1f7414dc74f1dfa303c21d9196830f0fe401ec5930b2215ac2b9856d0ade0f6c1ef88af12d2148436a403987f21ae441084f3079e0f643ed87dd0f8a1d3c77e8bcb17c2303c3f69197129e053401e80bb00721a2c2e9862917ea1e5c28685330a4a3cb4346887f12a6243c0a7856d1296061c14d88d28dab4ca444146b98b2215ac35c44f387f213ca35cc3db07be164c2c891870a4215cc4a9887f265222aa279c3d91c6110e62dc85c30d7d0fe6279843907f230cc4ab43f987f210e436a87f288730fe421c83d90daa1ae44bd8c471c7a3114388c5970b2a3c8a35cc43907f21ae42978c21102a25b44c185b907b6170c1ec86bf0d6e1f4422e8e9c8e1f15d44b646d58dc216c42e184a10d4a1b52373c7510f8212c236ac3d90d2238e235cc5290a5a1494447913b12f50fe621c850d07f211dc61087dd17e214b429289632276220a1fcc43907f21f743fc86d5186d0fe63a78efd07b20fe2279c43907b22fb437389570fe630dc3ee874f1dfa0fe66079197017618a42288c12830f02fc315870f0e22061c1fc86b909e530de286858f17e215bc292896292af10e42978c2b129d1fce4bd89570aca1fca373cbed17961f743fc86d5986610e4286913b0daa14b4447858f0ade220a36ac691087214341ed83d917e21b9c4c1841d0c221adc36a4bf197e2163a619c4390a6a30ac89d887e98630ea41df46e7a5a644ec61380a3111d10e637383d907b6106420d86e10b62009c00a85c3014e09640528257087221540868c270d4e05cc96984d312f510e637085bf0b62009c00a85c300462edc0ba86a5061e30ac32180e10872253c969890e985715843f9443997da10e2613c855021a248a21cc3d9184e10e471a4c2787b2358a373c3d90ae21b9c3ee874f1dfa2fd46108c0f0fda465c05d862908a21a444a74bf18ade15b44b449778a2a25da373c58f07b20f6c20d86e70a36148444480a317e130861c9874f1dfa420460746e78dce0f6c1ec841b1842252c24288450a42028c4414c2188fe11dc4208521014621fa609c47d0906252a5fac74f1dfa31bc5f04bf1909211fc4b14bc7978e13325f6c437086a3f2a5efcf55232d2f2e3a78efd17c212b43f64bb787b20f7c2af8bb7178f133c5dfc68b029a3dba5dbc3d907be4e7a5d8c3d907be1d3c77e8be10fda053434584d48fe70f741ec9237089e1e9e31484a981763f2a253c4a709523dba373c3dd07b20f7c2b284cd227e113c345862901761b9a3cfc041194517462e8930286330c6484f476d8c36187c15a405980b200c40d980868da71a848ca40398b9e00e2332c6651bb6138c724466589c2137c6f345ef8ba24ed22f5c55f0b3517a61e583c307321c0a2e4c563272d15663ee8ede8aab0e4c795919688c714849c943e78dbe0de41b7865b0cc21824157403980724f121f1c48f21ee483a175c4630f09022e328896880cf019c04582470496082409585e918aa0bac62e406780ce312a095c6df0dba0f6c99e406780ce4edc0458247277a2f2a033c08b0496019c36f812b0bda17cc67f82350cc904ae045824b048e019c650805d025617a42f58d0319761b1436880331a0e33cc1bd84d909f6346c3cf8c368257022c125824700ce328402e83f70dba153c2aa812b197600cc1f18d030d8a341c1bd84d91a361e9c39980870fe613ec0d98c3687c700cc045824b048e328436f86dd0db64be4352821b060e128461381b9010e1cb47bd83e707c633ec218864a8257022c125824719421b7436d8ca50c1a4f0c68340678116019c652860d02561b3c36986c919ee329c68b412b8116019c652860d048e327c65440678116091c09585c90116091c0338559277a34622acc05d01161b7436d85e90bde0c1c3b6911d0e5a3dec35284a10ab11db60dc81b318260cb43648c2a8bdf1b7436d92f880cf17246628067035606fc0dc81b3196e308461884c70ed9019e2e48cc50bde01745d880671a352ec63d38733010e44e4339802f17be32fc61085a7860e169a033c08b00ce) (ReplayFast.packedGroup 6 0x3cb428a918e81c7038c46c836f030e335423e896c8c97335467f8d0287bb33541ed8e4b08ba39f2071c0e307ba329c05d83db07b21ae4286836f030e0e3c0f2874f0fba2f3a1eec3dd07b2113c4ae84508b7f4ab48e8443b8a42163a071c5bf0b620f6c00a83d900461b54323864b083a029407188690cd633546bd828119aa0f6475080150046234c21d80a501c635ea434ceb719aa20c63378ebe8c971b541b781870c960f641ed841b04ae37fc2df85b10c8e335400a8023014e029407188e71dc209f4434464b8c96105c36a80150046038c2df85b10c8e335499788411062033477048e799aa3abc3358eb090d3148443446d586de304c0c3464b882e329409e44bb8e421b9221cc06704fe37fa1b7ccd50b7e16c427c84bb0e02165c2ca836f0c8a255c4738c571e46342c3388ce286df10e41cb8cd509f212ec2ca85970e02008c325862900563c8c1b793bd0daa4e94645831f1ebd1b5627c8cd50b72170c29486d48c97336c4ab8bdd0c963c8a21cc39709f212ec2ca85970e0216fc2d88cdb01b6190c325871103b210e2325c379197d10e627c8529097633543808438897733ec2b085630abe16c42e186a509f2150462591650b7e16c432588e709763b4267dccfb076247ba681ccd507b638fc6c684611c8d33fe22f845d1b2933ee66a85b90b86167c2c085830dab1afc36a4cf781b6113a679c6530ca223e2672c7c91e3d336e00e80031e460d9c1bc80670525086610c8e8099a30e1427c803910b62f7c29a852910522094674884e999f0ea41a19374999704248954cc99e0e4dfc37e4cc5869a3d12652c0150046039a398c73108d9323e2b88bee895b12b46144bb182122ec261fd3051e0d25a61b1831f055d258e05d8138910725a44b18883115e24bc1a18185191d25762df85b1194a191a473cc3f11ce18c44ae4081810200aa65fc067052932ee1d78fb4996f056438b4caf871e0a040f24cab80ce0de41b3829499470f6c1ec8ca2995338fc72684e11bb9329e2df85b107ba0f64934844f08a232962b486449947029c20d4ca1837236b264fc38718b1326e9b88ef724ad225601c8894991f0e149d84c2788fa122442249078072241a4c6c969030a220a49fcfb9077d248e99887dc920311dc2c848e18a421632444c5210a36222245ccf490fb9223e2b78573115d16362c68f771851215623c842722b5197634a8f208967078c3a7878f18610f3e94582398f8612ca109c47923b5061e1e78187127e0e1411c8213184e0cfc42a4213830e24fc1c283cf0b7e16e42d885c305860b2448088e10142078c3a7878f0cba0cfc11a8213124508e60c3893f070a0f3c11c88558cba49f43c7465d8b7e16e42d885c305860efc92b8901074622e416682c910aa238408482351fc1061e1a585b90b7e061c4c6839918de24048a98923079e009c00a865d0ca6474444781730682371a0c3d153124631bc4808f2d10063bb40c34c6f87662fb61a585e893070d441e5497b8752326a1e7c3cf111e25ec0ab892292f70f3c0a68c8f0e2a2fb2279c39509e525ce1ce830c8e2b0f641ef86a10ace13521e7cc6f079e24fc4b9850d029a0d3c05181cd02fe14b4299898312f6123c0c988b9074e1adc38a4c6f984e31bc4b94c9b87024ae495d4c978d6e3d2c5f543cf879e1bc442a4c93873247421e7c9730a1a0534649897b02c2248c1a991e9120214b405183cf1306073415b848f0d6e05fc8e64c938a6625ca637c1610a6625ea604c3dd07b2190406d8f6c92e72fb40a6891512f625cc0b0892292e70d544b9497f8b0a4ca24b9c14d0b62170c1ec894f10aa309c086816112f6134c48a86a6929f028c0eb491587b20f7c46ec567099d12ee63784bb043113ce16a8345061912ee286855f0ace15942a3854907ba12ec01c889512ba263427988dd0b261f6c3ee87e51dea1d3c3c98c29124e24548518906922b0e6c01c8915128e4afc45f8fa912e524561c283a5077e0cec8dc48dd931a11dc4b9487f85aa0d141d8832e89e700e44ae85bf0b6200541ec802301ce192c47380cd182235dc6c0874f086a13ca38fcc11095b3ddc2c9421992fe009c00a81751b8214346378563191e15a443f83d9129e164c75287dd095a30243a788890f3a30a4608871f122a237410c821b1bfd323e4bd8159111d253e23b8c8e90ff253c0ac887e991f220c0ac896292ff0f6471e8027002a05d401c897f095a370263fc3ad1f6931be6308c5f1e4531769658f850e99315641488451f5220da626c4850b21312e1d892bc986f1bec3a5c74b0b1510e621c86d5807225cc45f89890d6e395c73d8461185913e636a84f897bf158c36d83dd07be2f7a27ccc4b0ac600541ee83d9004630dc4ab84f9089d30de2df85b91896196c2b186db186e0f6c00e83dd07b20f7c01185a10e02106c1288c5d0aba40542c0843902220acc626892f115e211447c83a9215531361ed8c4d18a9317600e80152022000a62ac6511d523ac476090571d11313624084791081031e0638d6a989716fc2d883dd07b200e44b98c4b0ac2255c22790150c8a036c45f811710b5312e01c89730ca20f6c1ec841b0b7e16e432d85b1002a008c321895d08f23afc750843b1af602940704c478902368a5efc1d917bd31167f58f4d0edd30fe316862f11a530de1ed83d9083130ce3328dde9857)) (q (ReplayFast.packedGroup 6 0x225600a8ccc911f005464e4889802a335a3bac0150ee9220e00a8ce0834700540d1416d802a05b243dc015246921ce00a91bc90d30054805469d802a1a720bec01502f9171e00a85c6805300540144201824a080225dc57109750fe61fc880290c32184317862d15b921865af863115cd1e662ec8644805b307c3cc802c9093016c9d144398872338a41fc6510ca62ce2412c5ff0d7d208623f8edc8e2b0e9c1c28d8f03c91c4624985230999192e0ac81e08b87005414c8295015a3e822dcc2690fc20edc1be8bd1005601c43148187052901ce00a83b704d20b548518f1703ba4e0493b802900e634022d8c37106c60c2227cc6490bc6113a22bc01501a64d021efcdd91a7e06b46d94027a6a6009a11fc0150bca33820c3c015047e000a045c011208900e60eb8317039d009e5c48b8d0a262952011c33f106d005601183a9004e061c00a8ca30a1a14b45e78fb50fb63bb40138187004600e444791d501150f6676d8829029a115a071c4eb1c8100e600a80e30072061c29884f88073008c01c838507b200545e787db0fca3bb43c983df106e4d9c95d83b903260cec3589103124d0f7e01183d901c62f3c3ee874f1db6053400a853312290f6e5e787db1dda47521ecc50d01c607640118385007214541ec86db0ace2f1c48a8f230d4205342c2891b157a3b6a1ecc01507b60f7c4bf898886df0ee40c983492205038e013801524660dbc1dc8f11032615040c3802310d216e42e186bf01c620dc19d833322060d849858d0886df009c0c392330046038c2d885c3075221a438386a5175a3a043628836804700541b780e307b60f7c011897f1272009c0c385b90b861afc385851525e50dbe07183db07be0054011897f127224bc01381870a1a14cc49a86b708fa0442011c0e3114e008c3ed8eed06de3c1a011c023002a028c1ed83d90c9614b420d464b804e038c49c9389030d0bae084922a84331adc088c577091e162c3ed8eed0f8a1be417584ec8047009c0118186804f005429a84f88047038c41f8571091216443ed8eed0046229c919893906de1f42011c0e30ae212242c887db1dea009a00ec0c51ac9005600a818709f220843888015030e13e4286821901c60074011852f0a521c545ef81110c951c562408bb68e2300540c3821901c6334441f4027a2a224ba00ac0e3104a00545e787dd0e9e009c424887b106e3b6c388814d0e2921262c380e318522124660890c804f038c4128015007222544248946802b143400a8521112900560138015122a2f1c350817290b71484424c343106d209610c888910b60e145e787dd0e9e0b34412910b1091216e4448587004e00540ba80e3043221ec49a883f02b230546db853701c600e44a386db0ae2163c5f792250fb62434467923321463bd44538c9111e1213e19d8828908b04241dd8f9290830e0419e83be906f2f3c3f2879310530e14618464b8c96220a10cc0a504310dbe0718651125d086610c811b06dd1c4638880e306860d04486471181c621ec19f887287bb38840dc8db486df038c66a83db07b21c2c73e8e3d1c96353472c83dd0be600cc7f6421986de16e4013801d0b8613e429482190db62f7c0d486bf10521c441b9836d066520a610c836f0ac616e42e184f90a521afc013801d17be06a41ed83d9083a14bc00a817510521bcc985833505aa092c18448298b72170c35f836106be0cca10cc4f90a5214bc2d885c30d4a20dc10c8583105120de07187049053009c00e81a91cb237a41ee898d115d0dbe071836f105220dc5ef87049053335473e86711cb10dbe1b7811b19aa0f6c1ec8e7d1c7a392c6a680330fc639621b7c36f01c6009c00e8829200206a2414c3db07b210741278d35023633541ed83d904aa04ec4148e131c1e34f47088e1900661f8a414ccd507b620a44208d431a82436c6a4484199aa0f6c9d1872b1e1a21048288e46908300740119059181520a666a83db1c0a37fc86d8dfc86df3074127825509f2046c41b80e310520dbc43d483781c61c2a414c3db07b238f47258e1d1a9a382c03482c917910dbe07184f9030e14843858e6486330e4c0f340e390520dbc0c38cdb111e16443ed8eed01c60c6401c88bf056e2ebc483431990520dbc0c38cdb111e16443ed8f851dda0c640718cd5181220dc45582b7113e406c07591b1115d20de414836f030e336c44785910fb620dc414836f030e2ebc07148379dda33cc66448298632038c1b781871826302423e8bb686330dbc0c383191052210443080e319aa15c42c887db1dda3e1415b8837203603ac8d8884490530c64414836f030e21840ec803910b61b6c2b48f230ae216142c88845109e49c43ed482986de0c644228187238620a2430c36f184e061a18cc31919b60dbc0c38ca5111e218429088f90b1d21be1d888e690c3218485a886e99ff1f6c7768cfa99b70ed466d4cfb8ae20ada5f8c52109590c66071839706de33541d9826918aa2fc40ec83c907861c0c36d831897e333540718bf12035336e96180e2997f1224653c3ad275932969c880e298ab0ecc7af48f98fb63bd477680e319aa007401181112036315465288af192223e2652d1511fd6227a626c5711899315e1ac8f5692ef1f749cc495d8ca21f424abc38f2215239e1a2910291b30ebc5d948d3a34a1f72434c51b12ed1b5628a92248d73) (q (ReplayFast.packedGroup 6 0x4a4009802100360834107839906fa000c0738549005618a437b855b0b66171435583eb089904a62d985c5111e04a4468894717a60e541e08bd50d4e072c0b88ce31baa055c5fd4171839608bc317817097ab0d5c4684bd3928e223c106820f06fa082413fc27f1875251e8a988d1025216cc2e286a70dde072c1ab8bd28397004c01281cb02e52346094888f0c52004c0108bd511ca4b34316894711a105c6104817112492f56094888f0c5e4b343148013004218c44ac8947814a105406f84508253223c4a38bd507960e54094417182ae2f8a094c5b3002600942e2820902e2402435381290dde09fc705412984123a140948dd497c709fc6d74bd5928e0f22094c27f0251251e447820d041e251c1be8947078608242d98013004a171461d827f1dce05c480486ef0d4e2f4e0948dbc92df336c3498cd4928f0f0499a48e982120aba447c02b1e7a25bc1ca89470b82082c009820d0b8a082401092cd111e49ec3cc80df0262389c7018e171ce60abc6c982e7054223a24a3c395002600941e0900917a6249446489471f952f4e2d985c50d4e0824818496f872a082c009802504122f4c464825b02e240244b7886497a70e541058013004a082412d81712012251c7e5889112de24924a3c5c10b6608244a3496f8b8216cc0ab86451b71251e3228ce082e3082c1048170911f17043cc85c5041235ac7138e0319c249ec46482e71ce521c6106820f072e4d649ab837c8e3319041cf93588997058443842e58416006c012820f0e3206a20e3ce0b1c5e0b940e344c781424cd210ac3a90f1a3bb47ab896e838f0b9c7b7410f8af206144a34037823617042d9820b0026083c1048021006e0854087868b098e223c19784cb06160c3c1ce839501be071c6ae8d610c8a35ac13f8d0089970854265888f041e082c19888c917a648cc84e4bd397a6046c8ef4bd3857a23a2447c4cb021e1a2c10a820907624d9448582c71191132e0878215006e046c00982090042037c6ae82e71ac1131e10a9334821f00dc26383b107720edc08d810f0416004c01080df1abe223c6a944c797fa085401b811b0b66004c10685c50412008406f8bd51aba2f4c6b090910942132c26384c31aaa358c6ab85d721c22f8a265c0370236004c0108bfd01be2f4c10685c50b662f5410a820f04160cbc1be90911ac2357c1048d5d1ace132c6aa82e5037a3b5c43888650d4244bc44844cb89420c14265902f1ac6071c01f85d71a3a4ce48364bfd806e046c009802101be35ba5fdc62f1249223e9a482a111d9085608d8013004200dc1a3834b069e037c10a46ef91921a4c472422f90e21a4c4484215802600940b98d55025208540ab82c710ed0856163890a825323240ab8864806f030c08d8037068e0d2c46488cb025208bc10a91de845f00dc1a5934711950856919897b11bd04a608d83b7269100de01b82c5118500de1048bfb1bf200dc1058e0d1882310c2e085bb0b661714107829f076e223c09487711ee608547e98e270baa38ac3778644825340a41178e1f0be204a4712840f1a7d2fee2e085bb0b66171410782090676030c6818bfb076e2ff44658645067e1b6c464839d111e0c2c3748c5e97fb17042d983c3073219125fdc0c30676082c1078bfb112e48cc1dc909d06612fee06188c3023607a4076810f1a0e2194679886517f62ff4009802507623cf41ca81731192055c6c14d078412030c46180ed023607a40878d8717f62ff419d8d091a0e237c7b2875b0e9e4d1c46583b11e7a0e641ca88e511920b945f04d09823607a408788c301da082c19a8d9703321adc46f4d0381860cec08d820b041e340c19883b1076e4d244654d0381860cec68185bb0b8a1afc683c6b10416083c3ec889703323a4c8aa88c29a07030c432833b0026009410782091a020d04464839506120c2c0a6868b02ea3dbc93288e49a032194679c3431195338e317889099c30a0413e8e0299b7249434a897c99af0d7c1974cd58d22244a668c4792335027604e821d04b5333635090f0999318048434cc7846a3af265ec48908fa266a652c47d0906296215ac2b511060aba651d3a90fb9005e00b800d01c132760e18be099370ed48f74bb5976a07aa646c2d506920c3262ec0c526e9309e7168e230d8e389260fc58311e130761dd8800982b317439c4c1384e24412606c1850a2e29a2605c3bb021207d2604c5db1f052f7e8a88f97104108662878218833b126c0ce8506979f145c5dd4bc787520d0c3aad1ad0eaa20a222cc45908ba1dec40a86f88ebb483c3ae8bb2847f09a411f4bb784d23e4c11fc2af1e6e08fc14944b3870a12ca55ec3a9131b0e0496849898b06200400a81f8928f0e9c49cd18503d524d61a18387193524be3a78efd1e3908e611c81e2924f0e74379491b9dea3ea248ac38506861e863d0910a921b0ea45d643cf82c20f3a3bcc1850ef11d763e0875c846700c402d8c0d04650a1e143828d06f9241e2ff86850b8d1cbe019805b1979181e0568049002918163028f7d0c3605f202bc0570e5d0b4e30d86070b8d049672b8d97024a352a0a0c14105a61d0c0c548f99006203477a872703da1ff65f087fd181d23c62b0859e91cf063c0cb8456919f013464483f50bce1bda45fc61d016210ba00ac0151e0122be00a8c8c915700549a748a7802a331a44fc015236d) (ReplayFast.packedGroup 6 0x157c38846d3873a1b4a394c5db1d651a261b58688888f111c45f412b841604aa38cc6db201d1bbe1b990c885e7019c17946ad86aa3fca344c37911110b7616e86888b774a6c3c645578912133e8c38463a3921f6a21cc497099d0fe649f858e85f7246c3ed420d87f23cb20b8c463041a083c2ab8171072e4d64314802b05f6006c2e243c18782369c1508e8e85f70bec48186ad058a215a17dc20d04120e5c14980bb26b218a47e541718aae118c106820905f64d6414b8ee3073e02ec0b884390dde250a21cc171017610e41d2833f26e910e6377890285f7155c23186290b7610e400d82fa887318a4015820d041e171417dc43905860bec41945c58db64baa21cc439073605c41618903232e2034393886d069e072a2ddc62908c6171405d8719052218a4015820d041e1b6c2dd47199f96250a2e2c463041a082414984630c520e7c4a1839b12164b4c4989197101a1c9c5f0814d185221dc2e285c10b66190a2e2c5b30b8a1a9c63d46efa51e303a356c39708711a96106820f0db60e7c9ac8629005616ee00d837c8aaf17042dd820b041a0edc32d82b08a93335492b44638a92118c09488cb041a0d1c01b88d1105a155c3f088e901d6225c46a83a724ae15f477c4557868e232409488cb11a2118c46183a5077e1e3477a8eed12f6237c9198897098f2f0c1528f0688c70cec2318865006e131c4164463868604a446544398b8216cc10682090526155c9ac435f8b0614d42cd401b8772006a010c4791ca5006e1af83b70b8216ec32d820b0036008408c8439264a118a21cc6a5041a082447b86ad113a3c1c21c88150e320a4c9ac87ab11e602ec31482128d5b194447b46a58db60ec44388128899715cc64884890e51118e6c482a31b290bee16682c511d90b961c5873885030e74633422f8ca640f210ac563202905c60b8890a83ff32e40f2417185ca128410a891f124a07fc105820f02e20ee4140822f03260ce4358909d05f60c163c68eed26cd0a0610a891f08c624920b8c2e50942085448f892503fe0c1410a891f05ca128449281ff02e20e9c14043058d8a1b4448641ff903e07fc7b79073100620344078ef50f5e1e4c9c4891705f622841d38573087607b476c805f027e23e217dc20b041e0ee40d2884f065d0b9610a82e5123e2494489851b27250b96012801302f625bc2d985c50d5a4b9c19f838512fa0ea45fe42158026009417286ef042a148c0ba82fb0996148c4b785b30b8a1a946de42fb85f61bbc17282150a4621742d985c50d4a00940098175041e082446d831085f71bbc17282150a46217419d889107520bea10ac215060a1d543d083bd18860d7c658485d8b66004c01285c5041205d467a47a1860a1bbc17285b3002600942e287a08eab0c1437782e50b66004c01285c50eaa1e8635381731dfe25bc6794755860a08546804305842a1bbc172889106861d541828d8b0abe124c1d48581070a0efc683878c860b0b94377821511220d0c3aa839b060a23923aac8910b66004c01285c50d4e05cc4928eff02ae25bc6e4430586ce0d94377889106860b941d4858117ee1e844ac897d0ac2124c182855c842b0cec37782e50b66004c01285c51a120b94377833b070a257c10a889110ba0e9c92b931b17fa1e3c442868b17a50bee3d0897c842b0ea41728215070a0cec1df878d12be1ac42c088b10926300445d875505f60bf477f48b1870a0efc3c68ef50f421bbc2d9820b002600942e2820f041205d435288b10622499c1af908c92bf48cc172421585ca08541d4833b070a0efc5fe878f0d161d3c77e8be1029a3bfc8b98385077e1e34776895f0af6474a10ac3a90429251e3458946842b0cec1c28215077d236e1cd82fb05fa3bfc16488652276236a684c6a702e63bfc26584b28ddf0b943778349067634244b783851a1625f45fe83a3074e48a44584d0b870a342c492928b05de1d3c1ad911e9a170e145fe92d307460e9c91488a09a1314ac81d46ef841608248694281870a08241df8bfd0aaa4dd43c7828118d21bba683d015180222ea5e9c74f17a5340e634875a9a030e6c6214cf389963dba663c347198d32c6105820d087249641584c43841e08244c2c30b177e0c223aac3a9070a083c1048bfd196212ca172c3a90b8a16ec35f820b041e1d5419d833f066a0cc40bf82e506be0ee44c288a1122e46b47779266930b083c1048c428eab0ea46798755130933ce1d483850412338c5fe84b30d161a4c0a6891719d70d1c1874ce387521d5266dc56120290c16009802507d648fc2a2830502e533563c68ef51dda2fea621c30902de362a620cf75271130ee29485a097fb3c541df47a1870a1e825fdcbc324963c1a5eac51b0b1d10ee2b9843a97a72f844a3c14d1dfd23a6105820d077623a2468c38107062322447c5710df921b6614886c8d5314742c7455b8836096420c44cb8ab6132c442455b82b2055c4894549a66a04a40528549059a0b24416454990760b2c465444d87224eca21cc43911860b244764439857e0b0c4654129876204a21e0c2a5054636720b8c693114104a609486db06ce3e2c0b891530b6604a436d85c10c8a0f0433a8438878316cc2e286db0d4e153c2a38d0d0d5225ba0b8d1530b66171409486db0d4e170437786451a1a19d4675412982520e640b883450785072e052933482e3)))) (q (q (ReplayFast.packedGroup 6 0x1cba277c50d0a5214d4277888b0e6f15e41eb83d30d6e1d5427644ef8a5214bc39d87bf0e6e14342bc84ef0eab3dc440b91c68e6f1cdc4ba473b8a5e14a439d857d0af2259a39dc7c70a1a0f5c1ea84ef12ea43dc39bc50d07a20f5c0ac84b08e670f441eb83d50d2245ac3dd44ef87ae0f4c0c284ee8e5f1f1c301472b8b0a468238cc3951ff91bb62908a4e8db30edc11a82b10a920dc419d903e8d4b0b544b9469d989a3ddc172460787aa0f5c3bd4267840a09dc1334605850642dc74b46038d6e13b22f9c3931a2917462b28f6f0fda05344068fd12111173e2b186f68b8f012496c81748b87160c16781f8825300fc09445c1876e0d2c90245b387520e1c9c983bf0d961b448b893668b4f15c42c845a5832648ac0e68101020a05b22bac3ad08fe19647db450786d23cfa26bce4709be397a262c0db1f8d128e08482b28027004c43644698026222222bc0130c0d10de00988e685a7004c169443580261812207c013131101ce00980728743004c2e143378026115a00ac01300290b9e00988aa859f004c44f427f80262252118c0130e31068e00981a282db004c0b6421f802621ea104c01310e5072e009869c82fb004c0be41718026171a014c013005104a623485d721cd00de83186f280370e0c2a44013846205c4009821f128617042d98209119619143178ce11f95004e10486a5119609fc36d801b00263cf2012c56306bd004e09480371076232c00980250412072c1a7834710ee242c1d0817302ae2f8c6e086ed1b7108c610f812882e30b240b8421f84ea05c2097ceed1dea15fc09781ea841712249d542018d6e00ea0bcc76f10063bb48eb41438e1a39da097d1b517d5049624985230a0d048e1dd85c48153087c61e40878a5240e2041c6b7235a146436c406180f23e3202cc05f0156425a01dc03b1141015e16d91f480a316f4323403b8076352c02b80511c3500ee02b8e1b059e00ec12a8e2c8077015c70d805b007638ec01980591c1201843b887731ef60cdc3d288c5010e398c0d581b9036636fc6f38143081605e47248e7f1ffe3efc2e9857507ca41b421384a319c9018602b8e1b007638ec01980610f2e1e7439988c51cc6102c86e8e4880c3016470480571c36016c01d8e3b0066020c724840b1cc6419c72b8e7f015216942e7823100c239d2054c03b1c760f9460c8435086e36fc73a85a71ae1020e02b90291c35018614f80571c36033c6c840598106015e01d8e3b04a2352c019824f1c5a092c70480570e5a3dec7b984690bde015488484a11cea09d40308e7e80af02a46df803b1c7609446a58033049e38b41258e090416015c02c8d971bce181c72b87691ae102a601d8e3b04a2352c1278e2d049638245f98e57025e352a030d04f1d0500ee44e8e6d007610546a5405184ae0b3a01dc89d1cda212401d889d1cda014470482551c5a01846f3824b1c36104473181bf041202a46cb86071ae2451c89c40a980a2382444e8e6d0496386c2088e6304aa38b40df8ff9024644f43b94061913a39b42088e6300a238240308e4909ae092c70d4061913a101c7364051913a39b4424889d1cda1044731805d07ee00c40308e1b00a2379c33281b5010e1cb43958f731fae422c1fd85f31cf602a46cb845f1cad02a615680cf0bde39d2028c0611c36082c01d889d1cda1044731805d05ce10c4018807f00a2050c18f80771c5a00a447a80a90e5a1cac39b8f730e76395c2078d97024a117c10080ff0b4a0afc7e9440f8416181c6b88d1f22210b9e041803b113a39b42088e63080e39242358e7f05ce093c71642e78baa00c447a82e722590b3e0308e088107018470d403b9142212472b803b1b2e018c6df812708be0fdc20a84111a96398c01782cf0376386c041872d0e563dcc7eb83fd07f61694332831f049638b487d8e088077103c2038e490076382420a8d4b0496386c6df81bb005e016c8a380868077395c01d840f8822398a01dc0611c3614346df840f007610542038d4b1c9204bc0dd91450fc61cb473d8f73055a093c76b8e2d13260afc611440f8c06082c01d85dd023610447318415080e352c09e8e49037601743f185d1187239ec73a8e7f0c363224225869d0c8501862628d4b00c2392472b8677081e39b2262c4c51cda225c71d85d700b6395c09787550e5e2f2473d8431086a09d40448e74898b01847248673098a19bc73a829f0f3639ea44bc8a100c221262038e48898b016c2628f0d112d018642480611a95212672b8031114217ec03490db025e39ec42485fd0e5a1cac7b98f0d0bde08c48358e74914339b444ec6771cad01860308e56912f00c42e5872b0eca02141658fd280c3018433b8e6c80c301846cb889d1ae2010483a81310eca1e5c8108896913b1da444bc4151c751d5609788491fea1d52448c54d0a963f04813923e862b0c7c18a814a9113076c4399380910b30a47bb8bce90e30ea42b892dc8b7716ec92b486d876e09a415782410db60e7c436887303b64a7a436c39f0db60edc13493811f5e2eda432c0a303a9217619f83f889bb13743bd484f874e15cc290858f14d21f743a7884f10af0e141fc484f835e3b6a419cdc5035a3542416c577270909fe13f802a850f019c143481f8a4e33323d0c57123a919760b0865c864b0da4192475580b64142107c20f120d06762c2819c8e23) (ReplayFast.packedGroup 6 0x21ce3c2886d8af625aa433c1a50332217a42cc56f08dd213623e858a90930cfc49048479086040401441f5877609fc0fa4843820a489a41dcc411e5920e634587468f931adc3e4483587ae0f542bb87848f930d0436b472f829a13ca27ac3d707aa15dc3e484f487a70f5c1e983d50aee1cba23ac3d708e920b6380876a88eb0f5423a47c39e0e1ec62308bc28ee31ec43ab8c108ec742fc5f047379dfa1d3c5f089470fd904962c081248e671a843a345d18ec6138c5f544af87ae0f5439b44758afe1e1210ac47908d900f601e83bd100e08542c186af08ea25d4257856306be4054445850d0f8512be01e83bd100e11d410a84af12cd11d601e83bd08ea1c142d084ef8a1a1dc223ac2150b061abc01e83bd100e158c1af85d10ee1085601e83bd042a201c27783d307aa0ea445a8577235a1ccc40c885f0e4a22b4328847501d64c22403c529010e3a542d047338a321dc2257c2150b062ec41e983d50af612bc4828feb0cb22064392847501d6201a257c2150b061abc5d892330af600f41d483d707aa12dc47e8c4512e9085627782150e66209a10ac82d095e13bc10a883487e30fc491d4215905a085401e882d095e20e466d895a90730314667918b11251dc61d48770906b209c10a8858905b00f428685290a5e14d41d4877112ea1f0c44548238d2a0f3a3e1c3d107ae0564373910c8ee30f5c1e987708f3b1adc8cf91ac8ee31adc8d68577233d12be39984ae8ba314643b844a987d617443458c630a8a18a42548fc08e670b3401e44b78ef620ea257c4ef104e160c25786af108d12be01e83d707aa1dbc40187850af6210a01ec4af096e326c01e873310b2160c35788471092144428f884d1806208a399c4b70b0612bc35787330f3a15ec2bb896112ce147c60188808f3b12bc25b8c9b180e03ac2c18bb10e6614348e287c307261e723e1c3d510591cce25b8583095e1abc5d88c0701d64e940bf8c9b07aa1ccc29491c50f8620b6482897112b6196440ec3ad0f8f11e488747c3895e12dc64d93a502fe160c5d886af0e661f0c2bd884912c11f0e1c984b70b0614a48e2879d8d5e0f5c1ea87850f3a200c62c473387ae0f54399884911f6258439bcfeb0af645b2399c3d707a60f5440e44b789de12dc45e84af007a209c1e883d70e6622cc348917310922024286851f0f82217c25a80a3029a05840eb8353114512de27784af07a20f5c1e985630e021724043859f0b421a2c45a856b0d6e1434297853509da22cc42f87c70f7e12da257c03d107a13bc452916711de0f5c1ea84af128a158c04389370aee45b484744af807a20f427788a50b061abc49983d107ae1f0c43c853501461a448b988090f8212d40a684af039e144439b47c389de22942c186af126605641e883d70a3e45cc7ee84b08f371a2c372862918c51e1e3e1910a88f71d3c7d3403d89de1e1c23d803d117a4e940bf879b09de22f42c183d707a60f542b091c5010e143440ec9870aee1f24416479b8f0e11ec01e895b090e207201ec393106a160c41c8867238a1e6c2bd803d1291219e286884987a20f5c8b986911fbd20e641a85830d5e4e940bf8839007a253241cc6af07a615848e280870a1a25d441685770c0e1f1a41ac4ef07ae0f5439988b322e6200c3c2857b11591cce27783d707aa1abc82f856b116a22b43be86b710363d1a23dc787128a24b42bd83d107ae0f543c287a90e6624a423d88348e6713bc45285830ac2166c357850d0e6624ca417c57b07a60f54328924c807b0f441ea848700791e1e4178787125920d6062843e8f0f0f5c1e983d50af619442408786905f326c27788ad0902326c2778c050c521c0441788a90ed60b2c44c482f8af621b22cec52f0b3920761eb83d307aa20742bd86510f0f1e1c236481d87a20f544b8803d12911cde0ca893689df1cdc424870110e6207441e887b125213bc49686511e0a3bcc81e881501d605fc3a7882f10f2028c61a8135039e233405d814d071e077a417c73710921c0440e8563229e021c49b481d903a21cc39b887b09de25244218c350592235a27ac3d707a61adc27a481d87aa19441e9857f1e0a2064392847501f620743c988730e6e158c36d84ef0592166c2a88867106a20bc87490a31071219e39b8563010e194478282c907aa0f4c2bf88190e4a11d4075887b09de4c2440e879310361d841d78889186a21dc4334873875e0f5443980ef0ca212048874895a6da48ba444c87d1766254243dc87b0b021cdc2b184ef0b3521ee43d857f12ce471c303881490f715fc1e983d508f23c14328918290ef0d0c41448738e6e13bc166892d0e021682436c3d707aa0314889484989de16823b1c3d707aa1d8a41dc81523591eee1c392568f4b3bd43b0878d1036495c36591d28ee715842cc47719116144444347378e6e1dc42bf83d707aa1e143bd8803102a1dcc3f6479d929a0e4c3cdc3d707aa1e148bd47978146073a3b9c6c317d51dc63b989708ec741740f547378e6e1dc44c384ef0ec51dce2be83d707aa1dca3b1c58112e2166c726856108f2256a090c3d707aa14fc3b1875703da04840f241d38146074a3b8c7370ee215fc1eb83d520be259c3b9c77d10363c123b8c77307ae0f543b880870ac215fc3be894d101a46623b9c9750ee315fc399403d8c5a00f239dc38720e61b1492b472f8ef6)) (q (ReplayFast.packedGroup 6 0x2a4208fc715023e04b498c485f8fce2e023dec2c7264d1d8e13c87630f7a2eac5629299175620be586810d25022dba3dec82f16891ec67a98fd88ec709e43de87630f6229c42b99299145644bc661878b244a1a2c3148a5b0a1a318c17c47b187661ec413485732552214e2908bcc8f6315cc3d8884b8a424892424cf5312ed20f67a987dc904f2a4415e8a808f7b09e43b188270f7a28ea413c2790ec6209c3b18b470fce2e8a3b1c5710ec62862090c34502411d8e8a98762906b193c62a482f958a1f9c5d0482788761f6c3ee8ef51dda3bf4648926717d63cb40bf86b110de2c6a3dec53d0fb6208453147b18f6210ec3dac34525361f6a3d8cb0f15c622e421d47899e5a2c6a3b1cac7153e148444b475f8772170c05688008e8b196423b91808e6b15f432a80fb1f521d7c668468f8736086c16a89848c5714dc732427984f215ec4fe44af98b2120c153d30f101909e61538279133d0a9e15389b30e6a462c5024279854e26cc39a8a0504f2326c4f7838506862e6432889fc84f3281c25789ef04f227141d489fd1eae205496789e30b53086c63442798e6a281415389b304f2462c4cf4279800a27f41d4839310962af443b83430f1a2ff42aa84b317321a3c346862b04f2053c32b85a8895f281c39a8a05054e26cc2c18f1122a612ba3a1c34307f11cf68ba8f7517a91cd615389b313fa3b7c32885d108fa1f6c7db89ef1dda0eb47a389d50da31ac477546c388ee19649b146078be619ac9b145d188fa14fe328936289eb16443f2879321d113be1ca82d5068a4d7225ac47d27550f5e3a78efd07ad12be4cf915f13c511d63c687db10060efc2c786d120e50a9e15389d50fce27f21ebc00507262f840f28c59027e00d439a4121872a0b545f3812087ab0b541a3903e87a308d45fd42a787a20a9c4f743d187aa281c8c4870107a228121eac84b2532271487789e307a6074e77a926703a62f0a1e9c74d100632bc8cb43d1a38627f2168c92317fd0a9e16492e11389074e002869300be457c7968f6f101a04fc0ae87270316303c824874282431d6c40a8beb01ff499c01ec6b102fe21ba004c3ef245d001e29981d2800b00f40048007000a0f5c1ea8571247a0f4486b88150eb61f742c883d308ea06ac25784b509de3c1c2e883af1786499c5f5846102fe1ac427a818b07620d3436983330e8a2464168873d07161e2409082a701fd13d61eb83d5007a48f440a84ef0eb63c1c2b887dd0b222f0c23084af096a159c23a83d321ae14341e88757103e24449c3814d069a33c2277c4af096a159c23a83d3007a0f5c1ea857121ae14341e88757247a1f742778c03103e228c9c3814d1a0a0d344a788a9189a209a277c4b5095e11d401e857107ae0f5491e87dd0b22435c28683d10eae4e2445a889312a23fec78889190716224225ac4af08ea0f4c01e857107ae0f5491e87dd0b22435c286877d101a0f443ab84b509de300c44f83930c0e303c3f686e52102053405d868b0c524dac7d6938912a113be2578475007a15c41eb83d5247a1f742c8877d101a0f443ab88bd0726181c60787ed210205343458c7b115112d601e857107ae0f5491e87dd0b221df4406875b102a435c7838bc317d611844b886c30fd912be23a83d3007a15c41eb83d5247a1f742c890d70eb6205444c8c03113a3c1c5e1846117aa258223ac475007a0f5c1ea857121ae14341e88757247a1f7444393891116124c257835903c6053491f8881120221f2257c475007a0f5c1ea857121ae48f43ee93891116221c2c8850d0eb6205437e885f0f62220223ac03d0ae20f5c1ea852121ad0f4e01e857107ae0f5486b83d308ea148443c43d387a611d401e857107ae0f5491e87dd0b221d6c40a88a51e0e2f0c230892c87b314340e843d3807a0f5c1ea857121ae14341e88757247a1e3c0c984af18160f641e944af807a0f5c1ea923d0fba11d441e8821125911d601e857107ae0f5491e90d70f1e20541c283a926ce1b2c1df43d391de12bc49643d1807a0f5c1ea85710a7d0b3e13782ce807b00f41e8893d07a6223443b803d096a1e321e9c03d10da0d3c01e83d311fe11d442980a109de22dc3f3896a89df00f41e8893d03260ee491481d509de260223ac03d07a20b0449e43d3807a0f4449e8385076e08d423a8853021a24841e9833f116e2e64974864f19d911d601e83d305d622da1e9c235007a0f4449e8385207e152416a884887a30f541eb803d0ec622341e98c03116e15fc3be881b106a200c1e889790a4e0d34678816f12423cb44c58399200e0adc47f43d388ea00f44c08763111a0f4c27a850d02fe028c1a681d48ec700f441a874d185221ea303c3d707aa1d8a23ac03d10a600f423a86070f6a20bc4b54475807a21b21e8c03d08ea22340ac83d107ae20d43de851f096120d601e84b587ae0f544394475876200f423a8ee5124111d601e869502c212d423a87bd116e20d4601898091671a2c64648b1908e07ea30ec61d1ef922b636186e2896b0f441eb8161096911d61e883d708ea4502455c585034607f2450c3eb10cf1514227485f90be15c437d86b110ce4bea44fc515130d221e2908886913b146c45948998a2a22622e8c3d707aa45b42e848998a3625d22e8c3af0ba1221e28d8886912f22e42c7489388ee259a444c72510323faa43dd1531241) (q (ReplayFast.packedGroup 6 0x12243cd8ca7147521e649d880b018a217e6538b308ffb086c79382970dd2334a028c5af00a11f362de85b50d7d04be11e812e8f130be45d38a6e8bef08d41a792e485e31f34178453d87d614bc20d42f18ffa1e2405982790bee462c52988b30a7a0e7c3a38641187a1a2c79b8211043602ec5a8838b02ae0d047b482f085df0d6c17747fd8f9a1ff2424c2411e811ff613c8b790ffa2aac5c0882f81de15f48a8865125f91ff613c853d105e2e043c4827901662de42bd865103b21b6c8518b5107161ff460a482f916609e2413c2f90c551ef628d8b068f670b6c19c478984f21e241668b8c8f1309e424482cd016609e42b8922115de1e249c58b788f1309e40598b8110421f6c3ee874f0f5615bc06282e50e2e30bc3e7842716a218a43c29265094a2e1a3b1c7b319a1062e0c583138626002a32ac571244117de2fb8aaa85831c2c72c42bd8c7a18dc0b842378caa3342059c279046e02cc1658b0e816702cc9c88849046f09e40598237057a0b0445d83b306ae47cc1b08363046a47aa32bc81305610b06160918b069e08d432b8387058e2a041ea8549067e2b8a32bcaef1556485c94d874c8b4f0edc8f0453d859622d2160c7bd116d0af60599391057a08dc0598279059a462c9708aaa857b09e415e853d05822a4432b8bc30eb6340c77e87888a7b217c59342bd90f208de13c88b9105e09e4059876311720af411b847f0b4d0af629e8b0d057a2d1229ec8810a7a0ed47738827057a221a45dc2c505962b5245cc763272202ca45bcad505822bba3b1c279059a1d8a45ac2cd15dd22ce16282cd164d22a61c581e4914b16bc85648a3802e403244ec535238921ee072887390e635ca43cd18b0165217e42f8aaa90db0fbc22845a787663b94580928116c508de1d98ee50b4e1f743a78efd242e21e2093c127046d1d8e5c680b304f21d8c5c68279091221ec5a88f2d101a1ebc436487b90f60e6c0b785710b221f7477e88b30fd91d8e3b18aee904f2b549408b1a8a7b2274413853c913f14cc254488195aa488c59c482788fe209c5808881192122762b988268a7b164491087db0a7a2a023c4c21b0f11195e32b8a9101e22aea440cfe7242d21ee5c3932b110121de1c885710e7911ee626847b0fb921ce06280c315f1202e2449018816709e405982cd05960b145c78b0f25aa2d1a3fec0eb1839103e2078a80816702cc3e6c2cd04f1099e36e8fae800b00141334059800a016238ec0050ff9002e002800a8e37001438e4237800a1f32093c0050e3502ce09382790166294c439880b046e0b2c5154237846e4a6450c423784d20e5c13a8431076607649d28f4514c60c5c240837d00ce32ac149844b1bfe08dc659480b8166296c13c862d018a465c40587ad18ea298a439c0b314761b8e1628278816702cc4394553a14e06a2207d151160102ce09388770166103c13c8c490aa61b8c5404553a53243bc8af8a9e881f160c13c91c50d5e21ec28693a502fe301c08581d9076631242408c4f113a3dbc6da8c9d0d16103c0bb804f0676154a44ec15702b22da48518b0691130ecc1cb826920ee3d1243dd13b17391b8e08b887a816721dc13c812701660454330883f11121b8c89d8ac0816707642c183b5180e4e94645800f0166198441f8c5b0e3240bc6dd815702b21abc5b4487784f221dc5b2915f21de2d6a43bc279024e227c85a889d03b2160c1da8c0719fa198441f8c8b18b635b405980c50e3221da44fcb65166122765b28ab49133055c0ac8b68818f0394063487390e6049a445c7050b3d21ce13c887316f244ec5c388898a5e12a2439cfa7018a18b43a987ad18ea2e023d3c1b51bd11b8e6ca865781da03bc59c45f7822e2e0220cc4190c163212093c1270f4d04b632b86f90bee11b2093c12d04f2049c1668a52824f04b44398279024e0764384876318c2222c1dd84890dc622242d387dd0e9e30a485188938ba22d8a371c76315de15c41c986e3185222368518b5091170b3465f8b268dc71d3c3ab87dd101e31342c78b790a1a1b8c9a9488995de2c0455e882115c61f6c77693670d62331a443c575160121ce096884984f20b345c7412d825a1e9e3d38baa8f63222497847a784f229bc086915f16dd1cbe2b78a62825b21cc09682790e5e298c9118821194628aa397c873025a049c13c83b503b21cbc23f88870ae214841cb87b08e5f1cbc3d3839710911e9e443922322be2b8a397c3950e5e09a492982f3052a1e9c149472f910e15bc911882124361f749ca874f0d161cbc5f04887960215c44254881854e45ca43ecefd235121ee6248b0090e709e443d8a3b10e609e243dc7030912260c3cd48799e5a2b8a43bd15f16b521ce2ba8a6290830e349d9479b8ae216443ee874f194e30a458d471589121c523b1c57104151c566538ad4825b09e4538812d0e2a15c487788e116e11c5623f8ba2825b09e45a385751745049e13c8763024e29bc5c68ac5021a2dbc1d388410f1a3bd463e8ba0824f04b43b1827910e64e9c531871504f21d8c439812d0ae209e4303843b0fb63bd40938bc2825b09e43b1812d0e2a21cc2b88489041616445778f9f0fb51b8e3cd86e290e70b345554715958e1d8c13c812d0e2a4b845874715858e2e3a096c12d04f21c545938c911dea1f6c436c82117011c569d382c1167104b613c8aab0582) (ReplayFast.packedGroup 6 0xe7410f86f292e711f42418b7492e3174458b496fa3862c8a4b5c3851db606bc92b496798222baa4b0c7e714b1257e09f80588e8309ac136842e80171d04005495b8b221f7477e919892b303344de4951875231924a6cc11143d25260ac8b4e928f0824793494598b23e6c6684943875a19643a586fc927f194c4e8493d858a0b2c566493b85962ba2319c9f50c66270242fc85f13d124de1c5903492671494825490b8056242c9c0493193b23cb44e5492d8cb2277a2fcc64d0bf124a61d689258ca624862908fb4923f194c63f45f991f605dc2fc4919872e3ab232fc9190cbd23d60b882bd11e917e67f88dbc846717e4119491b8ade466a48cc26d19b9243e1d882668dd71bac31b915c921718a45ee46958d2a2b0a179c2f30525240e3288a3691bb124c46e48f78a82414a402c66f1ca508c61188397100a0ec41e144018a4a100224ec1770939107e2d88f268803072c2008613083d189e2b382bd0dee189c0e5449986e209b419986bb02e10b7624c82dc91bf11fc2428b5691ab106c210804d11ed015e0cf805685bb1aec16e48cb90d20e82418c613039520161a582308f9f40cc6928d3f037a35123b7c5ab218d1db61b8826b267d11be1d98269072e3dac237876d0c8518e62f288311d6d179633586731d7103c610d8cd31e4d03b607680f1142911be14c85e505250f3e1338638860f2a5454388cb15150b0640283071f2108c69c782310f9e1f4c1e782c113e6244c1c9846f13d10b069c782310f9e1f4c160876e8f9f1f3c9c782310b0e22fe80f8c788f9f0f3c3e789cd13d6216623e8ca68f9f4e3c1e7876f0ed6122442c8e650a5a1f3a42cc51b058a2c9240fca4f022e2842255c39309551f3e2c987dd0e9e329c5928b2b17ca28ca3c8c483194d1dbe9c783cf11663962255c8150956206a39dc6a91eee2f9217dc2fb1dbd1cae2b3881e89eb13d44858aa689eb03bc0788a8888df4ecc2b789ea879f4e3c11883cf18c231e21e7c3cf0a1a0b34237938f0ed61494330863f1cfa48cc2b888d50b1e1f743f28efd0f261dbc39d82a513b1035635680d4879f0f3c2c3846f059a08c43858e650cc239f428d84f50a7305bc92444f593a619644fd43cf84620b34237938f08620b7c13a8e65119a146c8e783eb079e4922237c2cd0b0e1c2c47c8e58887b05a491f42c18862124c250823105be09d42c3870d05810f3e1838e3d07d2382a160d1cf07d638f41f48525247e0c1c70542a78b0e0b02118c231054e276c4f583cf13da3b7c3ee874f0f563bf49c3814d249227a421384771e5a27cc1cf856724760f8421e8629271e3df21e7c56f060b14e494542ef8ade109c23b846e854f1744153823113be0e0485782ef0ae226bc92b878f0f221d3c3d78edb0b22053492488f885df08c44ef82a70a4a124c2b88bef133640dc358830511bd0a9e11885d113f6277c945874f0f1e42bc177917c846313d415383cf04621cac41087dd0e9e0b949c3814d24922f7c552472b954e15cc395874f0fba22fa395c2e5270e2dd430ec14d249108c61e78493054e13d40ec8585046211fc41087dd0e9e3bf41729387185205349248a4d12fe0fdc7968b7d0db6159c2ae842525563e62118c48903b213d415383cf0c3a2e1436d84930b0a159c2ae839f0a4a161c5f88a4f12fe40dc305870b046118767968913101a18745ba45398e9e1f745ea43cf854e13d42c383cf10421f743a78efd2516240c796938b17150f3e5bf928b0e9e1f7445e858f0d2a14e41e742a789ea2d3423f856f0b221f6c3ee8ef51f0a1d3c15387cf16aa1b6c2b3890f0a4a124c5a681d90b0a1574212912b034a03ac42c872a854f13d41538b4e921f454454b42a789ea2d3423f82a716aa15bc2c887db0fba1d3c3d58717271a2d2a3e7c9131f4e2d2a38bc56f018a109c38b890f0f9d245e3a7878f21d113d6244923309ea047c1c28a9b10421f743a78fef1db62a640a69249153a442c507852d069e33c227ac57109e9187639382e4854f45cc28d82a684631874118485987ee2162489d1cf177e4922488caa925162a5a485c0ed1645241e0b084b2920b15c4991412384d2048a481c2e5270e05845bb48ffa516276a47ecca713a5230e0ed91928e27075438981d081ab230c06a802891f72f644ce815713c123e623e848313e923de2ee83f491eb09b414c48f3874e45f2477ca0108ee27e2476c573262d23a605a842e91cf146c59241a7834e067c01448e5a05a2d543488b4e91c314844cc48dfa1d2277a46dc65119a1235e3f38a0091ab15c42c787db0fba3bd477e8bc30edf26c44d5876f136d234628d89b0919b146c290899c919715c442048c985aa0ce231fc90d2706273231cc63f0c7205c2461c8c30051231643485c4918721a482348bf8912164224dc01f0936457245ec51b16fd22ee290851b14c122e616d85c4916f045c5ba48b58ba22a6a459c47f090a2dd2443c51b1551220623e89ae90f349bc4d7485f88ee27aa405c293052e17648ab479b8e2a0bc48d182f10e2a02cc1cc83c704f21c54059876b0f361f4c2c3880b10f2217c6268ca70fba28ec59f874f0c951c5613c82f101661c0438a888105962c3238ac0b305e2324c13c82f111021954515871509122fc48778ae28cab122432a488185e24b5417880b30e0209e444082c5168922069c891530f37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269c5b28a948b6709e438a879b10f50c1e11a84a285470c1c15185b30ada145c2c787dd1dfa1f6c7c28eed12e633ec3988b2312360424168801315d51cc621386510e623d1a2d9c56d0a2e163c3ee874f0fb63bb40ec82d1185216cc5d88c0b22a6153c444895d15bd16ce2b6858f0fb63bb467d915312ba2c5a256c32304010c1e15181d9003a15c4183848305a216446538aef0fba2c9c3a78bb11852153c4464307854600742b88483194e2ffc3ee874f03b20b4461483071762302c8a9854f11122b8a183d15316350a8e00e8571054625cc2c887db0fba3bb47c2874f18220c1c3b18a79154e33ec4ad865115122abc5d38cd0860f2aac7828b8085470a8c2b885170ec6120c2c587db1f0a3bb48a984ad084e3d1c32890d908d90a8e1518399003a14842b8858f060e1f6c3ee90070e9e454c24185b317e22a7a2d9cf9f11590c1e2b8858f0fb63bb441f8fb51e0e16ca151c521003a15c42c787dd0e9e1f6c7769153090633ec151830718522a7a183c7dd1dfa1f6c8e18f9f12990a8e1518306929b2c047dd8ba29203206c23b918c915b30a4608834515c51d8e1d78c0c8b670eb454842a98d6e4e0a00ec763003a0aa452685d114b111d61c383a90ae24e4c2d984750f1e3bb477e88ad26cd1d8e42d82a90ec608c400e89e915d2488c5ba48e181d64b8a429cc2916951fc68e18b748ec71d8c154801d176e13be42d8aa485530aa400e857109de08c44cc8a250f6b122491044ef85522534665801d1426470c52c42a9929a1ed400e82a9199608c44698571091216443ee874f0fb63bb466582311e8e1ac491088e117410aa600e894d0f6a332c2b884ef17de27e44ee86db05511fbe21d8f751e351ed64a6801d0fde2b0442985210ae22fbc2c787b516ad1fbe4a6801d0ae21fc45d989830fdd1fc62c387031766240455893990ca21f743f88fb70e9e29ec1ac895703c62acc0a686a109e52ece29085930fb63bd4776926717d605fc5d986b110dd2ece78289b397e22d5a0e9cf2d03a6200a429c3af0a4224842308be88fe315c43f88852930f30a44ee492398522a62476c3af11d924065f88a988fe315c48778f9f0fdf2fbc54c47198ade248c48042a983b244ac0d28719055221fa3efcc2913750076919801c8ec716145d8894c8e8715c41d4874286b70e1c9d942ed814a04f200ec2ed003a0d6c33cca110ba228521adc94d25aa00741768a0b0c62033450a84830ae2194461787a90f563bb43ee87ef1e8e162c363867885db0d6c00e82ed0fb61f743a78eed1e0a261a1adc01d05da1f6c7cf894c85db15cc652859084fb49bc4e0401d9766007413e8485054d00764a687630462007413e82a5890a43bc16582a484fb00743ef87f10fba1eac3bf87db1dda1d8c118894d134a26bc31884831e8e3d5c3288c2f0d620d641ad867904fa25f436486c105da26a200ec9b3090a1d8c11880e5003926ce3ee874f0fb63bb43b182311e0a26ca5efc3b71ff92f7623b848513652f662e88a7c97a70224323827105612f36081810700512f2611a90430fc12e9e0758012923746645c2476392361d8c5db8bb30fba1d3c9a18343174d2ede4a6843b07a31f6c77a8eed07a12ece2b88bfe923725343b18587203e1c2c9708c5f21464b7c971864f01d615c45ff87db0fba3e143a7891b14092e9e29085710b1e1f743a7883726851d8e5d3894d176e15c43b185210b1e1f6c3ee8eed0e9e30445d9897d0d623d1c53e476387660e5c13490ef1792004c075810708d2171413382db044e090c62a864f0a422fbc2c7876315352f265f78aa2976f25341d9843b0fb61f7477a8eed25521d3c9338beb04d230a4608817f0d6221bc5dad1c315bd2ece6148c1114ed2e9e370894d0b0e1c0c8d19169072a1b843248e7722be21823a5c5710e961be25d0cc2915b92da67bb895691c3069443744ef91c215c48af858f09de2772469c8f913ea2bd44699398958b2ac42ba89ac958311f4558494d929a2b0451a8b2d08fa4e643ed8eed1e0a48cc5454ac1875a2b0432c8fb712423292560c3ad124a2962537cc291629281e290851b14510a8e2c38703130615cc2c887dd1dfa46641514a05953630a450a44ad953612b450a42a594ee2fc450542a3947e12b458f42a185420a941518d9a9317262c21749fd8c5a18c451749ef8c5a18c454249e38732275450684ad150e0ec493286a1068a0b54185862900560a1a113c209057a0a6414b826d10d2089c0b849d58ae2329c1688a74929b120c4a649879822289a4a6c987129926ce60889c0929b1984118857113661644290894c936708c42c987dd0e9e329c4b689b2929b1f743a78ca7129927161d68a0c93673044568498b8c4a0df21f8c56707e1261e919898b0a42261a4cfc56f1201262e91985930fb63bd43308e53131603ac6538bc31311262e72686611ca604ec33784171c9d26263288a8c85433a241508da2930f329c4c2ca0d1303470c51b497f8a3628e242fc8b310bd1d161d6874491431594450493d859a24f248dc4771235179633a85e491f3122447c45f7876e17da25ac56f0969172e2e582168e330ec438c45c38772170a3cdc2310f3525f61db8cc685e73d1413483b327020e5c17944598af611624bcc3a717690446287811092ef0e9c5344073873601ca354cf770d511d0e290874292eb) (ReplayFast.packedGroup 6 0x266221fc62f232e200c21f82bf146910fe776916708de284a15ac76d018e0784324843f0c5a0ad2237cf070ce2394221fc62d23321e2c7e580cb1006203477a8eed0e4e2f841798a1f1fd6289a179c86302360a7c8b38a0b24ce2f0c782895e856b03946b580c5019a26420f0c1e1056a266496a82c514690ad606381e105e60ad421f8b65131e0e4c9d293070aee069413c443f96ca264a179c2b505e6031a180c65312050bce5b28210856b031c0f082b51e8a242c13483b30c5a0e5c5b28fcb131e02ec9d28f6b0e1e0a4a15ad299018d07861cb80c703c20ad451a896122f2284a15ad1672532284a0f0c0c703c20ad48cc88031dda3e14179908f1fd6285453181a527490bce5068c07146e03ac2bd88da856b031c0f0811b042315fc316839323323f2c9838803101a032c4358ef51dda1c9c9338bc31e0a257c5f041e18c5a00ac1cb83b304d2459c7a2833b25320e4c8cc8fcb101202ec3c08f6b05e60a4c5078211050e1a4c7ac40c794be07843248a2f13fa0ad406389a2856b0ad415f8a3e856b459c94b8a1c83c3297c0f089a3056a287460380eb090e299c9ce857b084e443c1ac8c14856b297c41789a283c3297c0f08a1d22ce301c533939d147e03ac213881c83c3297c4c38a5f13660ecc13492a90f521d341cb90070afe297c533939d084e3c14779903d102a2064075877b0e4a406c237846d1eb63d7405d84e7056a0784454843f14e20a5452583e1094a0c043888a6c905f20bc53349b388f2299a4c3ca3f0e6a299a38ec13f0e391eee19d87ba927b045c5334923859228923b6c76d14ae29cc16689a3059228bc4918a1d22ce0b0c51f492385864b8451f476d924624f43b68a4c927b1ff41c382cd18b2200c776926f1335248e4918a55149a46643c5880314463bb449e8a1122ce48cc519908f14a524f67768f9f1e1228ca491c92314ba0b24512893d1426459c1618a34927b0b0c9708a3492470e1c1d4862d18b20b24401880d101e0b0c77687270f2649bc1df833b127a3f2c0f180cb124524f651b916702124b8c51649239dea046c491929b1429248e506886b24ce257c5e148d382fe04923fec2cd13311db65b28996838706140e18c288ec712244e7403d8ec600f41518bcf0fb63bb435b87a11e8e2dd23b1c03d054600745028b78807b248c3b1803d054624f41cc86db179e1f6c776898718ce1db435b8f4711a51db61a283990eda1ff24c3cbcf0fb63bb43ee874f130e1adc2448f47136524f61cc8bcf0fb61f74776874f19f6454c5379007095a302a491c01d054615c42908bef0b1e2d6c3ed8eed19f643bc5984763854624f43b18bcf0fb61f74776874f19f6248c8778a8a927b0a8c2b8801d1279214e23e865109df1adc3a5403d803a0a8c01e89d5179e1f6c77687dd0a2e2964277885b16f913be77e874f03b233ec78d84ef10a62c8457482d521460e6c033873894b30a8c00e803d13aa2f3c3ee874f14b230a48a98b5e94b32f3c3ee8efd0e9e1f6c77685870e064afc67d8f1b159e47945d04a058ba22e524eacb9b140a27545bc4a05972a11f476f84b5194e1f7457c93a9166113be1d492f50cd63ed201ec2a3007a1d8c5e787db0fba3bb43a78cfb12462a2c87784ee807b15c4151801d156a213c01e8b7893c715c43a6874f0eae3bb43ee880f1e0e4a4c2c849d588ea2e6a4a6cb211fd62dd248dc91b0e9924f655a803d875e14845f78bad14d200f45ad493180924df248dc7c51e3d070e0ab81c2878b0d8c1e248fd927a496a456c34720f922361648a74904f0d1c8dc453b890614ec168477580961dd23f9c34521a91f7e0578bde8f7f161c413453b8c6214ea39ccefd0e9e41e238fc34113b51c3e18b82868d4b09bc5ef42cf859e319a31fcefd070e1b941fc862906764dba151c85b054518ae2e88ade886717445b342a58e161f4c31542a38866007415182a505e2145c2b8858f0fb61f74776874f0e7230444de45b38e622d322c6c83b165510ce00e82a3054a0bc42b885170b0e163c3ed8eed0fba1d3c80f84330e72076428b8c2907721adc4ed8f190c7d10ce2b882f10a2e163c3ee874f0fb63bb43b1873913550a96151870f0d4a16cc28b85710b1e1f743a78bdd0b661a94152871f0ae2145c2c787dd0e9e0e6436d85170ae2163460889bb068a0b54633843313861a84932830b0c3e3c2a219c7bf0e9e145c24781590c9648f421984b08e1f0a8c35285b30a2e15c42c787dd0e1e12143a78c2118222722387c2a30b6615c428b86a50e1e1c7e2b885171262163a387c58f0fba1d3c38f87df0fe62722352c4830b661c3c45686a48ffb1ff44c146a58d4a15c428b858b0fb63e1477687dd21de163439889de8d4b15c428b858b0fb63bb43ee874f0b1a329c4e58345111a442c0f188fd029a1a84352470f890616cc38788ad8ae2145c43dc9310b151c3e2b885170b161f741cb870f21de246a387c5710a2e162c3ed8eed0fba3bf4456870f10f524c63ed8eed0fba1d3c39c491b8b1a3d4c4f348ada11e276243dd08f126116ce00e85b2854b15c400e85b30a2e1d8c2c787dd0e9e21ec9a58485054a275243dc01d0b6615c428b858f0fba1d3c3ed8f851dda1d8c43d8483194e1cc445690ef140922b62b8858f0fba1d3c4d389e3018a192c54747398e7222361ac91ac90f7161c2418ca72396)) (q (ReplayFast.packedGroup 6 0x1f4c87e82d5073e09d436d821b068e382c86a830b0d3211ac71e80550eca3c3415a836b115e08f414e85ff04b90ad61cf829505260af406b85ed047a3f1415a8e1c87830f0419e8741873e3ab21e0c3c10f520cf224cc7410ab90f0611b81ab25621c2c560849916522dec55683ad0ca62e0c33087c71d3603ac1e0831f0fd1126611b83a905861262560c23715822ca45a98b3b9e1220543a78c28958315fc0d592b125920b0c5cc8381163912664c68b1c848b0dac1a4819903221ddc24c824510d1065e0cb818f041108de11b8ac1067a2cc632080db052e437c57cc25302792b0619e8237073e47440104237867a4e2c11b4a6f82b242ea06cc0d9027929961d4891494bb02840e64a59875e1adc3bc44c7902a1d6c2634a1b86c2335a0b3c2db02ce46ba4e2d14b1051245e48b928a8f07230c19b46ff96522ab43f38b8289470284789433d89460cf42378af08947128c8a984a3073a1bfc36d8783035608dc2b487fd0c6a319c91582eb19011e0e37f878302120cf42518a5522562e345c186510e16271435b85190fa6204c86849c5971a295438585190fa614dc76444a38946324c37f84a305d627124eac109181606840cd83370271128e237833d14aa2d4c37f89c5021208d43f0912b09460d8c5c68157040e14645c485670e16204c35b86f31d963ec46eb49c5867a2ca438590408dff271419e8af10732474437f423985aa4354185814d0d1608e24e2c33d138a11bc55649c58dfe271464989d4940b14cc63149d5867a0d3c81f8a051705271637f8c930f051bfe37f8a83138a0cf48a98af0938b28b457292f71e0e0e2c0ab881510361d3c3b081df178602ec9094135814a04d237fc46f0dfd1e0e19e89c48dff0cf43c18aad0e1627145c186511de639f481e80eb1eba3d6c0bf87e10d121af437f49c5857e2ca23c1caad14aa453c5c6433d93aa0b2419e82eb021228b48958bc716190cf64ea82c9070a2a0c4e2857f143628b419e878294370d3c581903f140b3bcc1b892a493ab0b241618ad690fb1a848e747fd873a44a23efc0a30269062e0a9818a8f074bdc5cc46ff876e2f22359c09304d605922d2c6b722de423a2bec02902da0fc227fc101014205940e6444181420d3c2d241419dda1e0c5f586b3028108de11b8b7b00420b2457d82c3013a2cca11bc0210afa08dc5c8839309fe2ab4220930705d62ca227fc57d046e2e441c9862d09fe30fa2bec237004215f404e823700422ca41d686530fbe2ab40508b830af6109c1a792330b4a2e3437f8b888fbf08dc59483ad0ffa2e0a2bec57d165221f4578863101421c2c01586db076e0d3c11a8723248e096c2ef8bd31b024ddc025802904523cc43ef457d857e2bc211bc0210afa02744ea82eb046d275608d829f0592032c19f89c587aa2b922bec70b058619848728b3a819715fc1c283a910522e643c78651094e15fc1c283a910524dd44bc84b30f1a032c09f8ef500b207b211bc2c91505027611a872325c60d3c0838103013a00a20b5c57d01f608da0b2c16502d600a24d9c34f2511107e10d8355083d21f60668af0840f123c2888822840b0814103878281df21f440a40ed81da28dc0778a0c930f0ebc4e2492f884e196437f47b79e8e1edc66849038ca230fa278c5770d6e47f427846ff8d6e1bfa46dc5630e02167a45cc5770af6298a435cf1b14bd089611280288f8f109c32887c690c70d1c185481f8ca630fa40ec2c3057e288a3fec653084e11e407d910e8f5b1adc51d470f8abe1342337c66f14651b061c9892e8b6349ac0ba40f184363c9c0788bbf0b6100de8478036896f123c25b40c79fd2474a010c0c7004211be1cc8eac8043008423786f1134111be0108a55018e1b04385870f08de1d4e08480128e1f00841648a2c8d83008452a8a5d1436299439a8a3d05924b845164021818e0084179870108dd0bce38091888043008417986c114460afc51946c185e60b241618a1e85e70bcc5268a230c62304406687530f5a084c52742f3924618f48b380f705920bcc87483d514410bce1c2878d0f1e3bd4776874f18223b6c0f2803505e518f616482cd132103de1648a0a806f499c5e1813f01ee062a010c037004228d41618a4c804300dc31e8a330ca619840108a4e8cdf1f9c527463d8cc218f41618a368c7b11e44b644a5903e265a01bc4a5006e1ff452644a5a2ce00dc9708a12806f031c01b87a90c7a09a42b1890b0cde160c1dd86af094a17140fc86c1062e1ba499d46c192161c3c1cf86f7187a3cdc10d821d0d5603840588fcc8cdf0e7c252881d1c9e1ba43378e551ca61b04834803a8c7b184c31e86370cb64b7a31ec39f076e18f2417d0690d8f00ec7978e610d8e39aa40ec2691e6e228c3f047a9814a023c388c13d08d21c423c0ce4f0ce639423b6c6711cd11c4627382088c7b09a461e8f370096092c80982ae8bb70e7c31e85db0ded1c3e1cf863d0151139e13483b7117100de01b846f8cc20c0473e4037818e158c2378036894b11e4243899a88df396433886771cfa17f4737403784d2317c1cf8f7d0db60af41db8036887f29440b08a40856b43e46f441e183c2084651982cd1325078616182c5132d031e0f080c70e0507860638a5d14e618b492880c70de21db495f8a1b14e6297494c8210818f1db406381e10c920ad4512843f0596) (q (ReplayFast.packedGroup 6 0xe6c0c840d581fe0e742b980d50b1e1f743a7812f1db60d540c8c21b029a4352097c5730b1e1f6c77687a105922b5206acb2708c62eea049ca89152214545dd87dd0e9e3b6c9ad814d0176107c446400581fe0f0c26c80930ae6001459580d50a1a146c5a18539166a2ffc3ed8ef51db20d6c0bf879b0146491206acb2b0ae6064409780d5166a2ffc3ee874f06b60e6c1aa80a1043617d49ad80bb101503561d3857310ae456419d82c901d62b6416a80a1237608ec1cd80d4825f08c41ad400581fe1cac00288e7025e091408d851b165e120c06586cb219d04be28685870e160e742b486f50de618d410f834903321af419a860f0a11001607f812f0ae61cac2c787dd0e9e1364002896f1db64d6c0a680bb083d00162b9858f0fba1d3c3ed8ef501fe06ac21d83a722b23b64164805f070a3b6c9ad8acf15a6050409f815f018232ec30c800488772c841688acc825f161c38580ff073a15a437a86f30c6a087c4b783a70ae6163c3ed8349025d091611888fc8127064426c858715122a541ce82d50d5a1c2c1648a750f3643f410d82450126251a07fc0ff07d30f0c54391c3162d0a96595872105490d6e59582c915b10a9678d8acc81ff0f0c1528985007a0d6c2b9852101fd0d6e2c3884b0a4215c42c787dd0e9e0d6c54787330d4229d4279838f22ed0d6e88583591312248207fc58f075e15cc3ed8ef51dda03fc37d42a587860a941f4843b003a210c01e8a3b147e28d42b6835a88770fa45bc860d01b60e6c1f48a8914662cac21d87dd1dfa0b5435487ed17ce1ce48cb868b05fe4982354ca3307d22cac89d8b248c1b0fa430686a9111918365448a33159a1fbc59543e987d20074421803d147628341d38ac087d30fa42c9c0db0c82408a1f4c58719820fa42c9860d0d53213c27f4593951228cc59286d70ae61aa21f4c3e90b261f6c3ee87e51dea1d3c3c986d7111a3b644b584fe8daf28cc56689571649183623e8a8c89ff0b2450f43e98a4225fa1edc4f513990a962c388fd046209d4152870d0f7e0844250803d08620fac71e83e90436382a152c5870f360f6c11882a487b713645d043c387b60f0c3fe860d09fe2c4c6018b1b0d6e145458b869f8ca211f43a5460d87860f6c3fe860d16264e441ed83c30ffa18345898c031636272c56592170e9e1f7436b460da22a15c44e6860d1642121434f823105e2145443d469f8ae227343068b21090a4884566460da22a18345958393139a1a7c566879b0ada4e2439e87dd164a3bf469c87ec8d3f488c591460d939a07642c386db198215c4592851b244a2b343a383b905aa0d241b787d90d3e1a6430688ae8ffb0f0c1ed87fd14622c5c23e93990fb63bb41e183db0ffa2c5c32887d124662c6a3fec8591202161c3fe870d0cc20f3459147fd946614842c387fd198215c45668b2516d2163a42cc01d007a28d451d84830a2a1adc180874a90971c0c4c1484394660a8c59045b78b6e49fa1e1cbd3148e21641e1939118062f7432c82bf10850f0e5e9884b076a161c5e092bf072e036c57c83c2978321645e98a4717ba15c4601847d12860afc28a8ae2948f21642b88bdf003a00f46528a47178229125efcbd310b2212c5ef8397076a0f0c95f858701b62be680e8af927352f7e2b88bdd1fd6206c23e82bf231a14845104bdd857e2b7a5e9c85907b6161c3308b4d0e160f325e0c5151285212e42c884b17a60f6c4ed939117812f4e5e0884b10b20f6c5e983b5072e3d0a5e9c57516992f0642c8bc0979303140618adc973712d44ef492da4462d32425c84b05521e6a425c859109626541d6892d1241212e5cd85710aea212c56f4bc1858a0afc4dd4b9b973626525dfd22515fd216642c84ff177d0446247850f176e04425dfc85907b6445465f8cfb102e206c7b887af11fa08c417886b70a2a15c42c589eb10be2edc246848f196a27b25dbc45909d92ece560879a96af143c91249718d6e30da42cc85907b624a45278901876a3b9a1edc2c307b625c2450c51512021e82277c51509dd210e5718add0a2a1adc42142a98a2a0aa2260c0bb11410f6e26082c316ae13fc00e803d17420f6c51d4b5789fe2d5a5d0c5210a2a28ea5abcba116ae216c51d4ba1877a161c5d087fd16f12e861de85870e162de436d839d0dea18d49af912a96f3216c23a8a3e9267174459e489b982228aa421c4770e9513fe91583490326210c27f486d820a211c19b886c8e5f15b439744c1858613044e582c715961e6c3d0881b0f5e1b5e36b91868e8716140d2893289830b0c3a184c11135264e23e89d08983130442d899289830ef4598857107521cac0ca89d30a36243442b86b10676130244dc2c30e8611d44ec474385862de43a182c715a20ea423f889b0d620dba3a1c385058e1d0c50f4b9b8aea29125abcb5727110f6e2b683da96f30ef41188b3185e215b459883da96af1f6c77687a096630ef428a82f08ffb15a432087fc95834e2495b87da8daf11fc58b43d38d261b5c7a487f884f70f4c2aa827b26e91ea60c792c08ecb0fac7e0842908a2483445045ed876e37aa1e0c36121650cf672e8d47037636e215ac0711f5601f214ecdb71b5206d4692400f801e2f02048c09b012200a202ac33d00aa2cc419e938b00ab0f048a98054846f1b6c00990a3020e11a202ac23703561c2c1e0833d18be) (ReplayFast.packedGroup 6 0x1c7207bc0f7142103ce3ad874f03e5034e76f8ab8802b034c079803d002a07fc9c487dd1dfa19242c3868913fa454c0a141ff807a00742558a5b145629c42b9844c81e7034c00e915301e504a600e889b0c19034e31f81291cb20b7c15180b9002a479411680d30a1a067c98f8a0726220e0c1d380a50b1204ec09e80eb017607fa0cfc4970879034e31f8e591cca034c20b86771cdd034e16f82a3025202e411680190c7e005414f8d4d076e08d44be88ad068e3874202819f1d2238bc7258dc1037217ec01787ea817309bc081842b01a602e2116c091027604f4083833680b7016c643822c858300ec4098e5e84433b5432d41298ec6128416f82210fa61ce428685150166124c1f58e3d058204a4705473984421d8c7328525002a0b7c1518235076e22b439c87899fca4bba110c5870ec6454c11047638b0e454c38587bf05be0a8c3b18e65076e08d44be84fb11591d8e4669311058e281a3a5c2c914551a264358a24855f0acc15785fd0d11164e3288b7e89ab37040dc8d4c899737c42758ea686170924185422199821c1a0f9c38f03c500562c982df05461d2c084801511f2396200ac5930e96005426584d905be0a8c3df83eb094242e471e827f02520884705401585be0a8c2c991e50e96042c08484cb09b20eec0ec81f301e61efc63083eb094215948518e3d0252382c64c822104fe00540a48f2509aa10a490684508e970b7c15184cb09b21ce64be823510260aca390c6130c2a05c2371c483091226622c9c5870e160d142c385930e1518fe2c3870b0c330d1416f92530545164e16f82a3072a49ca265d1530876164c30c85870e1a396423e84ca847f04241dd81d904d20e6c42280db192a08fa30cc2df19960a8a2c9c43b05be0a8c66580f289972e0442d8a62898323345039223117510ee91982f081db03b48a64353994234ea07dc0fb15850a8e07882a9000903ee78d8a7e81e7161c385843a81e300141e1819101f60d4c89080f10ae613040798431054629c4241895a81e71304078860d05f61e6c08d86191746259407944c181e2130421882a30e6a298a260c60d0c7e20fc63f4353800a1e441e18005032203ec07884c10b260d4c2658279071e194c67d903d102a05fc2d4c74f22ee2972260c3c3000a064407d80f10c1a13042c9861905f616a230cc5870a1a1e24254852114e116a62b9858f0fba3bf478d8ba2898313042c9c2fb160113062c38cfb123e205428687890e9e1a84260937888771f4c3df40f181e22ad430c848306a63b941b4857119f6205440d8efd0f5e46642c58ac717b64d42078c6e308762b1c15f8a8101b603c221dc91f26a214843508cad143103ee07d8791000904be3ee93ae811b04ec09c808d066d03ee0c880fb025e001421d8353123e1434329903d02fe219221dc12f000a10ec26582fb13e914e606a81ea8877001409780fb0b5214e42c98573099610ec46b45a9825e03ec002872b0b52146c2c9c4cb05f627ea07dc12f000a007407d85930a1a1f9c45d84930aca33ec36088148e3b278c0f145938ae633fc2c740fb803a03ec48f85930c7f1ccc31f40fb8e3a03ec48f85930a1a007467d863f102a124c350874f20fe05340f1838f1252289a38ec3ab0ae607b43b0881b19f5164e29085928c7f1f9c45d45a987564c4c5f480fb127e32ea097c191000a0f0c2d4863f06a6247c286812e8d5b196423e8fb6825f04bc051823b02761aa622b81d48c7f2b1429c891f197e23422d4c005078618fc3548929142a282c50e8edf0b521f72078c35101e11aa631f801d0d5a1aa438e8913157d1c761c78edf0daf1f743a7861d03c51ab650a84b514391aa63548abf22762ae2354c4b51dbe2da4561463f803a21f498f891e8c330a8c50c460d807a296a2c9c7e714cd142628d8b0a895f04e48c8813c895700f450c443b89563c221ebc62f0722207a0c8c0050876064416182fb170103ce1d5857314d22fa42c7805f01e61f7477e83d688c700f45294191800a10ec0c884af058615cc002846305f62e141c9851b27662dfc4898b7488c700141d585730236118c5348be90b1e017c07987dd1dfa2e1449583d79e360f5a257c4af05860012257c0050876247c17d86ed0e5622f2231cfa908fa487a21dc3c3000a10ec1618aaa88770f0c002819108760b0c557839308c612bc286888702de124c91f8aa50ae24eca257c3930a1212bc55245098ae20d6c15f85f314f218a406d902288c724a4508443b800a0b0c1e18005032210ec3958887123d10ee00e8593083f0b0c1f4c2bf14f10d6e23e8aa6854b12244404005800a0fa2122c05f012508ee051813c843f120c3b140ff88c64e22002c0ff224200120c5c515016504be296894e81ab017c38e81e2800b0f0c07f8005031604bc2b9821f08ea239c06a839312264ecc590421f823615cc2c787dd1dfa087c11d83a70c7d08ee8cc9173232e1fb45908b250c521a2c502421f8ae6163c3ee8efd1e361d3c37082a511820e1c8ac897703ca017c05583d6831704bc0c5851503231e6c47e418b8ae6163c47e87dd06923f0a097c4751511001607f91210009024e1c79379017e078c01a818a800b03fc0028093025e14545a3412f8a2a146c3698b3e81ab14545934093878603fc00280930ae603545958b47074e2eec42b87dd05920cec3a78ad91db6)))) (q (q (ReplayFast.packedGroup 6 0xa9e2c7856f025e2ae213dc7dd0e9e4a2c122c2c914fd008e28680e9054e008c2b8858f0fb61f7477a8eed0e9e09140ff8f07178611849458b7e848b3bb477a8045152e3c1c5e184611699008e28680230a1a03a4122857304f509160228a7707520aec1228fb484f7163c3ee874f04f50b8e02281f684f7258c9ad4245800a193c90a41ffa5162aa20fbc2c914ed063602f818c832b259c5ba41119faa3e42085cfc108a21ba42a240e98b120914074810b1806039413c871510e5042e08882450b120bc42c28195209a03a408581f703fe11fc24288b3058e2bd20ffc6b10ae2164448287dd0e9e48840ff41f781d20444122858905e2042c02289370b0a065482686b103ee23bc42f83a926ce20547768efd0dca18cc23b89bf13ba0ba4171827a83ef03a408882450b120bc40858045126e16140ca904d0d62149c249850507ee15c40fb80eb24522f2c1d183050df6205440c8efd0e4a1b9431984730cb20bbc4e7410b822209142c484fd05e103a60748589076a091460187151f0e02ca074c1110b12091402282f103ee03a42be8527092616140ca850500ea044c8e7842b015a3e547d640e98a4e124c2c281950a0a0eec0748075021618fa2bec527092616140ca8505209a182c0ec86db1f4a10a40e591ce89fb16140ca904d0a4e124c28281d90db6159c27e912b02ce01d405a857c862725ec4de4189862606221c4c38907523ecc6184723907627ca38ecae90c5a2bca383c65109dd1b562e889c0848b1b541da858704891b5626c81110b0e064c915870b1bd214cc73284e109c6392c01d860b210d1a9628a88528bdb12242f6463f82da48fa2dfcdf31d6a13847554589888204422bac1f7020a04040b681950a4e1e5a109c63104250f6659385d116710c1650089d90e8a27e210cc651127d07462b88b3f166e22845974111822207446018305043215d4383430583a20654601811104321c1c163863f15fd08660e88c03043204444e182c913d9074608881d107b20c149118b9d0ae21b521ecc1d10b7e044410c804513a627b40c9834d245627ec89a91a70cb205ec1ec8c7e83a316fc08886a50e0e15c40e88b9d0a2a2efa0e8c3bb008a488c4108ae10fba0e2c3a781e3029a064c1a681d10b121434358869e8e0f2bb49118b7e8d4b0eec2df8111043209e44f689fb0326162435886898a2a1a7a2dfc219077a2cc22bac2c7060b2b4c2ba8afe822308642df8571060a15c402283c307761c1c35281930b121ac438e81110d1202ca088c571008a143c9d092250fb62b7c3e281108e3b15c413c89df27423de40884707808a300c4ed86f5925a2b6a352c04505e2276c5ab8ada8d131c541cc83c68b7f16fc48b83c28b7f08640c98917008a16fc1638adf0c7f11fc48286b10b5116fe02282c9137516a61a7920a8b130d342df421985d60f0c1c58f11032615ac10c834d0b1214342c785a90fb9086691982eb0c7e08645838b3f05762e1a10cc21912f60f0a31ac57124520e8c1b4819503ee12cc42b814d0a1a47d431a81ce8c7f0bac1e1812fa5161d3c0974635812e211a30cc2eb078517b623e89de8b13064c2514245869a17a210cc571246608641d686530dfa206c3d782bf048a21345754219964a2c8c593847d043108b605c822c8a133d348b944ab8e064592022c2df008a0a8a21ec3ab15810fe677a81ed040a0352197c35505aa08d4391910725fe00a40818c52808b0114976801483ff2bcc4de8fa715d105064de811715d5024e16a8bd0808b15c4022809303fe29fc00a8bd50fb63bb40a08a810f4247a453c424595da143c5774237a3862baa0ffc09303fe08dc28a87bc83ff15cc2c787db03fe005211bc01502830edc2554093859201140498015046e01140498141002a15c42c787db0fba1f143a78c11048a47a45544245802a01142b883b706920b541ce858723d21c2c55286f50ad218d44ba8243065e1ddc0bf91ff1555024e1648093002a47a48e18b7e8127146c00a81ab075e2b0404941ff85aa0d242f640938ae6163c3ee874f071e2fa4534805f094e024a0a0c0450282091453f804503fd0916122814108ea0e4c2b9801523d21cf45764245828200548f48af3074e4d842b9850922b229a41fc81f581d605fc19d9288828307d423a801523d207d40a08045087907d60a081f5008a00548f48aaf121a1ac44be414183ea05041c785730b1e1f743a78efd195e1b920a0c1f5002a47a40a08245171505062b9858f0fba1d3c9bc838f0fb63bd416f801503560e9c8ac8ed904ee017c77691ad0281091600a91e90ae6163c3ee874f0fb63bb477a81ab12820ebc9338bc3235a09120fac1f5008a4c740fa8045002a146c8f48475155107d60fa858903ea0e3c2b9873d08ea12d45bf45898a360b245c544ab846a1dda0ffca85072607fc39e430fa386499c02c8bc2846f47a444341f5a3d200520e6c0c5018629ea0b2c2d5220e05940a5c1dd0d4901161dd801505aa064c1b78349220e3a4c12192291e2248ac2a5810b02ca07340a581f5008a41841874015802a0b7c151844d0b0e08dc877870721de22fa226c2df054600542c3844d21de407c48590a2889b005411882df0546161c30c901f2146317c00a85870e1a113439982f918a1113638687330a6d10f653c887715510e0e23e8a6683ff15bc53e41438726) (ReplayFast.packedGroup 6 0xf0c50740f1971604d45aa403984d20edc00985c50206041c0b680388017001c04e800a806f0e2c3ee8c710fc9002e0039391001600dc00280ff01e20b0c011403780160ebc0c680370b0e1c2c00383af01f21dac4b98fb70ca625ba01bc38b0ae606ac08d88f3067e03d43c6878f12f21d3c01b418d81fe002e0058005031a0aa40c8418d8c320b0c54b400b83a2002c15383a9031a0eb418242a7801607441538515075a1adc34f8b22854f0e9441d89328017074400582a7031a161c38586611cfa04bc2c98575107d06365448aaf031a3cb2182d233164d0a9e0e884750017002c94a8f2d0609002e1c5800a83a3119c1d181d107520eb41ec92291511074623380070b0e1c2c3b593890fb63bb428a84d9025e161c38581d108e625320e8c3a5054e0742233c5870e16001c3b58467025e11d42b889730b221f6c77686fd0b26194c41f8575151111d619f917d0f1a3bb42b886fd107e18d40af44678716002c23344738a2a15b426c89730b161f6c3ee8eed1f0a1cc423a44678a2a15b44b9897081f303e43f3892b03a62e1207cc8eb03a62caa07ac573074e11ca01bceed17d63c1c77a8571071604bc4549387040a02ac01a8151006e016602c846701f203d43c2871b09d219ec24844759646423c5c04473867e4c52039c34900e505961a4816480b700c402d4463803a118a1bdc3b724050c9e1bd832688c31b8c0104437803a183220fc57723fd103e652802087e3076c273412383b2048a1f4c00516390a8e16f82a281e30b7c078403d835600f21e6c6db0dd50e261cf8626864f0dc4193435b83b6126a096c57b02590c165578b8505d6161c384866107990bee24184ce822314cc1f593871152053405d82fb18f6178408841ff860a15cc0ff84890b221f6c3ee8ef50e9e103c187c61d270d0c160228a77134a29f4540838b0dae208217dc53318f648fc24a86a685df14cc3b2835705c704fc99b42a78a66399213dcd791bfd08de3da89a68417161c1ab81f7876217a20c6cf4d19f5058e1058b6c82bf194c4c441538d52075a09fc0a30d52253a003c13f000e161c255413f9926001a079c6b70d3e2a6a064c5e10d4d002e2b6851510b9001e005800701d60324079897311d904d694592d30e9e15645c240f38192002c00380eb008a008c09a847d15d62f0c3ad80f30e9e05340b09379054e2dfa09ac0c9000e03ac47640c9801603a42b8804514f20d6c1688591154a1f743a7891126f203240f9400b801615cc00380eb074e07b477a878d269a1d6c3a78edb22b21434066c33b2541002e0af8007001615cc07583a703da45641c285730f4902fe23e8ade8017001c07480bf0016033453d80e902a629d2066c0e9017e001c005816305760632005c0e90206041c0058a7b14fa267c3f2879303ed002e074800b008a04fc066812f12f611d45598ab5156e05b40b383f10051002e022800b1eee04d20fbc0e9008a43a453b4167831e059a05fc0e917b203a402281f70ae20ea405f917d0f1e1d3c76d935b2516053405d847d04f62ae20a0cf070c9e1b6208fc0450de9001e0748007023e15c411b814123861ed44f5423794f22a9c91189aa823f001c0af811f05921b520afc0e9008a0a940fb85710b221f743f2874f0f263b6c9ad838902bd07fe8e189c0831b29d438c8a8c82c72a2c15d8a7a82a71b0c53e413fa6b61d3c3c787dd21d204d654c899f153502fe2c887dd0fca1e4c3a7935b07123b6a005ca7718222a62003c0bf0016001c09a8acd05f62baa09ac0bf0016001c15f896e817315cc2c7891f017102fe0058007017e08dc2b982d10fe1032605d814d04f502fe4d98437026902e63ed8ef524ce1f743a7838f03e64de4064813f1dea0ebc102830e8047470c5a6400b800e008c0748a79001602e4552877102a502e65538edf0fba1d3c0f9814d0a2a4924555400b81d2001c011800b151203a41f4400b81d229e408d85710b1e1f743a79379017e2a9c14f81ab0b0e1a7c38586b71556149c0cc8da5031a37da003c00703fe0b2416191c315a1001e0ff802300160b241c2857301721f6c3ee87e51dea1d3c3c98ed91db6495c0bf800681732ffc76f8af4801707fc005802301721434164851523862c0405183eb2492106c201816c8017008c02f8163074e15cc25081ab22b2163c53487dd0fca0b243a7879322fa002a0b1c0e905dd001e19d814d000d017e1d48fb5175a20dc32786b10676481a005c05f008a231c76d935b006a04fc0b180ab00150a9e05d827b8a664a420ffc2c902bf03a45ec40d38e9a1d3c77a8eed0fba1f0c2c8402381a6008c074815f04f62aa20afc51b008a07fc0af827b964a0bec5bf415f8ae6163c3ee874f008a4a2c00282fb1699054e53c8aa5019a14ea069c02301a601145a78b7f1dbe1f743a7815281a7146c01180e9008a07fc2b9858f0fba1d3c0698b4f02a722a405d87de81a7008c02280e903fe15cc2c787dd0e9e1f6c77a829f02364a2c56d890903e64de40a9815f061d008e069802304f60b240978aff1dbe0b0c3ed8ad31dea3b640bf89b284f709ec02282c90a362b8213dc385074e15cc42b8a690b1e0cec0bf87dd0e9e1cfc0f140d3854e03a4171827b025e034a171c0450a362a72153c0e9054e0b8a177c41f11190a9e074827b054d07fe54b81ff0e9e1f742b8835b0b15)) (q (ReplayFast.packedGroup 6 0x2c1d4898d0ba20b2451340d3817a017c290800b0a2a00145298ccb1422470c37640bd8152017c05e83a9131a14543cd863c817b145417892330a2a0bc43cd931108c60e2c2b886ed249207fc0a6922303c6034c4d540a980be1454074405f80be03d4002829f023615c41c5858f0fb61f743a788a925164e1c0ae815100b205346148eed13aa03d40058a170152492450c40a98d6e3d1c50a40599dda3bd41d78bc324ce3c1c5f5820500b1019606d8f6a80bf019402f80a901790446002879b072e20f45dd40bd817a00141db85710b1e1f6c3ee8eed0e9e30a445489a30176030c0628a2f14be1e6c1e787d1048620d205ec571112d02a6105805f800a02a402f85710b1e1f743a78c291dfa01947968a56815303a44bd80e9107602a403280bd0d3a03a45dd87dd0e9e04445be40bd81d225ec391406588de01942b880bd0b1e1f743f2874f0f2630a40c4823708e506262b8858f0fba1d3c9c388a918521ebc1c58991132e0ea441b82e104ee0d7205ec0650ae24e3401e858f0fba1d3c05e82cd046102f601e8461132e20dc486936306761ac4327829880cb00140548007198a03a45dd87dd0e9e22a49c38151006a1f6c2c3823f0d3a02f43858007271a0014134839f03560edc2b386f31efa1a5c15e82430572099c0c988f91bea3a3403282030311099e1668aa4847f03a45dd87db1dda25ec07486b7055104a6358864f04cd02a605480050ae2163c3ee87e50e9e1e4c1c58c2911524e1c94580bb02520a9447d84bb05d2485c314882914523dac21f4129800a001c1058129015215c42c787dd0e9e4a2c77e8f2d171502a62b880a90f3603a42c787dd0e9e30a49c3928b11f6489451440a992f602a20b2c00502530ea47da864f25bd02a60548885047e11bc52840a989b204a40028587000e4e2c1cc80070e8e190491880a920c217dc35541298ae2163c3ee874f025225ec0b24299a40e0012133c37b04860edc00387a9073e09a44858267057a0a643ba829482cb15c42c787dd0e9e0594094c03d01d21e6c094416582ca082c01e801d0b0e14dc2308e4c82cb15c42c787dd0e9e119c11f8164858f17444ef42b7822e2d9a154cf4713d50a8e49e8a1c846f0b1c8748a20843f174452242118c363b5201bd1c3133500162b882a3046e00dc0748005026b48cc51d40e9800e002c3cd4037846e04d4105800501fe08dc108800501fe087c2b682370786001c9c680e907520aa4244803712650aa611b8993055103a600280ff046e03a44e6421f846e23e410f89cd055314fc4e842a78ca22c8a074c21f000a08dc074938d0b1a0f0a074c0e9143e0b1c519421f823615c411b80050786087c2c887dd0e9e0b3423a4237846e15c4151c00517de0f0a11bccbf046e0a8c153857119f6205440d874f0f5e001407a83c30b1e143445493870176053494842a7875a266c32c8cbd1f6d0a8e00283c3046e198415142a5a51629b2151c2df02ee194c7298dbb08fa0a9a11bc3ad000e002c5d941658d3a2dda002c165001608dc1518005191e2832151c929046e05941d6800b0d5a285211bc237000a15cc5f7823702ca002c4c0423782ca08dc15183ab12490a8e21e87e700160a8c07a8a6319f6291440a874f061d08de00582a30fce0a9459d823716c10a9667d8a4514c244cc94542378a3a247a0b2c57105521e6c1528165197e08dc53a42a9854a0594244815f09dd0a962b88165134e0adc40d87af05521e6c003898f054a4e62154c1650552269a112c81b23590596241879b02ca122411285730b221f743a78007000a30a43da8a1e8907155c0b24225a16a059692e843d0f361f9c15f89c082970e6c1a4814b02ca0b5486a9107044911fe4f38fef16bd11de76f8b7e806f00dc2c8447587164012118c2e51499007600e8231000d11ce00392251445119e47f89ec889b011457184b516c510de23e8b66881f26ec5cd89e687b3001c517922314cd0f3e13483971ed64e041e743d19dbe2e721d1c12f14d90c9e1938506860b11344ca42fb818a2ba2168c06d03510a9e0ab816114c108fe24785151045083621f81d182ae25220c8c64121e503fe00580ff078606443528a44832303d411f804481ff20ec07f413589b204d20c6c0db0c820e7c79b40ff8a2a03fc28a800b12f6214c52740ff80161adc237869f14cd03e63378a1081eb03e407a8573001603fc21b83d117fd03e600582a7031a03d4005803d01f1063617d80f481ff03fc07a416da386291207cc961146903d6005803d01ea284c00e8a190ada2ffc3ee87db1f0a3bb4241818c81eb06440b6800b007a03d407c8191801600f433c800b002a00f410681911482290c24182c914422114327936283230424005803d03222934231856d10820b4452b801314450646005801d007a06443a5800b032200f4491800b003a00f49c487dd0e9e30440e841918016211432787530321083601e800b041a29343c88a32854f007401e8a3b0f2210da106c00b007a103c180936283a325ec5154191807a4d8c0c8847710e2297a0c8c87114cd06363988a1482db161c2378c0b02120ecc38185e912d245a207cc00b007a103c23780f8826b28dc3d6868881f3007401e872f01f204d4531820d14e104d628a83ad003a00f4397858b0fb63bb44a190cd0df503e600e803d147e1ae451d40f58546) (q (ReplayFast.packedGroup 6 0x1adc1618b19162e2a1c2478511096e30b423284ec807314342d24013800a01542988167002500960128381067e25ec01c857f017a20a47cf878c80730cfc1c08f3b1575004e0098bcd020e025c2348038814302848d940bd907e2e62012c005004a0152046c0bd15c6001402a83a90d6e15dc8d688171ee20234570848f0a222b7c5db85351c99023600283a9235a206c3b088190e4a20542bb80550ac614c456f865101a62b7480a8a77178603ac0b3808c81a72b7c23c84270ef611b426d8e4c817b034c48b80bc81a7001402a85310bd615ac1c0833f12f63ce458040bf87d6320c37484cc817b25ec58340b981722a743488aa281731a4c34a40a9800a279419f89f080cb0fdc282405f800a1bfa02ccb6716be47e45b640518a22478a022c6b7075e478a01ec051093d00de00286f0804f18bc3168ae88047001437889f0803b00145c140158ca60a9a003c7c90fee1fe4776877f23ba1bea002c007008a005400291e90b0e407c039400b8db60fc40a54007800a001c0058023007a332c01b801d004e113201ecc0b1762153c0ec8888804f00dc1c9801d000e002c0028023199603d406984bb0c5218bc03280588047002c00380050046332c00e803c804700dc1c980270016001c00280d3179e12ec3ed862f1dda008c94e8844806f001c00580051996007401b8b71086e1c1c5b34037800a001c00580371816332c08480f5003a06341cc900700b20e3c02f8edf0fba1d3c4b181e480bf00742568b6280b32b7c05f870715c500de00e803708662d5201bc00b000e00146658036807b224c5a84037800a001c07a818d004600741648b4d0d4a2d42011c01d0c562b6a005c00701ea007400280230ae2002c01b803d15460e4c39d8a9d00b212ec28684a880b318a4317806514ed00f600e80370016001400380f5031a29dc1c7803d15363b7c3ee874f03e6442c0a69249153900f600e8a9f0a2e03ca01bc00b0046001401b92990ae21cec1c9800701ea046c00e8005053e050c4f1814d02aa053c607805901761f6c401858f1e3614349488ae0806f002c2908037000e046c00e80b9176900de8e1800701ea0074002818d16cd002e003800b003a283c003800b003a05b2011c01d004e008c45a8a96804700744278022804f0074003800b043e2902003c027000e03a423d8571006e00742448c490b2217cc0548adc804f001c074847b00be00f400e879b022202f40138a4281d3017c01e80070dc20074182840f017b1e6c28b811080bf082c01ec007006e007402f8571072603c401e865501f61e6c013858f097602a63ee86290e9e3bf45f08c0f0fda053405d868b24bd017e003805f08f603a42b68037003a1224166859116961f743a78efd17c21fb40a6868b18f5017e003839301d215b401b801d2766227c4ee4007803a0014003805f0ae202a44f38a4b09121ed4573879b175e145c5518b670da21a7a054c46f000d017e1058007803a017c00380f1007a195407d879b271a145c5254007803a03c405e80e90ada001c00e938d11be16443ed80a90fb9017e00e805f0ae203c4912803d01f64e3405e40fb859a2b6a01ec03d059a2902078c01d058e276a02fc01d01d22eec3ed87dd00be02a405ec2cd16a902a67c28eed01d215b4003801d271a237c16685b31695017e00e800701d22eec3ed8eed000a276c4f38837075224349c6833b0252223a01bc01d000a15c401b86e101e202f44f0805f02c612240548ae081e300dc2b8801d0b1e1f743a78be101e2044400388fb244a2b8439d8a2081e300dc2b8858f0fba3bf43f6801d0bda03c437082cd11c903c601b8571003a181c4ed40378ae2007401b80bd13c21ed457085150f3502f600e851d0a1e03a43cd83050f6a288202fc9e1059a2d3a01bc571003a163c3ed87dd1dda1d3c01b805f08de2db45b38c572215017e01b805f007a15c42c787dd0e9e00742c3846716aa4e2c08f405f8ae2163c3ee874f003a443416689e0806f00dc00e8a4b060a0b342378a40806f082c003801d0bda00dc0b280070b0e4e2c07840378ae2163c3ee874f0fb63bb400e8005006e11fc41b936726c60cec09440378fba1eac3a787db003a119c5a78b4b0e2e2d3200ec0ff003a03d402f850d095203fc05e805f003a4b4c614874f0fba04bc55e8757101e465c314815701ea00dc0028477199601940a180fa825f30a43a787dd0a2e4b4c1e840bd81fe007407a805f0a1a12a407f92d3003a002c530800b0ae203d4002847d096a17442f98a29017a294207fc01d006e017c290800b0b0e1c0c1c18e58817b18a403240278a1a12a426c8571000a161c1668489004e02a66518590803b00dc02f80a9003a148409785150f3602cc05e891307b2268a05ec3a3133a4a04514401d803a062a01bc05f0a42017c01b80f5017a001407f856907d6473c05284010422304a07fc03701ea002c02f80050a2a275450c91c314c502f6005800505f2332c98f91c3117500de05480bd000a0ecc02f85150f36130429085710f36054424980ff0ad21b6c2868005006e07642c2855d197a10a421585910fba1d3c9c3814d11ba13441f981cb115609fc0d1819d0c16468201bc571006e1e6c07f8cbd244207fa01bc037131d054613c87b5243503fe01e801d08c209e49108a2a81a7145c07f40bd81a602f407a8005031a) (ReplayFast.packedGroup 6 0xe849d2817f2316459c0ac84f10269079e1d08393074645cc406872703ce02ec6038101274a066c048813c87430e8c64d9167070248cc5a3438187860e8c64d93a502fe459c1c083c307460e849d243c38746326c2bb8c0701d64e948b38b3716860e4c328819b0786251459743c3a2ce326c5a18c0710da03bc3e843a3a316459c1d19233078228e45928bc7167d0f062c186ae87470e8c1e0923322ce462c51d910d0e9a3bb49378b3887830f041d1918b22ce2f1c51b43c18b060ee41d081f88747160c1dc81f92466459c5938b23074305fc1c1c6b7083e45847a3438189e22cf2102cbc70521072e31682048347068c02a81ca86f71adc28c83d286eb157c2ce436fa2c2107a1b2ceb110263ad2049c347012506f66ac8d75037a35fa1a9cc830a9a1aba183c4f7017a157215dc5ab237d06e61ef8d33037236a214ac29506a606fc0de8d22852b34dc6f681bb1b5508867ce822083ff27bc53d862f156d000e001818706ee0d940158629052a2f12054c37500ce0c2202fce271a8e06e46dc40238046017c0548163067e025c10840a983fe00dc05441ff8046025c19d81ff04ba0f54170823d8fce05920ffc2d506de48cc3ec8ff7047a0b8415d9061184a072a02fc343068207fc02f80970549017e1a1834103fe0b5419d805500a2017c919828b06f6200c776908f060e1f421bdc7ed1e361a2c6128188860f193c183814e80bf0d0c133834103fe0f5402f435f80aa1c32102c3932332254c7e58803006a3bd410281eb12be07b21aec5e50c7219c433b8ecc82ab18b40aa43338db60e7463383b90b0607642b182d50b7a16d430f86250d7e4da493287f5068e0cca1a7c38519d100160028cde861f00149644055800a0152010c00500410c160028ba885f3001451642e9800a2142170c00513ad0b1e0028ad6857b001454942b9800a28f2154c00516910a9e002848a854b00144f8429f800a29aa14cc00517110a5e0028b4085230014586428b800a2e3213fc005175509de0028aa084cf0014556425d800a26d2121c00514a908fe0028b90846f00145bd4231800a2b92112c00516b9087e00289e484230014524420b800a2daa101c00516dd07fe0028b5283cb00145b941e3800a29ca0e5c005138d068e0028b10833b0014541418d800a2c0a0c5c00515f506260028af082db00145844167800a2e920b2c00513fd058e00289a082bb00145044155800a2cca0a8c0051689053e0028b28829700145644143875e15fc39b88150eb62fac0f586b111a5047e3d4817a81f714bc26940f58a6a075202dc05b25be08d414f811f01ea09641298297214a178c07d86771aca37fc70991250be2493a07dce011c9e35a43b48e3281eb047c11a92df00b603d41cb80fb04aa050a07fc42101fe10720a1c705025f39bc33b8e58823f08d408f821d013e096a08fc3b7046a016c96f80f506c20cc4749839704d23c9c09780e3052e1c1412b811f000a008481781308253040c094413189aa38ba097c235072e097414687051cde19cc73b4129834e204a07dc0fb052d04367f8810c823f3d740cc909a821b23ec6ea40ff8a5e448a02dc00525c64b7c11a829f01fe0e5c1cd82910516044412f825b069e008408680d70e0a3d7493d805b02ee40bc1e088130a4a35343d38e6480b740c47408e771c3a353470585cd00b5043697192df01fe0e5c1cd828b046a044412d811f067602ec086411f8046404c024804d069e3d6c382811f041a23943268dd4823f14bc2698f5d0d4d04460568131258d04361d4937481ff4b7c971823504d20edc07f810708d2082416d837d1eb6429465540ff815a005c96d9013258e0e8410e80fba14a176412f40f584d24a0c79b40f38d6e03a676488131d95034e2948581238901460028b91100e01440028b910b06222c0028b9122ce2cac5c780e90a5e2e2c2b08b7d0aee034a074cb8f170a03cc0748aae81e700142bb8b910b06459c66d86af16562df45c580d3875a034a028c051155d03c62bc81850a261de43ae86c5127101465c783af00a20892074c6511e0e014440d40e38bb24292028c7cb01c62e2c0288a57030a107a028c00501c62e2c5c887cb014614d420f8b8b075e15dc0bf81d506920cec47286b700a1038e0028b910a5e40aa069c92f170902f636e86df02e1027610d839b1e4e1acc86a4097800a0432009c2c90025023603a90bc80b31994071803a804b158467b401380260164002897b254e2eac587918b067e2b1c41482c3004a1e3202cc00500260ea40d5805916de24745b986b70aee46b40bc881510361d3c3b0808d15420bac16183e880b3004c02c809d15c5016638283a90aee02f45738097183e2fe402c40bd870a0ea48d68815094e206c3b08efd0e9e15dc35b81ab02f246648cb808d0c5202f460f8bf916b102f654c8a77098a23c2046c3930752023204bc3a9235a206c3b086b716ce2a8c7d48b1f11c230b2046c539185900967cf8b4680270234002802500aa158c04b8531186a0d7c05e8a9f16c62d6c39a8013163502f60028055012e14c461a80130cc202f41618b16817b0ea48d688150aee19441618a87162a40f421384dd1cbd025e04b809d8586027458d4097800a01542b1835f012e063435b83a901a602f454d40d3974e30b205ec577153a47e454c4097875246b440b8f710aee))))) (q (q (q (ReplayFast.packedGroup 6 0x16042cc9015073e08241138137030e0b7437488ca828b043c20d80d182760344083871081a30154297810f0322015417c839f0db605140cb81d301a208cc37b86f30c5218dc2ca802b085e04f42ae82890b8a1a1c043849e84670be4087814503a6034408c8075083a176c5de807d00aa08cc355867d0d020ce2119c41d0a5242c446441d383a60346068813c83a705140cb800f00fa04645de807503a60db402a82330a6a05d40f1423380aa0be4087841d0bb6064436d86ab223219fc217855d0b2a198423141d385f2043c1b68369032201541cf82750dee1bcc2ca813d079a0a3c12d8535028e0c4418e8535004214a412381d3087e00ec6d882331b5d091e1008898832f007c00c8118828b0154080813d01ae170a087c10f032e130c0a2410f821e04ea0dbc72104c9054e02a87010795043e0878145827a0be41cf80db119d043e087814524ca1a8431b8c250bea0b64390414580aa043c0a982f9202a0e7c0a280d7030d054e0a9813c828b015417c9015021e0e7c09e80d101b600842cd87cf0aa211ac0b986f700320514147828902321714155825a821f043c09e4187843a3e8c007410f81ae04ec08783f11799043e09d8187073e065c3a380d705f20154233846908ae1bdc043828901a24054314802b0b92046403a84a30cc2053419d802105ea171418e8473002a20fc087815e832f0be41cf86f70c5200ac379874700aa165409e80d1119e12e41e6418785f20e7c0c384c32366233c09e418785f20e7c09e80db119e11ac25e8697030e065c0e7418785c2108412f8247030e082403c81b6830f426416d831b030d097e1cf825f247201ec18a8226830f0b84210825f00f20a140c385c485c30e7c12a87210c6e41ea0dbc0db02c106be0d781b7036634b215cc67710090aa672886771ccd0a9633a8e4e853f1db4727409780aa025a14bc2f90ac6025a12ec1a3057e0aa20a8c151055108f60ab815915c1087e6148157222d08462bb86b70a32478a022c5790089060e48d910a83030e2c0ab80078682146435b8577000d049e1a3868e824b1adc17840ab8afe0ebc77a8eed24ce1bec8e3817f0d6204941784035870e0ea41df878d1dda3c1c2bf8ef518d625e43c78efd0e9e4c6c5f091970fda4a8c60785cd0d1a00d44e283f90306060405586b50c2e049a102cbc91835058614e8020826b04d41088161053d04d60ab813483a734ac6918d270fae34c20b2c5770d6e0d0c0634163a2ce042204bc09700450546796880d0e4e054461482b882a3058c0b28f2d10063bb41d888090f820d348e8836103a60af464b8beb08fa05420e9cc0302a2110432e829682cb00dc1704163829e0814951415d827a04ec0688bbc827f04fc09e415582aa0aa2011c16309b2008c11e843b04ba0ba40b2821f03a605741cc92ae82c7008c11e843b04ba09e44c1821f192e05741cc825d229e0f1c0b14165804608f44c1402380460a94414878d1dda49bc0b2423d8e1610ec11e82e1252e097211ec43b047a097223ec1991a9d10ee23d82a5070a008c23e80c70d6e10ea23fc3950fe50e461c38391031111f62bd8164816f02dc1be4013877a004a23dc34b03ed10f61a58bd0879f19c43358e50875b377433b8de086a716bc67742eb8b6e4182094c12906a6158417583b31d5a0d8c8f08087102504a61a983b323de0bac8a9823506963ab402d906506c61f848f084050252204c04c84fb04b6014c20d42e38a6a0b8c11d413f827e04ea0f2c1e504610d4e1e79286861f055c0ac8b6c86133bf437282fb8c520d4a17cc56300a90bae1a582ea83df07bc78241e58c5e0792175c3b7200e0d8411a8330844b0794118878b04490a2e06182fa84ff0d44184420b858a0b34592410d8c9a05dc086420587520eb40a7413582b2082a084c43d00aa0424187813483c70d1c4a5410984fe078c0848ccb05d6081417c427f887a078c0c4810982124b8a0f1c2c903c63c6c4018eed087a332c145895d0039078e21e8055047e0b1c02a843d199609fc1758055047e2f1c0f1443d876a2fb20e5c393087a072a065c2c30195072e2bf862d0726240c0e544778c42114a09ac661026911d62028200821f199408744739cbe35240da8de488d3134486085ce88cf150c87544639c96387472c90db1cf9118652982c31475113e6f18d47035a36e2226cde5035a36ea21fc43f1c0e174c6fd443f8bae175471c443d8afe4c1a21bc1bf1bbd0a7614e8437035a06ec6ef44379a8a06c469944338c5a21548cc437786ee1262214c56124f24712207ca650041100664b81d286df0dbc8d643f38a22123c3ce40c78752031a1efcbc704f10f66919827887a714643fd437b86820dea1e8c563124d090e12182c305710f3e02a870287870ae41d0c2bf05f10e0611f82c785860aa20adc15b058e0b0c0c4415b857e0b240a741358e1239f2082d1ad170102462d08e950b35017e1da8ee7180e04040758c9b274a04d48b3858324663c440cd85c306963ab404c83970cc20f04048813d02ee0084324804b00be099443086110ca60eb41c08341020a020c5ce41058c92017c430834102b6371a048cc07020202440828c9b0ac221b419b83ef0576113c84384290f3210721c0c3ad0f8e3fac40a8efd057e2bdc8b98afc83cf013409e4135878204d48b3838124662cfa09ac1e70746) (ReplayFast.packedGroup 6 0x158478388151dfa0374515882d0252036c53884af232e04e631490a081bb11ec01081d301ba1724380882d0466054c34585a1143e00e619d803881bb00840e983af0272037406d82ec827311ec01081d30ca23c1c40a8efd00064e940948139145e0bec8cb413981b604e425780b51f81074e23d8003274a008432881d3105a02cc0f6898f13463c1c7a78393102a0c244ce41ed88f6000c9d28021105a02cc1cb86511172120408b8a1d0fa2205440c8efd0e4a45cc8cb80a10c5207b47a980ec83db11c42128c8283a7264408b8a0a81bb28bc0f68a28800711ec010800314c6037441680b300be04a40e940dd83de0ec409491ef01b907be05982791936045c50c40dd816628ac5388a3b00be0f5c50c4003800605fc1d8915323de291453380dd192e1abc2c18a1483430ad409d40dd94ce13c45304003804211ec001866101ba068402f81d381b60ad409c41a1872e0ec432880210ac205fc0e981d90b06301c80a819b0342336435791a710d20cbc487848109ee339c2ae41d38ca205fc15a80ed03de368c240898e81bb000c010847b250e1c041d880dd056a19840bf82410a9a4cdc0b78fc103a50906001802108f64a1c38083b101ba0ad4330817f0d5e4cdc0e9c65101da311c19740dd8ac2076402f8583202a1abc66c8cfd08a613e445282bb060d000e00183b325663bac11a83630cad000e001928708f605fc094816f0252008438080dd08a20fac1a4832e81bb229415d8f9d0d7e1702001c12901ba1e24192901b17ea0f9c120800303a50376134839708f60ecc01081d91e8a0c9c18b8287052603743af434987060cce08b80a0865f0e0c4ce42cf8cfa4b5a0e4c81d039228ca0fac0210ed60b3c8d1832f094a07d4151c2a3134507d60fa82cd131d07d61c3857f1de240f40fa8b98865f19444cd82cd149d0b3e08a80ed1b31098616a897d046a0b3c935809f21620982193cf4519560c5c0e9431b8aca219a18ac5bd218a3252188c63d132e0b2c5114035868600d217cc2f91b410c362df84cb09c6137c6f742f99b3e13846c242f58076309c36586c91cb50806341820084df09bc13480de85e71a1435f415182a20fa2153c06308be0fec3dc82a68027004c16689be84db02ac3c64013802609b4010401380260b0c567401382c60bcc53d801306920e142dd401382c629ec1798add0316004c48389c50b0206649468af685e70cfc1978adc84db0d0c1de88290f1a3bb4179826d14f63c1457a42f3868620a43c7874f221a2bdc1c2818b05e60f0453d42f3874a0d0c5dc8af485d338a46a481b31bc907b628491ac81f303e41d782f325460ba207cc0f903da29143f392e1146107b601083af0afe036c17a921303d90bd63ad8ef51f861e343dd40f987260bcc0f4802101b603e45208a4f21ea18a448142f38042036c094813901d60c0477842e980ae295c79692d31006294477682e90a46294c8e3908f1422058c51942e98042015c52b887519b6100450842dd9a7e388c0da8dd8849b0934127842082df022c9b68552828f1a6c186814711c502860b78aa90142246453f40a181420b2c4d84245868e334a050c0a114fe05bc1228aa88143015c05089191551091615f8129151d05be12280a100ae0b344d840a187520b2453f82c3151e09a416689b100b6036c7938a9d131a028450b40e99f7a0ff2006c0230b0209e435b858313560ebc4f5856b0ca246b440b8f71001a27b416e848f0a2213b422c82e6801b008c297802313d619442c082790d6e00342a685410a9605bc07480bf0e0905be011858313560ebc2c08279235a205477e800d0a9a15042a58519132e05bc12f80bf0b410b9e2c08364801b008c4f589e9084e160c4d583af0b0209e42b586b70ca211e48d6800d102a20644f6877b0e4a11b426d852f06c90b868a7827885bb27b401182dd0a6a265a16ec0230b0209e435b8583135615ac0c287551e3d05be011854b0fda3cb434589db02de1c3a15ec0c515490ae6092803a818f15dc35b80c68557028c011429fa7223cb4118429786e60c9a14ac37906ed025e199809685130ea41f9409d86aa027213fc39504fd0a161d4836e828b159c0a2426d87460422132c29705cd097e02889f281530d9c054405f80be0422123c3d1012d08ce1798054832f0a5c9b440d587260352006c577096d0026006800882eb02f4457400f801e065c0ba4227806e008a104c19d029631240118129057e0af202cc0591865074e134839707660df20e7c98b0ab9072640e84fe834f0b7435d8fcd243a10ac0d341b98b46021a0dbc60f00f616047c641b186861c7a0d7c1d70f9e00820c3c187035e06e20c8c1cf02c104fe2268d4880af029402b410f85720a7a068c0b50271015e02a82f9021e034402b813f21d9061e14a8833036206d4694413f821e034417c8423027e015c17081458d2e31ca09fc10f01a204fc0ea818700ae0be421185db073e05140c885bd0b6a23d491780d7224d06462118191106213320c8c4950e41051617c92650d42086c6128637099a1a1c0db413f81a2061c0a281c9027d061e02b905f00a9051602a82f901a240540878e9100f2106a02bc10f01a2108c0a28057199204ea02bc0d100aa0be42c08599021e108c0a28601080647dc0c886db030e0d6c02b82db0b7a09b40bb82e1202d061e068805505f2)) (q (ReplayFast.packedGroup 6 0x102c208824b04a203d401b813902ee04d4182864d1a5e37346e88dcb02a6370c02e802c81bb00dc09c8151000a094412780f5026603740bb8135060a19346978dd3037e0f0a099c3a1006e04e4254915f044900760028235003a00dc09c92c481eb001411a80370266448409c80f5006e04e40a880232722042400e82bf033a0a44118829f100620247c287c10cba05b4177818b02d60632099c0050266056c01b8023021205720a7c5fd0cbd00160028037014a008a099c0370555019e1d88ee923a101460848277045e0fa2002c0050696019a00ec03702720972002c05102b6014401b81390702019c028833b02120074314919710063bb4002814f1e12099a002c109000a155200ec0fd006e008c00e82552735007600e8e770586055200ec109006e008c0a78267003a08da028c067006e008c09c813304aa01449cd805a80a300dc01181390312068c63782c900a1062603381f7067600dc0118129021206741c88549031107de099862f1cee00dc09c87028267176401b813902663d8c144864482671ffc96f4067806e008c136825b00ce07dc14b828f051a08740998bcd05b616e214bc037027245248ec82898c3e169a0fbc26d006e008c12d81f7051e04f20fbc1f702b509b601b802303ee0d7c73b86751cb1055601b813902a9079e09d813d02cf02b49a2414b806e04e4011805102960b240d1414b806e04e40118051021200dc09c814b02ce0b1c4708ef2813302640f3422790260a5a0fec5191bbd013e12d8263009e48020e5c07f05ba06cc21b40b5816a02b47c0419380ae27b45bf83330326072c5bb4193832629442c987470c8207f411386612202048a113c05713da2dfc24085931ca507f60bb81d1223248c432d8dba8397015c4f6819314a20a642c18b7f0af6164c3d88b250776072c5a78c2907161d3460a8eed01d61f440fe81a5170d072e5bf805713da1ec45928269073e1b6c6334193a3160a6207ac1930396089c0cc80a701e9089e1a6870483971c0c0c9c52d032606642514193844e14b42d0412d83ba076c01440fd86be089a060c11f00c603040e589ae8183008c9d2923304f2454c0c989df06f60082031c39318b2200c7c28eed084e3c1423c86510af610cc7a3812d1fd633443c2846d0182139403180fd0f460ffa0e5c3af0395047e08f89dd05760a8c4d6811f13ba0f5416189ce823f047c4f4826d122e27da136c023054626b408f826d13d1047e08f80210762457c14489f8823f0a8c4d68023023e09e464b91f113f1047e011811f20be27da08fc02323e227e41c6834d22ea20243e088031dda0ec425082df054626b432e82790a56066467881d517d6010c358811e854748cc13c82fb13ba0a8c0108023056a27a464d837b13f10bee15a82bba2a627a215ac023056a462c01042b5978e0f6213ec121137a0ad44c8827d1386245c4dd82bb058626e215dc2a307aa2692151d18b004509f60228279024226f415a899105461cac4dd90e90f1a3bb413e42a382421c1415142b5824226f41a189c10af619441c28b988547011413c80230546458c4e142a3824226f415189c9261a45d477e82b51322008c96989bb231626941ea84c713710ad68ba880f0f262542151c121137a011413c82a313860ad45328990856b008c2b1919c8547458c011426d84da43a2090c12113920ec4144c39923da008a090c04504f20a2491989a50242008c91989a5075e15fc15188031dda1bec35883b11376457c4c8852b03320d343d4871285473cb41514289808a09e4144923313490a260a18022808b0a244de80450547454c4dd428985120a8c4d24289a3ae206c3b088150e9e0a244e4817907521adc2bb82b5105624d40f580d518590a2615a89bb0aee475c40a881b0ec20a8c4d2937113221b4c4e1848f051231dc3bd846513810a8e011918b05450ad61898045804601144c882b51392325c8c589a4856b01144c891f1004501161a08519056a008c15d89c9193601144d242bb856a0d041e942b580461a2c34985c913910a8e5e38990852703140618af481d301a407441098212089a0e7c4bf223502de05b81ce850f11243c142418d26068a11fc0b5015a1152119c66b1ca507be0098ae882833bb40a041ed8a6a332420d40b7816e15720e9c583077220040fc819b10d9054e787831880ab0e04093815a803b015411f919910063e140b5801c8273015401140dd8c9a04d40bb83051b9100e60bb8dd2800711ec010856100064e9401c8a1501ba289c4168a670726054c4cd812901b60c042578139187d054e85a80efa53228da06ec03901ba03bc5338f1b101a1c9c90b8129133503be01c80dd04660b2c4cd40dd857e28da01cc47b01ba00e400193a501de18bc1c98651059630fc4c740ef88f600e40f78003274a008432886b7054617243808c050c7603bc4378ed31f3a3d7444182d324620cd429783eb0ab503be1cc847b0e0217240108561086a42c476186771d9d00e606e865100723c1c40a8efd057e03bc0948f1b147d03be23d85c90e0208cc0a9868b0b4228ec19d850d008900e623d80dd00064e9450c80ef143a1724380823302a61a2c2d08039141903be78d880302523bb47f58a0c81bb11ec00193a5004215840e980dd141620b409480db143a261c2578f5701de428206ec47b0042074c3288003274a) (q (ReplayFast.packedGroup 6 0x453c55340c78686453c0638387157d023e1b583c48113015c0448167011e0d1c029408f807e021c0b385fd04b2196c33086230206023c91741038132015c3f081032665059e01f80870bfa015c044816d030e065c13282510d42188405281e704b6059c0528091027a06dc46a4167873a015c01f8139027a04ec377816683cf0e740cb805705ee079a0c3c22d0042015c044803f00a6054c13182570bbe092c114804f030d098e052905b04b5088e09b8c8883a7039c9bb8faa834304dc09e81ab03a6068420e41d3a12a0d1c13141a18266014c111804d07ea074c1a38263046a0682111c347044503561c985790d6e0ebc64b8f4f238e30b440a881b0e9e129c3b080d503d505e64d58179136109b614f8824829b1ac43a140cd856a053415182a7090e0aac01080cd05c2067601f8086829b0a9c24382b50556008406691ab04da2af44ef83a906862f1c48a827913f612cc350814d03390a9e15a80cd05762ac48d582a704d90aee15a82ab019a008401f82bb041a453c5ca42bb804203d48a781c70e290ad623c8481023d0aae0668109024e09b401f815305460a9c16184870592032c4e889c1001642ba151c9af090e2ac2093c0f501b50336151826d019a00841558479090e280431682c912a627040ab812713bd0a8e155847905450336155847905460332155c2a704da047c2408b97055603e40c683b502a205fc5c9839322ea44ec40180210f8a48a420f80b28557047c2408b971562312457a90b525322cb2153c2cd023d0336136810908f2121c500862d0752254c06685548547121c0608a00853f125433e82308533123c0ac86e70c950a460ac80a0847b03e428541f987720a440fc4147a4d6051a119c12b02d210e2106c14b026601ea07fc1591405023607c808080a70294018c20d006219d46a14031821200041068137006205dc02982550cea0f72029c03102760234029841c811b04cc046835c806304ec1068133023619d46ff82330062023402e8e3e806300c42f787672745014e07f91b300a5083614f823d053208343828e7685330a64099810900be113c09481a0841b08f414f816d021204dc02b820d1b710a7e084813702ed08f60848000841b0834164823c8533105c154417d807e05f20c3c08b030d0a5e09b80da81070ea404142918772066c45840d1888e0344908428f8aee423c5f591d3151105863cb8160851b0b3416189a685131b3433686691d8d0a1e09a825c84ef120455341dd80320774799426d84da047c2408b7484db121c23c89ea84cf17847c1425d8296024205ac23b015a04ea002c0b50009074e0e9800484a33dfc00241ed83da0012121c2e7000909067a88004846f20b400241b7836e0012069c0d3000902ae055800484631c3c002422f8ee60012116c2e3000906e60dc8004844b30ec002422188ce001210ec375000908261e08004812302440024203a33a001207dc0fb0009050e0a1800481ff03fc0024025804a00120fbc8db0009079644e800483931d7c00241c7900e00120dfc7370009069e2e78004834747140024087810e00120ceceff000906369d28004831717240024189980e00120b6cc05000905ae8b1800482bb40ac002415ba31600120aad05f0009054e80a800482a31abc002414b8b02001209cc595000904de2978004826b14ac00241338a520012095c55f0009042629a800481f3160c00240f58e02001206dc5a1000902062cf800480f7166400240518b2e001201fc563000900662b0800480030004028812f003200fa03bc40d00ab023409d40518042000405280dc803300140008021021e034c1168019217a0b6c1db8003010201442b0859510260ce40a48c2b0aba02941768445083901460028001004215840288529212a01542ca810f01021824409803b00f6036c0e980f509d60eb403b81a90292490432d40f5800608d423040db8002343c087407b9c8619dc71f4055800204ba028c0a5000a00040108561084610841f783ed036e183c84a807b17ae04ac02881a7000a158416981710c420a1c2294051800a42540db8001004215841ae844b088604dc4618bcd007d000600280210ac200042fe805101b6196c7ce847680a3001402a80eb0002193c01f816300423bc402880f680ab0004010813b082a01ba000c005007e0084069822d003248b4002802101a6000c01f81630002015406d80f70862046c07a8e531cbe391c81e8ef109c20a9a07ac0050ca2285452782c9144e015c07c8a668003001407a80210862046c20b852f0822015406d81331ca639646a18e31079e413c00080331caa042439641338ce219d471b8d491ce239f40198001209e1cb473c81099ef6174c1f240fd945628a41038a2081eb0084208806e81bb001409e813b0842471421180750b02112c85e835c80df00142b085fd04410156002813d082e1054214403f80aa00fc1764055800a0084028c561010e000a01fc02101b6072201bc06f217900b601f90e2804714f4002c47b000a00dc011835f025d007684a841c800b00748a9801d000a08d401b813900a9007600e8005046a092c128824f01ea03f47178d4d0296090c0d981c700a1007648c801d000a08d401b813902a203d40848209075603740168525000604cc0ab81e504061d648cb4133806e04e44a98f6f03ca18bc120402d800a) (ReplayFast.packedGroup 6 0xc401080230a82152c203807d099900c6000814b05e200cc2a0854b00ee101c266803100fb1534641832b01b501de000830d08360fac0664031819a00c203ac05d056500c635b8030806700040a5803280e306146ad406980020782033c0f50fa50146000811f00a2015c16a812300bf0b145904057800224ec08f40518002014408f4055873a1b6c1228c6680a7000408f815b00a322dc552404b8ffe20ba01ec4cd01f6125c0539284806f00044f68bc7133900ce19182b8805f000410589d3058627b2014c09f012a00a2015c4270429009609b822a801f123c28984b08003003c00080a50049003e007803d005602943ff813d044e1072015c03700a900966a186711a91007622e8de509c2397a008c4190d8d003e099815501a600f40088067003a029409d804b001e058200ec13302520972000c03d0022019c03f813b027a00ac00e80330bb2000409980d3010e08940aa8161007e24c400790a502cd0006019807f02763324017803300fe04ec01e8025020e033c028813700ce00040158011001e04fa017c671005d01460338001007a00cc03f813b004a041c067802b199200bc3388472804b00cc03f813b007a0074015813d015a004408c8025245e026422587ff25be039a012c13b002204f4056811900a204f411185d9088e186c02b80890049014609b83b70bb2019c79a82b106e209c419c86470bfe1afc19b88ad0939009632180250c8900ce00e802b00fe04f409d80ad007a0044028842108461e7c03a85e3037200a408c8f8f0065014603f813d007a088c099841d00ee043a019c3b70f65007603f813d007a00cc028813304460072028c13d0842108c3cf90950bc606e2019c02b00ce0004019824f039500ce0338001007a01fc09e813b015a00440bd802b0236088c205824f005e014c17480330fc6376c0d98e1e805701fc09e813b015a004403e823500fe00f4025805100ae043c03f803d0096102c0178051003204f42238067027601c4008813303520524314802b015a01f41db805705620de42ae81390ce239f202bc13d044604cc03b806f0839014609e804b044604cc09d80ad002201f4028807703ce1072028c01100ce0edc0458f5f03a5012e09d813d015a004403e845701b6012c069808702aa06bc01f8c89063e108c07181670c91012e11080db027604f4056801100fa01c422b922f191204a41958230807b014401e804b0cea3972028c057035a01440da804b0cea378a028c0a500a2012a02bc0a5035a00f409e813b08ae0cf433a804b814a04f409d803d1c9a350c0d681b50376377422b8db4807b00f40c782a8807b102c017804b0079014e0fc802e8097105c205802f0096014633a8d468097105c09d813d015a00440bd840b005e19d4208840b023638d470b8e45006601a4042403d8ce219d47384011802205b404d80d88023017c008803f02420144097813d02da035c324801102420144097813d02da012c09d823d08ae014c675812100a600442a381d90412058c01f8051025e04f409d8101047a07c422b816d0096035c01e8c6700ce008417e8130807b0d8c139932d062a45fa008c15300ae014c008805f0079015e02b8011802205b202bd153011a1c140439153007a015c99b809711d1015e0439153011a082407c81d90e0a1b6c0cb855d0d32127a01ec08d007a015c382403d81a2021c10480f903b2192436d803d0ab901763308f5d076e0aba018c5191d6900be01780a51a8500be71f807f042e06b40d0813d005e0174018841c80bb0c7c12a8e1323ce0172017c02f1bb906860178ddd042e01fc2108e3f063e0c8c0d0825523cd068608d805d1d0e41bc745405d80ba046c0424031826e322401881330341085e0338001005e377403f813b027a115c1ee402f805e06b40d98e20810b44c4814402f80fe02148f3802f042e09542104217826e019c89b8db4810b02140d6c067000102160da8e4d035a38fc6da813700ba046c042872d1ee6019c0bb82df06060bfc6ff85cb042e175c2ea8ebb08223a8a113c223084107e63388e36825f036c20b812e83db0bc4001c00900050126024937b01bd079e04480e283af052c099822e83331e1c87f41138fd20a6c03a823f0225063e33982a4830f125c120417b855a2ef20bad03d135505b607c81f882cf3c0c7af41359cb6397c3368e4c81e30cd47498a1b044d037605a8155016a00245258b71229e082455140b58012292c0bb830f0c9a36f4004817714960c3c06e89e7058a02d206ec64d1b7a02d40048a4b16da147c02f80b9075605dc1878db71b8203c4028808716e102d658f80b502523fc205acb1f0012292c0bb830f056e02e40ec818d182e22241658ae68147204c01d4067821200240ae8109014608ec033879f016a015c06e80e6824303e4048406780ce0424251406780120a1c051813b00e202d40c78029013207b2030cb2b170a2df43d8825e801304240538009026a0d340ea8421080a4254033404f8b7a3ca2004c13500c2013c1d8834d19261ea411681d723a2454c0338397049600240728649019a4cbc13d81208013008c004817a809f0d348e881d703aa0e5c1969153009d0186300813506ae01840ea4135814e0d3409a819903a9031e3b781750c9100d60638a6312ca2e045d180351575031e08180c7142a03545334103949e)))) (q (q (ReplayFast.packedGroup 6 0x3fa011c0090219002e000809d006e002c01083bd059209f4485809b0db6008c01790a30752022204dc001006e002c010811f013a026c64f880d0e4e0ef4164827d221a00dc02d802e813b000401b800b00420f7c0b583bd033a1c1204dc0010046280a044c98d13c1008e04d800b82b60004044800b077a008c1c280a3077d002e0008089013a002c0538f67059209f2044c001013a002c01b811f01960b2419f827d1ece022204ec001001600dc08f82c904fa0b0c14680cb067e02744e5400b800200dc07280bb023e02b405f838526b61d5c4078c59014a056c005828c817f00041d38037077a02b405d811f070a4dd49ad82c30e9a1d5c776880f18b2000401b80e506760e6c16a927701c202c405f805b13b102fe0068001006e242c19d839b007e1b6c369800b0aba00bc246821b17d61b2c11c40ad800202ec05683a7070a4dd49ad82c3067e1d340a089ca815b02ec1d49375014f000419f815b13510296000815b136d028e3c68eed10f1026e01b840e8113000497089a8806f00340d180372466026a01bc00104f204dc04d8089077a08f40bf8285021200da04dc001011204240998279059209f409b83bd0046026c4c78179068626dc41c8210813700040448109026609e44bd8c77229e26541ea80ec8113000404480d304f202640848137132e27b452c89ab047a05fc1c189ea813300340d1408d800205fc0d28174811300340d1800d03ee000409b800922a617e2043c1370951021600681e4810700340a8407d8db60a0203cc21b10c501ae0359254809b0034000804d20e2038203bc34704c101d616c814680d3144c14c405d8c9e0a2202cc137033d014e01f8434808b002402940338cfe073a018c10902a5008e1d78001075226aa00dc0010516256408f4011a2be0b7c187800902ee0d041a58db2801b0004006814b002202cc1cc83b10e2a0f22008c02302fe00440198031207a006a018c13900623962019c0010022052c006800301f219448a789ae806300040068009029603e43c48d9902fe39f481e8501135e117c7254023800200440a5800d000603e401181391bd206144d786510d6e028c73e402382960034001914f00370004008814b001a000c07c89af0ca21adc28c82c08023052c00680030022061400d813924ea00344c1814b000603e454d8341069638ba00dc00d0022052c001818502fe03e435b803b10260d4c00d85191cbe04d40af820f08790076240896c80230044000800d0012052c07c87891232007200dc14b0f990046019814b001a07f4001400d8002003400d814b00220bc407c854f00460b244bd89a5135201cc1464023859a0036000801101f2006c0a5810905e215ac2a685410a96003455382770d6e194412186f90a22205440c881b014e028439286c100622abc5528fc107d6008c44a4031884e00ac26d877c80471904641401b8002004400d802304323c1c40a874f001a052c17882c9070a25ec02282c31396027481381e28047000400d866101f20454331801b022e0b34591401b800201643c68023001a00441d781090ad620a419d803117d6206c3b0801b03d50166000814b23920bc2011c2cd022e0ebc0118b7f0002052c17885510a9e04141038815169a1d3c851921715d5008e000814b0022045c17881ab004603545c240238002004408b81090da62d341c580ab0e9a0b944488b74803705fc05381d48023017403480310046006c1d780110ad62fac40d876103d605fc11a805880d3000400d814b05e203e48a780ec80bb006c01890c30002006c1d7814b18da0bc202cc14b01e1008e000814b01d6006c63b82f0803b05bc7e4401b8002006c0a582f10d6e03e401d8813059a284455382770a32194412181391cf9006e000814b05e2006c00640118046004409c801d00b2000400e8011027203e40fa80f680b303e4050800102960bc435b803b01f215ac2a08bc7227605641038aa7155e2a5c1ce8247086a1a2c1818dbb07c6116c6da401d8002052c178833b01f2338c8a784a48037000407c8bc7131d004600d81b70046052c00886011992185412c8f8d00f249b414e807500d10046000815d0036008c0a580590022102400e8f8d00f249b40c8829d0e8e0c4200ec059003a006a008c14b0021016600080db02960bc4195805d11ee016202ec01b0046052c20485e7068e0b3c0bb86ab24623d747c6908700f2212414e806880b3000401080cd0a32393200ec60b0d8d006e00080770842106c2ee824d01f2052c178801b0f120c8c690807500ba00ec10c84d68037000403b8421049a03e40ae80230676052c17880591952204c85880cd068e1d1c00e806901fa03dc00d84a480ef00040a582f1095a000407c814b05e20164654832110260c7400e8efb00d10076000814b05e214647208e150bf600740744033827237a2011c001004615042a581370a9a036c0ae80bf019a00cc12c8780806700042a585410a9a04dc06d815d017e0334011814b05e203e419584cd046210243ea8ca8804704dc01140318002052c0924023804600cc21183eb000200840668e4d1bba06d46a14023800200cc0a582f10046332402c8001004603e49808fe5029609b41a381728047000430880330676052c17880f90a82152c01190b106421334203881305660fac01080cd05f20a8404183da8047) (ReplayFast.packedGroup 6 0x3c428c802702b2123c885874d0ea21f143e0800f07c210741fb85770c05009e00e8025004d00361c28079003a002c0788015007e00cc02a864100de02ec034841d08ea0032034c00b01e200541f083eb00d2064a037c0150e8e1a2c3b5838506b2002c0788085032605644084055871e0e141c5837f00f2002c00a86db15b601f403b8097218a32040684033871e0e141c5837f00f2076400580150db600fc03781ef1696086c1dc82d503c6015401980b680df026c03c801d001603c400a806100f2002c078823d02fe01bc03d40618a3204dc6b3808d077208f40618061062e048a03cc00100f2020c05040798002002c078820714ca2a5c35b806f02fe01e4885874d1dda024c14740798002002c078820714ca2a5c16a8015073a05641ac838f102229e43458078814b002c078851918a200540d5808702ee36dc0ac807a810f1b6c1dc807d214609ac060407780ee024a037c6b70aee3c7c0c18f7106b247ea00ec00b01e22f1c0438099082201bc04180a5003a2dfa052c08701060264208806f014a002c07880150356081c07886b7003a00ec5a690b10bfe0bcc11e819b068e0e742d88826814b000400580f103560284532801d0205021e06681ab010601ec0ac8db501da037a03dc01500c601ec089404b800206ac552811b014202446b2801b82b203b46da400ba466000400a803f026600dc069806300f6002c08d8aa714f219441cf8269003635b479b86e90095006e07e87e08027026c04e80130035018617a84050841016e18b88c4805f018c03d8aea804f018c03d8aec802b018c00a802f004e016c030402f800244ec06b802f16ee04dc552870516ea194404381bf102a05347a3408781e21464079402fa276021c06980f10e0a1adc5bf859300be3b0c4098ec4804f020c03180a5002a1924046809d004e00bc6b540158e0a0052052c06315da44ec579408587d604dc08540738d42065c30f813707d61ccc3ca831b022e4312022c38502ca03c200ac019007100060828073000200540048a67252e047a000c001008a02b406b808715e901ce022801501ea0a5a022c045002a00240008073010a02fc04e8757101e45cc5338a590a3e02cc0698133011a359a042ca2722762c12039caff015a2e7a022c01500020674001807314b2056402281f3160101ce00a8003229e2e72022c57f002a000c3a68ef501d2296494b8b38802b018c0008015010a2bac0ca82bf0e9e033c5914015802a0004022811900e303346b24045802a034c06280f1002a00040f4810f00c6032c0388a4e802b00040468019007230ac0f480d301e2020c07080a501b60104044801f04020472000c001008a008400a83bd074e0e141a180e7122a0efc5c980ab0f19005603981e925c21d04005c015001501ce0008045004201cc08f83b304d24a64954874d21de30a45b3407396ea035c5c240458002018c022800901ae2e1436d802b1646033c3a780eb00e62d32067c8150eb62fac93386b102fe16a2000c099019e04240008063149d0006000813301ee04dc0678a59069e2dfa067c001046e033c08f8f03046a42a2067c00914ce033c0774035843609fa000c76b189600040318b8480031dac625801903d200d406a80010406045201ac1e90356075c01a411f819e2cf48a7913b1672050c59b40cb813a2baa013cb7d15d2009c0654081885a0202089c19315d9001e65b8006803b00740034001800207b2024c0010091003600680010225047600681dc82370af400340cd8002033208cc293000d045e000826e822b00040fa410f80021e22086c001062102ae00080aa816f003405b410780020812082c117000d04060e6800681ff000496d40fd8002228a07cc001234d03de000871481e3000417840b3800202ca076c0010b8d03ae1728006802f000400b40e99f12001a073cc5d000d03960008c9881c7003426440e180024db206fd32f000d037600686ee81b7348400340d980024b1a06bcb65000d034608e8006819f42d400340cb9986001a062cfc9000d030e000800d19f90306000800d191502fe90b8006815b312400340a780024092052c0012019028e0068fcc813b030c003409b818a001a048c487000d023600080e48113000406f4081801a157203dc2cb000d018e166800680bf12040034039801a020201bc00d00f500be318871c80570b14003402380be001a005c001000e045433084f51b29001e000800b006e030400080370016002401080070a3e008c07a80831405001e00681510002002c01b80c10016008c07a80070056454c32640078002002c01180f5006e0024010802f026609e48a98ff101ba0e2c003402b8016008c07a80370012008401791530002002c01180f500123fc401c402380160ec48a1800b22a60034000821d0046002e000800b00c60bc44f58651026648cc4d58f07011a00aa031c00d000200dc03280210016047c2bb86b700c6097c01f809113d6109c7a3881510361eac3bd87610112123446c829500fa26aa048c001001a00dc00580650042146435b857713b606c40e189ab077207ec07589eb000200dc08f86510f6d018e000800b006e018c08f4089800200dc08f800b137a006c109402b800200342bd8651006e047c213802a80cb0034084809080c7018c4f5402b902a20643bd8725091a0194015402f8002)) (q (ReplayFast.packedGroup 5 0x6240cd80990052104c002400f800e0ed47738007031204441da92c3000e46ac3248861020e35aa006c6b701e1002e3828038800f003c003800d00fe002c0788519002a005c00983410716055c10381c50e921d3c0ef81f30176006c0894017800e003400580150db600fc0d5839d00f2076400b801d004a008c6b2805f005d009600a800b01e2001c03c801d002e1d1c0c9868b14de192a011c0410092022400f842b023a02bc06e8683093e0df4051807504a6486200ec07300f9005e00a80070176005c00dc085052d005e04e80bb002a0e7400586db00f2005c01580771599005e003800b01e200543a380170325004e003800b01e200540418b4f002602ec04e8adb0e8e005e345806f0331004e000800d0026010454b800700fe002c0788519002a2d3c0e8864b0ea2140c3e081c121fe05fc34587e90e8e029a009cb4d00be3592003c007011a004c00b80911ac9005e003800f00ad001e00580f1178e005c00a800d00fe002c07885190356064c0ac801b003a026c04880070ea2140c3e081c521fe1b3c6b280ed1b9d0076000800b01e2005400b8193040e1b6c5528b4b03b2007200dc00b01e2005400b8193040e1b6c02581d900362d2c00ed0a30045006e0068417002e026c04880611ac9005e00a839f001a04dc00e800f003610540a280250122359400b80ff0222036402092e310d202c43098257029e0e22012c00d082a04dc00580f10a32005401f80511696096401e86b7068242c474c401b802a04dc03c801d001a002c0788519003600946b286771af9009602381d90db6005c07f811101b202c406680e305060ee402d87e88037002c0788519026e09d42508027005a005400580f10a32003409b8079004a0e7c00d81a724ca01743458033012206045a540339bfe3ac41298604803704dc01f86e9007a03ec11980430035009e0668e9e804b00fc01b401d8002026c006807f001603c428c800f023600745a58341043d007600a800d003a010c0b4801b83b2006a00ec0150d42076409b800d046203ec24b804700370ee416a806b1189003e0058044801b002c078800d02ca003400e800b01e20054007801b0e8e009434581990325006e007800d00f2076400580f1002a1b6c00d809b00aa002c078801b0d6e026c28c8b750ca20b0200dc015001e01e400e800b01e200cc0488d650036009a030c00b01e2146400a81ab032603b44aa401b802a06ac09b801b032500ce007800d00f2076400580f1002a1b6c0198055826e064c103910b16961d348518eed211e2c82019c00b01e2003c03c801d002a009e03080a4801f003c046801300e1003e006801d0016) (q (ReplayFast.packedGroup 4 0x4a002c0050266020c0084005800200140418007001e062c00a84f3017236f4000800501060a4200ac007000a020c00781ab0faa00540bb839500250056041800703560d440bb401385aa0c2c43f4011801e001c2798001000e0014050851f001e062c05c81591ba5003e000800f002604cc008867d000a001c1a8801700361a8c00e801f02d20b5c02c80d9006a192400a401d892604ac04a809f025a00a435e8171017a020200dc0010022005c7c180050026099c60485ad2642196c050851f0266199a00bc001000e003c1ca801302660044002806701ea014c05091e50a3e057c764400f80260044003800f0256083407a80110b6e19f4394804f0cb603241ae40138022005c1758013026e049c00340178002004c09b800700220ec433e80050356019c16a86a3068a420c43f82d10faa007c0ed8497030e016401a80a9018e013400ac10103fe06f2009c007002219f40078013210621fa009c0070022003c1ca83b10cfa00140d582d1011601b419487d50646007c0ed80a9114e33e407a808e801f48c40074011800a001c0d580110762020c00982d10faa0b6c1a58331049211fc95a864c8027020c003886f08de1932008c083000e0ec40ce8ee70c99003e3269119073203d40be4005800e00148d58083002100160078007031a) (ReplayFast.packedGroup 3 0xc0ad80008007000c00280208007000c00c800b000200240068099026604dc003874706a619f404386aa801b000400c8031000600140864007800e00ea004c1d90001001e00181c70019000600280010006018c0328a10800700140018133000a002404c8020800b020c0038005001e0624008801301be0724072825b046a03e2009c34b000d004648c8006801f0044003834b000202840ac800f1b65004619d800707624ad48a9800106820284003913b0169003e0d5800f010605da007d153000d00160078005010606ac0bb400f800e0d441ca80050106027c00781ab1f8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33675 : (runProg 6 (evenMask 217) (s33675,get4 s33675 0) p33675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h46 h56 h60 h63 h64 h78 h80 h84 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4881 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1799 100),Z6118,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2604 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4091 u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u24 Z1111 24),Z5216,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u56 Z2040 56),(R Z6418 u104 104),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2928 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z328,Z4404,Z328,Z328⟩,⟨Z1348,(R Z5482 u103 103),Z1348,Z1348⟩,⟨Z2233,Z6662,Z2233,Z2233⟩,Z3306⟩,⟨⟨Z513,Z4675,Z513,Z513⟩,⟨(R u29 Z1501 29),(R Z5726 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z7030 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3938,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),Z4953,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R u100 Z1869 100) u104 104),Z6196,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2719 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4202,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u24 Z1154 24),Z5242,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,⟨Z2991,(R Z7744 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z357,Z4451,Z357,Z357⟩,⟨(R u91 Z1395 91),Z5533,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u60 Z2261 60),(R (R Z6733 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3331⟩,⟨⟨(R u91 Z555 91),Z4746,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1552 u78 78),(R Z5823 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7145 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),Z4980,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1948 u46 46),(R (R Z6306 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2780,(R (R Z7454 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z256 14),Z4313,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u24 Z1209 24),Z5292,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2175,Z6554,Z2175,Z2175⟩,⟨(R u60 Z3054 60),(R Z7813 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4545,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1429 60),Z5567,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3417⟩,⟨⟨(R Z587 u16 16),(R Z4805 u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1645,Z6010,Z1645,Z1645⟩,⟨(R u113 Z2517 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4056,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1039 84),(R Z5029 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1987,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1987,Z1987⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7471 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z295 u78 78),Z4350,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1310,Z5436,Z1310,Z1310⟩,⟨Z2198,(R Z6610 u104 104),Z2198,Z2198⟩,Z3158⟩,⟨⟨(R u14 Z478 14),(R Z4623 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1485 93),(R Z5625 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3465⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4831,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1712,Z6066,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4896,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1848 100),(R Z6138 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2614 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4096,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1131,Z5224,Z1131,Z1131⟩,⟨(R u56 Z2050 56),Z6434,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2942,(R Z7608 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z334,Z4425,Z334,Z334⟩,⟨Z1354,Z5489,Z1354,Z1354⟩,⟨Z2239,Z6674,Z2239,Z2239⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R Z533 u27 27),Z4688,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u29 Z1505 29),Z5733,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2440,(R (R Z7069 u16 16) u80 80),Z2440,Z2440⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3984,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z4959,Z934,Z934⟩,⟨(R u109 Z1905 109),Z6218,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R (R Z7440 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z194,Z4219,Z194,Z194⟩,⟨Z1186,Z5261,Z1186,Z1186⟩,⟨Z2151,Z6528,Z2151,Z2151⟩,⟨(R Z2995 u124 124),(R Z7772 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4519,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u91 Z1402 91),Z5537,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u100 Z2273 100),Z6753,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3339⟩,⟨⟨Z560,Z4771,Z560,Z560⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5845,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2505 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4024,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),Z4986,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1968,(R (R Z6314 u16 16) u80 80),Z1968,Z1968⟩,⟨(R Z2784 u120 120),(R (R Z7459 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4318,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5305,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2179,Z6564,Z2179,Z2179⟩,⟨(R u60 Z3061 60),(R Z7829 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4591 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1442 91),Z5579,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2317 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3433⟩,⟨⟨Z594,Z4811,Z594,Z594⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6026 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z7245,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4064,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z5036,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1994,Z6366,Z1994,Z1994⟩,⟨(R u56 Z2843 56),(R (R Z7475 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4370,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1323,Z5455,Z1323,Z1323⟩,⟨Z2205,(R Z6618 u104 104),Z2205,Z2205⟩,Z3195⟩,⟨⟨Z495,(R Z4628 u103 103),Z495,Z495⟩,⟨(R u93 Z1489 93),Z5632,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3491⟩,⟨⟨Z724,Z4850,Z724,Z724⟩,⟨Z1737,Z6082,Z1737,Z1737⟩,⟨(R u113 Z2557 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z4926,Z883,Z883⟩,⟨(R u100 Z1858 100),Z6156,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2628,(R (R Z7414 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u100 Z174 100),Z4114,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1141,Z5229,Z1141,Z1141⟩,⟨Z2107,(R Z6446 u64 64),Z2107,Z2107⟩,⟨(R u60 Z2958 60),(R Z7705 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4439 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨(R u60 Z2245 60),Z6694,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3318⟩,⟨⟨Z542,Z4736,Z542,Z542⟩,⟨(R u29 Z1509 29),Z5745,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7076 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z959 u20 20),Z4966,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1924,Z6256,Z1924,Z1924⟩,⟨(R u56 Z2750 56),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4226,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),(R Z5277 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2158 u46 46),(R Z6538 u104 104),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2999,(R Z7799 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z380,Z4526,Z380,Z380⟩,⟨(R u91 Z1408 91),Z5553,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2281,Z6762,Z2281,Z2281⟩,Z3357⟩,⟨⟨Z569,Z4777,Z569,Z569⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5980,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2509 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4029,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),Z5005,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1973 u104 104),(R (R Z6322 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z276,Z4334,Z276,Z276⟩,⟨Z1254,(R Z5423 u103 103),Z1254,Z1254⟩,⟨Z2185,Z6576,Z2185,Z2185⟩,⟨(R u60 Z3068 60),(R Z7847 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u14 Z465 14),Z4599,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u84 Z1450 84),Z5602,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2321 109),Z6832,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3454⟩,⟨⟨(R Z614 u80 80),(R Z4818 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6038,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7269 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4070,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z5045,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2001,Z6382,Z2001,Z2001⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7479 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z310,Z4380,Z310,Z310⟩,⟨Z1333,Z5459,Z1333,Z1333⟩,⟨Z2212,(R (R Z6626 u64 64) u104 104),Z2212,Z2212⟩,Z3206⟩,⟨⟨Z505,(R Z4643 u103 103),Z505,Z505⟩,⟨(R u93 Z1493 93),Z5641,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6944 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3500⟩,⟨⟨Z767,Z4854,Z767,Z767⟩,⟨(R u100 Z1753 100),Z6092,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2579 49),(R Z7370 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4931,Z908,Z908⟩,⟨(R (R u100 Z1865 100) u104 104),Z6178,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2694 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4195,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1145 u88 88),Z5238,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6502 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z7716,Z2979,Z2979⟩⟩,⟨⟨(R Z352 u103 103),Z4447,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1391 91),Z5514,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u60 Z2252 60),(R Z6708 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3323⟩,⟨⟨(R u91 Z548 91),Z4742,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1530 93),Z5802,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u104 104),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3999,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z969 84),Z4972,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1940,Z6278,Z1940,Z1940⟩,⟨Z2770,(R (R Z7450 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z244,Z4236,Z244,Z244⟩,⟨Z1200,(R Z5285 u103 103),Z1200,Z1200⟩,⟨Z2164,Z6546,Z2164,Z2164⟩,⟨(R u60 Z3007 60),(R Z7804 u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4532,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1412 91),(R Z5560 u103 103),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2302 45),Z6770,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3375⟩,⟨⟨Z579,Z4799,Z579,Z579⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5998 u104 104),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2513 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1035 84),(R Z5021 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1978,(R (R Z6334 u16 16) u80 80),Z1978,Z1978⟩,⟨(R u63 Z2807 63),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z286,(R Z4340 u103 103),Z286,Z286⟩,⟨(R u93 Z1287 93),Z5429,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6590,Z2189,Z2189⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u14 Z472 14),Z4614,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1468 29),Z5618,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6912,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4824,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6050,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1099 24),Z5211,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u56 Z2033 56),Z6406,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7483 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z318,(R Z4392 u103 103),Z318,Z318⟩,⟨Z1344,Z5475,Z1344,Z1344⟩,⟨Z2224,Z6654,Z2224,Z2224⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z509,Z4655,Z509,Z509⟩,⟨(R u93 Z1497 93),Z5719,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z7011 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3547⟩,⟨⟨(R Z773 u80 80),Z4874,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1783,Z6106,Z1783,Z1783⟩,⟨(R u49 Z2590 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4887,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1800 100),Z6126,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2605 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z163 u36 36),(R Z4092 u103 103),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1114,Z5217,Z1114,Z1114⟩,⟨(R u56 Z2044 56),Z6422,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2933 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z329,Z4414,Z329,Z329⟩,⟨Z1349,(R Z5483 u103 103),Z1349,Z1349⟩,⟨Z2235,Z6664,Z2235,Z2235⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z517,Z4676,Z517,Z517⟩,⟨(R u29 Z1502 29),(R Z5727 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3975,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),Z4955,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6198,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4203,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z1155 24),Z5245,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2144,Z6518,Z2144,Z2144⟩,⟨Z2992,(R Z7745 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z359 24),Z4452,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u91 Z1396 91),(R Z5534 u103 103),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2269,Z6748,Z2269,Z2269⟩,Z3333⟩,⟨⟨Z556,Z4749,Z556,Z556⟩,⟨Z1553,(R Z5826 u103 103),Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7148 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4019 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z4982,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1956,(R (R Z6308 u16 16) u80 80),Z1956,Z1956⟩,⟨(R Z2781 u120 120),(R (R Z7455 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u14 Z261 14),Z4314,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5296,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2176,Z6558,Z2176,Z2176⟩,⟨(R u60 Z3055 60),(R (R Z7814 u64 64) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4546,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1432 60),Z5570,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2314 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3424⟩,⟨⟨(R Z588 u16 16),Z4806,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6014,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z7212,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4061,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z5030 u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1989,Z6350,Z1989,Z1989⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7472 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z296,Z4352,Z296,Z296⟩,⟨Z1317,Z5437,Z1317,Z1317⟩,⟨Z2199,(R Z6612 u104 104),Z2199,Z2199⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨Z483,(R Z4624 u103 103),Z483,Z483⟩,⟨(R u93 Z1486 93),(R Z5626 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3467⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4832,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1734 u36 36),(R Z6070 u104 104),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2554 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4922,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1852 100),Z6146,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2615 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4099,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1138,Z5226,Z1138,Z1138⟩,⟨(R Z2052 u36 36),Z6438,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2946,(R Z7610 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z340,Z4426,Z340,Z340⟩,⟨Z1355,Z5492,Z1355,Z1355⟩,⟨Z2240,Z6676,Z2240,Z2240⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R Z536 u27 27),Z4703,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5736,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7071 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3989,Z35,Z35⟩,⟨Z936,Z4960,Z936,Z936⟩,⟨(R u109 Z1906 109),Z6228,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2743,(R (R Z7441 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z195 1),Z4220,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,Z5262,Z1191,Z1191⟩,⟨Z2152,(R Z6532 u64 64),Z2152,Z2152⟩,⟨(R Z2996 u124 124),(R Z7774 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z366,(R Z4521 u103 103),Z366,Z366⟩,⟨(R u91 Z1404 91),Z5540,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2275,Z6755,Z2275,Z2275⟩,Z3351⟩,⟨⟨Z565,Z4773,Z565,Z565⟩,⟨(R u29 Z1567 29),Z5855,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z7177,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),Z4989,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1969,(R (R Z6316 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2785,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z265 14),Z4326,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5418,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2182,(R Z6566 u64 64),Z2182,Z2182⟩,⟨(R u60 Z3062 60),(R Z7832 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z455,(R Z4592 u103 103),Z455,Z455⟩,⟨(R u91 (R u84 Z1444 84) 91),Z5599,(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u109 Z2318 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3434⟩,⟨⟨Z605,Z4813,Z605,Z605⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6028 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z7254,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4065,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z5037,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1996,Z6368,Z1996,Z1996⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7476 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z300,Z4377,Z300,Z300⟩,⟨Z1327,(R Z5456 u103 103),Z1327,Z1327⟩,⟨Z2209,(R Z6620 u104 104),Z2209,Z2209⟩,Z3198⟩,⟨⟨Z499,(R Z4631 u103 103),Z499,Z499⟩,⟨(R u93 Z1490 93),Z5633,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R (R Z6941 u16 16) u80 80),Z2382,Z2382⟩,Z3495⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4851 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u100 Z1749 100),Z6086,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2558 113),Z7323,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),Z4928,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u100 Z1859 100),Z6172,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 (R u84 Z2664 84) 100),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨(R u84 Z175 84),Z4115,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1142 u88 88),Z5230,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6448 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2959 60),(R Z7706 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z349 u103 103),Z4442,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1359,Z5510,Z1359,Z1359⟩,⟨Z2246,Z6696,Z2246,Z2246⟩,Z3319⟩,⟨⟨(R u91 Z544 91),Z4737,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5789 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7077 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3994,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z960 u20 20) u27 27),Z4968,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1931,Z6258,Z1931,Z1931⟩,⟨Z2754,(R (R Z7447 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z4227,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),Z5278,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2159 u46 46),(R Z6540 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7800 u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4527,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1409 91),Z5554,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u100 Z2283 100),(R (R Z6764 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3359⟩,⟨⟨Z573,Z4778,Z573,Z573⟩,⟨(R u93 Z1581 93),Z5986,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4031,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1029 84),Z5006,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1974 u104 104),(R (R Z6326 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z277,Z4336,Z277,Z277⟩,⟨(R Z1278 u27 27),Z5424,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2186,Z6578,Z2186,Z2186⟩,⟨(R u60 Z3072 60),(R Z7851 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4600,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1451,Z5603,Z1451,Z1451⟩,⟨(R u109 Z2322 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3455⟩,⟨⟨Z615,Z4819,Z615,Z615⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z7275,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1091,Z5049,Z1091,Z1091⟩,⟨Z2002,Z6386,Z2002,Z2002⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7480 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z314,Z4386,Z314,Z314⟩,⟨Z1335,Z5462,Z1335,Z1335⟩,⟨Z2214,Z6632,Z2214,Z2214⟩,Z3207⟩,⟨⟨(R Z506 u78 78),(R Z4644 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1494 93),Z5645,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3505⟩,⟨⟨Z768,Z4857,Z768,Z768⟩,⟨Z1756,Z6094,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R Z7375 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z4932,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6182,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4196,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1146,(R Z5239 u103 103),Z1146,Z1146⟩,⟨(R u109 Z2122 109),(R Z6504 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,(R Z7729 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z353,Z4448,Z353,Z353⟩,⟨(R u91 Z1392 91),Z5515,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u60 Z2254 60),(R Z6710 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3325⟩,⟨⟨(R u91 Z550 91),(R Z4743 u103 103),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1531 93),Z5805,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7099 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 (R u84 Z970 84) 91),Z4973,(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨Z1943,(R (R Z6294 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2777,(R (R Z7451 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z247,Z4246,Z247,Z247⟩,⟨(R u24 Z1203 24),(R Z5286 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2166,Z6548,Z2166,Z2166⟩,⟨(R u91 Z3041 91),(R Z7805 u104 104),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4534,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1413,(R Z5561 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z6772,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3382⟩,⟨⟨Z580,Z4800,Z580,Z580⟩,⟨(R u93 Z1593 93),Z6002,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5023,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1980,(R (R Z6336 u16 16) u80 80),Z1980,Z1980⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7468 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z289,Z4342,Z289,Z289⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5432,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2191,Z6596,Z2191,Z2191⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z475,Z4615,Z475,Z475⟩,⟨(R u29 Z1473 29),Z5619,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4827,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6058,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,Z5213,Z1105,Z1105⟩,⟨Z2034,Z6410,Z2034,Z2034⟩,⟨(R u49 Z2907 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z320,Z4395,Z320,Z320⟩,⟨Z1345,Z5476,Z1345,Z1345⟩,⟨Z2225,Z6656,Z2225,Z2225⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z510 u78 78),Z4656,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1498 93),Z5720,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7012 u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3555⟩,⟨⟨(R Z774 u80 80),(R Z4876 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1787 u36 36),(R (R Z6110 u16 16) u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2591 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4889,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1817 u103 103),Z6130,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4094,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1127,Z5220,Z1127,Z1127⟩,⟨Z2045,Z6426,Z2045,Z2045⟩,⟨(R u113 Z2934 113),(R Z7565 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z331,Z4415,Z331,Z331⟩,⟨Z1352,(R Z5486 u103 103),Z1352,Z1352⟩,⟨Z2237,Z6666,Z2237,Z2237⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z519,Z4686,Z519,Z519⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5730 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2421 109),(R Z7060 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4957,Z926,Z926⟩,⟨Z1871,(R Z6202 u104 104),Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4211,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u24 Z1158 24),Z5259,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2145,Z6520,Z2145,Z2145⟩,⟨(R Z2993 u124 124),(R (R Z7747 u64 64) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z360,Z4462,Z360,Z360⟩,⟨(R u91 Z1400 91),Z5535,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u100 Z2270 100),(R (R Z6749 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3335⟩,⟨⟨(R u91 Z557 91),Z4769,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1555 29),(R Z5830 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R Z7157 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4020 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z982 91),(R Z4983 u103 103),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1957,(R (R Z6310 u16 16) u80 80),Z1957,Z1957⟩,⟨(R Z2782 u120 120),(R (R Z7456 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4316,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5298,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2177,Z6560,Z2177,Z2177⟩,⟨(R u60 Z3056 60),(R (R Z7817 u64 64) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4547,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1440 91),Z5572,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2315 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3425⟩,⟨⟨(R Z591 u16 16),Z4807,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1654 u88 88),Z6018,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),Z7241,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5031 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1990,Z6358,Z1990,Z1990⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z297 u78 78),Z4362,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1321,Z5438,Z1321,Z1321⟩,⟨Z2203,(R Z6614 u104 104),Z2203,Z2203⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z488,(R Z4625 u103 103),Z488,Z488⟩,⟨(R u93 Z1487 93),(R Z5627 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4833,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1735 u36 36),Z6074,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2555 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4923,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1853 100),Z6150,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2616 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z172,Z4103,Z172,Z172⟩,⟨Z1139,(R Z5227 u103 103),Z1139,Z1139⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u60 Z2947 60),(R (R Z7611 u64 64) u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z343,Z4428,Z343,Z343⟩,⟨Z1356,Z5494,Z1356,Z1356⟩,⟨Z2242,Z6680,Z2242,Z2242⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z537 u27 27),Z4704,(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u29 Z1507 29),Z5738,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7073 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3990,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z957 u20 20) u27 27),Z4961,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u109 Z1917 109),Z6242,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2748 56),(R (R Z7442 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4223 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z5263,Z1193,Z1193⟩,⟨Z2156,Z6534,Z2156,Z2156⟩,⟨Z2997,(R Z7797 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u24 Z369 24),(R Z4523 u103 103),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u91 Z1406 91),(R Z5551 u103 103),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u100 Z2277 100),Z6757,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3352⟩,⟨⟨Z567,Z4775,Z567,Z567⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5954,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2507 113),Z7181,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1023 84),Z5003,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1971 u104 104),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2786 u120 120),(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4327,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5420,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2183,(R Z6570 u104 104),Z2183,Z2183⟩,⟨(R u60 Z3066 60),Z7833,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z459,Z4595,Z459,Z459⟩,⟨(R u91 Z1445 91),(R Z5600 u103 103),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2319 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3451⟩,⟨⟨(R Z612 u80 80),Z4815,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6030,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z7262,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4066,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z5040,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1998,Z6374,Z1998,Z1998⟩,⟨(R u56 Z2846 56),(R (R Z7477 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z308,Z4378,Z308,Z308⟩,⟨Z1329,Z5457,Z1329,Z1329⟩,⟨Z2210,(R Z6622 u104 104),Z2210,Z2210⟩,Z3199⟩,⟨⟨Z500,(R Z4632 u103 103),Z500,Z500⟩,⟨(R u93 Z1491 93),Z5636,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3496⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4852,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u100 Z1750 100),Z6088,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2575,Z7346,Z2575,Z2575⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),(R Z4929 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u100 Z1860 100),(R (R Z6174 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 (R u84 Z2670 84) 100),(R (R Z7416 u16 16) u80 80),(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4116,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z1143 u88 88),Z5233,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2115 109),Z6494,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2962 60),(R Z7709 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z350 u103 103),Z4444,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u91 Z1388 91),Z5512,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 Z2248 60),(R Z6698 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3320⟩,⟨⟨Z545,Z4738,Z545,Z545⟩,⟨(R u93 Z1527 93),(R Z5790 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,(R (R Z7078 u16 16) u80 80),Z2467,Z2467⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3995,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 (R u84 Z967 84) 91),Z4970,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨Z1936,Z6270,Z1936,Z1936⟩,⟨Z2768,(R (R Z7448 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z4231,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z5279,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2161 u46 46),Z6542,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7801 u104 104),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4528,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1410 91),Z5557,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u100 Z2286 100),Z6766,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3372⟩,⟨⟨Z574,Z4779,Z574,Z574⟩,⟨(R u93 Z1582 93),Z5990,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3682⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,⟨(R u84 Z1030 84),Z5007,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1975,(R (R Z6328 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u56 Z2797 56),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z283,(R Z4338 u103 103),Z283,Z283⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5425,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2187,Z6582,Z2187,Z2187⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u14 Z470 14),Z4602,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u84 Z1453 84),Z5606,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2323 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3456⟩,⟨⟨(R Z616 u80 80),Z4820,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6044 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7291 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5208,Z1095,Z1095⟩,⟨Z2003,Z6390,Z2003,Z2003⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7481 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z315,Z4388,Z315,Z315⟩,⟨Z1336,(R Z5473 u103 103),Z1336,Z1336⟩,⟨Z2215,Z6638,Z2215,Z2215⟩,Z3208⟩,⟨⟨(R Z507 u78 78),Z4651,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1495 93),(R Z5717 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2393 45),Z6987,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3506⟩,⟨⟨(R Z771 u80 80),(R Z4868 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1763,Z6096,Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),Z4935,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6190,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2713 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4198,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1147 u88 88),Z5240,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2128 109),Z6506,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2989,Z7739,Z2989,Z2989⟩⟩,⟨⟨Z354,Z4449,Z354,Z354⟩,⟨(R u91 Z1393 91),Z5516,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2255,(R (R Z6716 u16 16) u80 80),Z2255,Z2255⟩,Z3327⟩,⟨⟨Z551,Z4744,Z551,Z551⟩,⟨(R u93 Z1533 93),(R Z5817 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2484 u80 80),(R Z7106 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 (R u84 Z971 84) 91),Z4974,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨(R Z1945 u46 46),(R (R Z6298 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2778,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z249 14),Z4247,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u24 Z1204 24),(R Z5287 u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2170,Z6550,Z2170,Z2170⟩,⟨(R u91 Z3045 91),(R Z7806 u104 104),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4535,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1425,(R Z5564 u103 103),Z1425,Z1425⟩,⟨(R u45 Z2306 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3385⟩,⟨⟨Z581,Z4802,Z581,Z581⟩,⟨Z1606,Z6006,Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5024,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1983,(R (R Z6340 u16 16) u80 80),Z1983,Z1983⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7469 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z292,Z4344,Z292,Z292⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5434,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2193,(R Z6602 u104 104),Z2193,Z2193⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u14 Z476 14),Z4616,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5620,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2328 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4829,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6062,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,⟨(R u24 Z1107 24),(R Z5214 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u56 Z2038 56),Z6414,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2921 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z321,Z4399,Z321,Z321⟩,⟨Z1346,Z5479,Z1346,Z1346⟩,⟨Z2229,Z6658,Z2229,Z2229⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z511 u78 78),Z4666,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1499 93),Z5723,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2397 45),Z7016,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3561⟩,⟨⟨Z776,(R Z4877 u103 103),Z776,Z776⟩,⟨(R Z1788 u36 36),(R (R Z6112 u16 16) u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2602 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4892,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1847 100),Z6134,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2613 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z4095,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1128,Z5222,Z1128,Z1128⟩,⟨(R u56 Z2046 56),Z6430,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2939 113),(R Z7605 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z332,Z4416,Z332,Z332⟩,⟨Z1353,Z5488,Z1353,Z1353⟩,⟨Z2238,Z6668,Z2238,Z2238⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z521,Z4687,Z521,Z521⟩,⟨(R u29 Z1504 29),Z5732,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R (R Z7068 u16 16) u80 80),Z2435,Z2435⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,(R Z4958 u103 103),Z928,Z928⟩,⟨(R u45 Z1873 45),Z6212,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,(R (R Z7439 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4212,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1164,(R Z5260 u103 103),Z1164,Z1164⟩,⟨Z2150,Z6524,Z2150,Z2150⟩,⟨(R Z2994 u124 124),(R Z7769 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u24 Z363 24),Z4464,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u91 Z1401 91),Z5536,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2272,Z6751,Z2272,Z2272⟩,Z3337⟩,⟨⟨(R u91 Z558 91),Z4770,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1556 29),Z5838,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),(R Z7169 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4023,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),Z4985,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,(R (R Z6312 u16 16) u80 80),Z1960,Z1960⟩,⟨(R Z2783 u120 120),(R (R Z7457 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z263,Z4317,Z263,Z263⟩,⟨(R u24 Z1215 24),Z5301,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2178,Z6562,Z2178,Z2178⟩,⟨(R u60 Z3060 60),Z7818,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4548,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 (R u84 Z1441 84) 91),Z5575,(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨(R u109 Z2316 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3427⟩,⟨⟨Z593,Z4808,Z593,Z593⟩,⟨(R Z1655 u80 80),Z6024,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z7244,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1065,(R Z5034 u103 103),Z1065,Z1065⟩,⟨Z1993,Z6362,Z1993,Z1993⟩,⟨(R u56 Z2841 56),(R (R Z7474 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4364,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1322,Z5441,Z1322,Z1322⟩,⟨Z2204,(R Z6616 u104 104),Z2204,Z2204⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨Z489,(R Z4627 u103 103),Z489,Z489⟩,⟨(R u93 Z1488 93),(R Z5630 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4836,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R Z1736 u36 36),Z6078,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2556 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4924,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1854 100),Z6154,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2617 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4104,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1140,Z5228,Z1140,Z1140⟩,⟨(R u45 Z2084 45),Z6444,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2957 60),(R Z7629 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z347,Z4436,Z347,Z347⟩,⟨Z1357,Z5497,Z1357,Z1357⟩,⟨Z2243,Z6690,Z2243,Z2243⟩,Z3317⟩,⟨⟨(R u91 Z541 91),Z4734,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5741,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3991,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z958 u20 20) u27 27),Z4964,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R Z1920 u103 103),Z6254,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2749 56),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4224 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),Z5266,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2157 u46 46),Z6536,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2998 u124 124),(R Z7798 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4524 u103 103),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u91 Z1407 91),Z5552,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u100 Z2279 100),Z6761,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3353⟩,⟨⟨Z568,(R Z4776 u103 103),Z568,Z568⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5970 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2508 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1024 84),(R Z5004 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1972 u104 104),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z270,Z4328,Z270,Z270⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5422,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2184,(R Z6572 u104 104),Z2184,Z2184⟩,⟨(R u60 Z3067 60),(R Z7839 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u14 Z460 14),Z4596,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u91 (R u84 Z1447 84) 91),Z5601,(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u109 Z2320 109),Z6809,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3452⟩,⟨⟨(R Z613 u80 80),Z4817,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1659,Z6034,Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R Z7266 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5042,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1999,Z6378,Z1999,Z1999⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z309,Z4379,Z309,Z309⟩,⟨Z1330,Z5458,Z1330,Z1330⟩,⟨Z2211,(R Z6624 u104 104),Z2211,Z2211⟩,Z3202⟩,⟨⟨Z501,(R Z4642 u103 103),Z501,Z501⟩,⟨(R u93 Z1492 93),Z5638,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2384 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3498⟩,⟨⟨(R Z750 u13 13),Z4853,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u100 Z1751 100),Z6090,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2578 49),(R Z7362 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z4930,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u100 Z1864 100),(R (R Z6176 u16 16) u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2682 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z178,Z4194,Z178,Z178⟩,⟨(R Z1144 u88 88),Z5236,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2116 109),Z6498,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,(R Z7710 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z351 u103 103),Z4446,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u91 Z1389 91),(R Z5513 u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2249,Z6704,Z2249,Z2249⟩,Z3321⟩,⟨⟨(R u91 Z546 91),Z4740,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1528 93),(R Z5794 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,(R (R Z7080 u16 16) u80 80),Z2473,Z2473⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3996,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z968 84),(R Z4971 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1937,Z6272,Z1937,Z1937⟩,⟨Z2769,(R (R Z7449 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z239 65),Z4235,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1199 u88 88),Z5283,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2162 u46 46),Z6544,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7803 u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4531,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1411 91),(R Z5559 u103 103),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R Z2291 u124 124),Z6768,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3373⟩,⟨⟨Z575,Z4782,Z575,Z575⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5996,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2512 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4042,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1031 84),Z5010,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1976 u104 104),(R (R Z6330 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2804 63),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z285,(R Z4339 u103 103),Z285,Z285⟩,⟨(R u93 Z1286 93),Z5426,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,Z6586,Z2188,Z2188⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u14 Z471 14),Z4604,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u84 Z1456 84),(R Z5617 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2324 109),Z6907,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3458⟩,⟨⟨(R Z617 u80 80),Z4821,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6046,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7292 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1098 24),Z5209,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2032,(R Z6398 u64 64),Z2032,Z2032⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z317,(R Z4390 u103 103),Z317,Z317⟩,⟨Z1342,Z5474,Z1342,Z1342⟩,⟨Z2219,Z6648,Z2219,Z2219⟩,Z3209⟩,⟨⟨(R Z508 u78 78),Z4652,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1496 93),Z5718,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7000 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3521⟩,⟨⟨(R Z772 u80 80),Z4869,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,Z6102,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z7382 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3923,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z4952,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u100 Z1868 100),Z6194,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2714 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4200,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1148,Z5241,Z1148,Z1148⟩,⟨Z2133,Z6508,Z2133,Z2133⟩,⟨Z2990,(R Z7741 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u24 Z356 24),Z4450,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u91 Z1394 91),Z5519,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u60 Z2258 60),Z6729,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3328⟩,⟨⟨(R u91 Z554 91),Z4745,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1535 93),(R Z5821 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7137 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z972 84),Z4977,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1946 u46 46),(R (R Z6300 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2779,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z255 14),Z4248,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5290 u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2172,Z6552,Z2172,Z2172⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7808 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4536,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1426 60),Z5566,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z6782 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,Z3386⟩,⟨⟨Z585,Z4804,Z585,Z585⟩,⟨(R (R Z1629 u16 16) u64 64),Z6008,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4055,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5027,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1984,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1984,Z1984⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7470 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4346,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1307,(R Z5435 u103 103),Z1307,Z1307⟩,⟨Z2197,(R Z6606 u104 104),Z2197,Z2197⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u14 Z477 14),(R Z4622 u103 103),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1484 93),Z5623,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3464⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4830 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6064,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3761⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,⟨(R u24 Z1108 24),Z5215,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2039,Z6416,Z2039,Z2039⟩,⟨(R u113 Z2927 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z323,Z4403,Z323,Z323⟩,⟨Z1347,(R Z5481 u103 103),Z1347,Z1347⟩,⟨Z2232,Z6660,Z2232,Z2232⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨Z1500,(R Z5725 u103 103),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7017,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3564⟩,⟨⟨Z830,(R Z4878 u103 103),Z830,Z830⟩,⟨(R Z1789 u36 36),Z6114,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2603 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33675 ok33675)
